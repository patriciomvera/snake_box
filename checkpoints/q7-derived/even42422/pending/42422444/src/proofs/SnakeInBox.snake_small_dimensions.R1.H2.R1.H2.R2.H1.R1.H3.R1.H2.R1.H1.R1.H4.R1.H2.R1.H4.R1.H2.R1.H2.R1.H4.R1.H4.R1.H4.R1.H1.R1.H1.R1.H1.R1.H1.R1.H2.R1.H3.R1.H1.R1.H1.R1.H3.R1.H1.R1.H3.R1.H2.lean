import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s20552 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136352327729216) (lf 286725) (lf 286725)) (node (lf 130304007577765) (lf 101166881308680) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777753) (lf 972878686393663536) (lf 1777753) (lf 1777753)) (lf 3260721)) (node (node (lf 7526974222789667537028) (lf 1026932871938015284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802505339063) (lf 7969759128750899150860) (lf 135802505339063) (lf 135802505339063)) (lf 130307497681093) (lf 3482023)) (node (node (lf 100065692762246) (lf 9150593972437638709312) (lf 100065692762246) (lf 100065692762246)) (node (lf 13356277955) (lf 1044953870738587668) (lf 13356277955) (lf 13356277955)) (lf 909359) (lf 3892740107)) (node (node (lf 4362346513) (lf 909808493555515400) (lf 4362346513) (lf 4362346513)) (node (lf 114912724082829) (lf 101166210138144) (lf 114912724082829) (lf 114912724082829)) (lf 17181802684) (lf 8412580074508629049372))) (node (node (node (lf 1335443) (lf 868438) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 936853181466918920) (lf 3154468903) (lf 3154468903)) (node (lf 14899822746) (lf 972885284000301124) (lf 14899822746) (lf 14899822746)) (lf 3350935)) (node (node (lf 1433735) (lf 9150449851752004452406) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 6051207677487115059220) (lf 136352328261814) (lf 136352328261814)) (lf 13208400242012121219142) (lf 3441021)) (node (node (lf 85231410240267290920763402) (lf 1117004865827684428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15369543813) (lf 127553415413782) (lf 15369543813) (lf 15369543813)) (lf 974899) (lf 105558888153099)) (node (node (lf 15235113123) (lf 972859988789870600) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 122058139484192) (lf 7449747535) (lf 7449747535)) (lf 3482023) (lf 11543150636))) (node (node (node (lf 11074183301) (lf 7527091331768779194412) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 999910174259494920) (lf 4362477613) (lf 4362477613)) (node (lf 53332689952801) (lf 130857454469230) (lf 53332689952801) (lf 53332689952801)) (lf 3260747)) (node (node (lf 11879456909) (lf 105560230330426) (lf 11879456909) (lf 11879456909)) (node (lf 4362592315) (lf 7305604288900155785236) (lf 4362592315) (lf 4362592315)) (lf 9076870068535266164902) (lf 774704907143184412)) (node (node (lf 10478164982626875768844) (lf 118755108257800) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120453701) (lf 855785094336987158) (lf 44535120453701) (lf 44535120453701)) (lf 974951) (lf 123152416636939)) (node (node (lf 1026915284114751620) (lf 91262015504392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 999917870841004064) (lf 1712209) (lf 1712209)) (lf 3326223) (lf 13690830900))) (node (node (node (lf 352267) (lf 1008900881645305900) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 6272568601973985820684) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 8781623065464292442182) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 12013756563) (lf 123152416636986) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 828753600833699860) (lf 106115691421881) (lf 106115691421881)) (lf 7315742765) (lf 1105992)) (node (node (lf 4228112411) (lf 882782497342062600) (lf 4228112411) (lf 4228112411)) (node (lf 13758980291) (lf 1044943975268007958) (lf 13758980291) (lf 13758980291)) (lf 136905775456473) (lf 136349911810076)) (node (node (lf 783720904639398026) (lf 972867685371379720) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151171) (lf 1044953871812329508) (lf 5839151171) (lf 5839151171)) (lf 3293473) (lf 136351656640566)))) (node (node (node (node (lf 548899) (lf 15301640264) (lf 548899) (lf 548899)) (node (lf 130303739076749) (lf 972874282441244680) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426882121) (lf 7969876242132420296752) (lf 66526426882121) (lf 66526426882121)) (lf 3424565)) (node (node (lf 253969) (lf 136347495612468) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 7969786150348663422988) (lf 105015642841255) (lf 105015642841255)) (lf 128108474179749) (lf 3375481)) (node (node (lf 1543675913) (lf 1035940071326974024) (lf 1543675913) (lf 1543675913)) (node (lf 15235342531) (lf 7305604289999667413014) (lf 15235342531) (lf 15235342531)) (lf 131407076245678) (lf 136347495333899)) (node (node (lf 2885984291) (lf 127553281097736) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 891806189405683744) (lf 130306155323589) (lf 130306155323589)) (lf 210014640521278) (lf 918820090991411228))) (node (node (node (lf 872488965) (lf 15033253984) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 909834881834975240) (lf 7449468967) (lf 7449468967)) (node (lf 6241755165) (lf 972886383511928902) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 1695919) (lf 100062672257078) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 7231799298206673846292) (lf 16644571321) (lf 16644571321)) (lf 128108608643239) (lf 3359103)) (node (node (lf 10671595675) (lf 1026932872340865100) (lf 10671595675) (lf 10671595675)) (node (lf 56629748359235) (lf 828752501456273430) (lf 56629748359235) (lf 56629748359235)) (lf 2023651) (lf 123154362794056)) (node (node (lf 55528357404707) (lf 84664543035400) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731143) (lf 127556100014112) (lf 7449731143) (lf 7449731143)) (lf 3178761) (lf 11543314476))) (node (node (node (lf 73735) (lf 918828887084318764) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 999917870841004040) (lf 106114751766673) (lf 106114751766673)) (node (lf 12986944728738332016672) (lf 7674737355146901635140) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3359063)) (node (node (lf 1204243) (lf 126450682888250) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 738671705165398036) (lf 106115691372703) (lf 106115691372703)) (lf 15638249700) (lf 85770967367708)) (node (node (lf 103914386137229) (lf 936830094205911060) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453641) (lf 972878684648833046) (lf 44535120453641) (lf 44535120453641)) (lf 7986798647) (lf 94568469331996)) (node (node (lf 10847144907794593103878) (lf 107756703186952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448841) (lf 130857453862944) (lf 5436448841) (lf 5436448841)) (lf 3162395) (lf 15435874356))) (node (node (node (lf 1400971) (lf 918834384642424884) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703188) (lf 6272586616372495335436) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15504023779) (lf 1071984268622544976) (lf 15504023779) (lf 15504023779)) (lf 3424615)) (node (node (lf 3557007381) (lf 105558888218688) (lf 3557007381) (lf 3557007381)) (node (lf 141300197695665) (lf 1044931880505704468) (lf 141300197695665) (lf 141300197695665)) (lf 7315693645) (lf 1106006)) (node (node (lf 10671579287) (lf 127552744161288) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 1044949472826228758) (lf 44535388921925) (lf 44535388921925)) (lf 141303956054201) (lf 864776894657495068)) (node (node (lf 1417261) (lf 882796790993436680) (lf 1417261) (lf 1417261)) (node (lf 14497120404) (lf 7674737338654227218470) (lf 14497120404) (lf 14497120404)) (lf 3309861) (lf 704570)))) (node (node (node (node (lf 1204357) (lf 123158993305676) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 107764488110088) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510288969) (lf 7969930285327948841008) (lf 6510288969) (lf 6510288969)) (lf 3408183)) (node (node (lf 1187975) (lf 1117018059967332404) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 127555697999884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1044961022799544484) (lf 3473785)) (node (node (lf 5972877321) (lf 136347495612488) (lf 5972877321) (lf 5972877321)) (node (lf 55530505183301) (lf 792716001010778134) (lf 55530505183301) (lf 55530505183301)) (lf 7449747505) (lf 112159514787898)) (node (node (lf 11208532131) (lf 747680004065902600) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697860) (lf 972874282441244704) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303889002688) (lf 9150503880653881835548))) (node (node (node (lf 1409392645) (lf 136354743648356) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 127556502716424) (lf 16040468655) (lf 16040468655)) (node (lf 6376054815) (lf 972888582535184458) (lf 6376054815) (lf 6376054815)) (lf 3227975)) (node (node (lf 3288473613) (lf 918834386655871030) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814563866) (lf 8191029990041315360788) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 135805324288199) (lf 3473791)) (node (node (lf 18143888236565) (lf 1117004865827848268) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687883331) (lf 7305658333195195957270) (lf 56630687883331) (lf 56630687883331)) (lf 991349) (lf 1117004865827602439)) (node (node (lf 10773132750418740527108) (lf 855768595756695560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14966989007) (lf 999906875724562464) (lf 14966989007) (lf 14966989007)) (lf 3244301) (lf 125355869110316))) (node (node (node (lf 1237127) (lf 1026915279751938092) (lf 1237127) (lf 1237127)) (node (lf 864788446912544912) (lf 130857453862920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 141302345490641) (lf 7969930296323065118788) (lf 141302345490641) (lf 141302345490641)) (lf 3375457)) (node (node (lf 1812127763) (lf 1026932871938015290) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 855765297221861396) (lf 105565935485086) (lf 105565935485086)) (lf 13355938164705535475786) (lf 11543085067)) (node (node (lf 846763051944411276) (lf 666609712007053320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933166948361) (lf 7305793441184017317910) (lf 48933166948361) (lf 48933166948361)) (lf 16577781943) (lf 105563585773596)) (node (node (lf 819750800901554310) (lf 122052099178504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085573325) (lf 882806693040783396) (lf 123709085573325) (lf 123709085573325)) (lf 3375389) (lf 105565330604086))) (node (node (node (lf 80999653353768227677749252) (lf 105557948629044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239992635415) (lf 101164465258508) (lf 30239992635415) (lf 30239992635415)) (lf 15504007331) (lf 3441003)) (node (node (lf 1237015) (lf 8412634137495366893632) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151792) (lf 1044939577087213588) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676909) (lf 16643981319)) (node (node (lf 14966579351) (lf 738671705165299720) (lf 14966579351) (lf 14966579351)) (node (lf 59928820162629) (lf 1044957169407737878) (lf 59928820162629) (lf 59928820162629)) (lf 1153058410315055288) (lf 1116978477548339228)) (node (node (lf 26941055082509) (lf 999890383049900040) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1044953871946547238) (lf 52232775720983) (lf 52232775720983)) (lf 3309863) (lf 868410)))) (node (node (node (node (lf 1335431) (lf 136353133035596) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 122058139484168) (lf 3288719403) (lf 3288719403)) (node (lf 16644833497) (lf 972881985465417790) (lf 16644833497) (lf 16644833497)) (lf 3391803)) (node (node (lf 1302667) (lf 1026920777309962294) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 7969885229540465754124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029808365607) (lf 3219847)) (node (node (lf 1261056276323024916) (lf 1117018059967332424) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 15369543875) (lf 891795194289324054) (lf 15369543875) (lf 15369543875)) (lf 202317387923504) (lf 9329000506)) (node (node (lf 11476983971) (lf 882787994900283400) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 108863999754272) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227907) (lf 1008892085552283676))) (node (node (node (lf 4630814725) (lf 94561892728876) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 999907975236206600) (lf 12819226791) (lf 12819226791)) (node (lf 1843297) (lf 999917876880851032) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 5435957257) (lf 8412724203990356328502) (lf 5435957257) (lf 5435957257)) (node (lf 12684992669) (lf 6272586620770541846548) (lf 12684992669) (lf 12684992669)) (lf 135805189808295) (lf 105562176487435)) (node (node (lf 51129505521677) (lf 1117018059967381604) (lf 51129505521677) (lf 51129505521677)) (node (lf 113263053914246) (lf 7231916392896497319958) (lf 113263053914246) (lf 113263053914246)) (lf 991351) (lf 125353386082390)) (node (node (lf 94569074278532) (lf 936833390257324040) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 999907975236206624) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 12214255668))) (node (node (node (lf 4899086345) (lf 8486421102795223040044) (lf 4899086345) (lf 4899086345)) (node (lf 3691421747) (lf 7010429357724455305228) (lf 3691421747) (lf 3691421747)) (node (lf 140752589668568) (lf 7969930297422576746566) (lf 140752589668568) (lf 140752589668568)) (lf 3514795)) (node (node (lf 10403094675) (lf 123151745466426) (lf 10403094675) (lf 10403094675)) (node (lf 35738356162593) (lf 999880487445200916) (lf 35738356162593) (lf 35738356162593)) (lf 1941613) (lf 12214255627)) (node (node (lf 2214846487) (lf 738667307118723080) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 1044942875756363798) (lf 1663051) (lf 1663051)) (lf 1693419988264583256) (lf 123155772080156)) (node (node (lf 32438747504683) (lf 792723697592205320) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912791199888) (lf 1044942876695887908) (lf 114912791199888) (lf 114912791199888)) (lf 3522845) (lf 123157516910646))) (node (node (node (lf 95118293082253) (lf 5771952180) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512780695877238806) (lf 972854491231813644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 13134604253569890156580) (lf 3375473)) (node (node (lf 5838921751) (lf 1035933474257289280) (lf 5838921751) (lf 5838921751)) (node (lf 5033730115) (lf 1044943975133790228) (lf 5033730115) (lf 5033730115)) (lf 7449960551) (lf 94561892663307)) (node (node (lf 4362346525) (lf 101165002031112) (lf 4362346525) (lf 4362346525)) (node (lf 100344827939109294114947084) (lf 972878684917268506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 208914994790492) (lf 918820090991296540)) (node (node (lf 130303739125925) (lf 882798990016725000) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426780905495) (lf 855785096081817648) (lf 65426780905495) (lf 65426780905495)) (lf 3375405) (lf 123158187999296))))) (node (node (node (node (node (lf 548869) (lf 13690830920) (lf 548869) (lf 548869)) (node (lf 103915728511117) (lf 882802288551657480) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 127555698294832) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 7527046280383705464964) (lf 1035940071326974004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 8191120057635816423436) (lf 101717107859607) (lf 101717107859607)) (lf 125909316706469) (lf 3359091)) (node (node (lf 100066162565254) (lf 1026926275271098432) (lf 100066162565254) (lf 100066162565254)) (node (lf 13624713411) (lf 1071984264596013076) (lf 13624713411) (lf 13624713411)) (lf 7449960551) (lf 105557411659787)) (node (node (lf 6510092321) (lf 936830091722391560) (lf 6510092321) (lf 6510092321)) (node (lf 130305886871749) (lf 891803990382395424) (lf 130305886871749) (lf 130305886871749)) (lf 7449862207) (lf 8486367050803601473564))) (node (node (node (lf 1597587) (lf 16643981398) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 972881979022753800) (lf 4228243499) (lf 4228243499)) (node (lf 1654938) (lf 127556503666756) (lf 1654938) (lf 1654938)) (lf 3375425)) (node (node (lf 1695879) (lf 918834384642572342) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 6124994653782087483412) (lf 136352328261814) (lf 136352328261814)) (lf 13208400242012121219110) (lf 3473789)) (node (node (lf 10404098780955983101962) (lf 8412724216084984234060) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026932878448541828) (lf 1071939182068498454) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 811059) (lf 105560230330379)) (node (node (lf 8338730055520019054755) (lf 999881586956746760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 15570763808) (lf 5302214727) (lf 5302214727)) (lf 3514795) (lf 100067101294636))) (node (node (node (lf 13221666949) (lf 8264961094718503436332) (lf 13221666949) (lf 13221666949)) (node (lf 4362477585) (lf 972891874627551240) (lf 4362477585) (lf 4362477585)) (node (lf 53332287299617) (lf 7674737351848366751806) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 14026940557) (lf 1116998268757737530) (lf 14026940557) (lf 14026940557)) (node (lf 4362592311) (lf 7674539170375017906196) (lf 4362592311) (lf 4362592311)) (lf 9076870067985174806694) (lf 85765799510027)) (node (node (lf 86322065875085) (lf 15570214920) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 882806692101259286) (lf 48933166964805) (lf 48933166964805)) (lf 974935) (lf 125351439925259)) (node (node (lf 125355869642884) (lf 96760244731912) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465229) (lf 127557845057568) (lf 5436465229) (lf 5436465229)) (lf 3227927) (lf 704564))) (node (node (node (lf 614411) (lf 9150593961442522431532) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 6493929530858903093260) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 1071984267951456326) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 1220629) (lf 126450951569466) (lf 1220629) (lf 1220629)) (node (lf 106115691421873) (lf 7674593213570546450452) (lf 106115691421873) (lf 106115691421873)) (lf 893029) (lf 1138760)) (node (node (lf 6375596059) (lf 891789696731021320) (lf 6375596059) (lf 6375596059)) (node (lf 13893198019) (lf 7969903249436533407766) (lf 13893198019) (lf 13893198019)) (lf 136905775325369) (lf 774704902646890524)) (node (node (lf 95669055742090) (lf 127554354970632) (lf 95669055742090) (lf 95669055742090)) (node (lf 14564237461) (lf 972878685722574886) (lf 14564237461) (lf 14564237461)) (lf 3178789) (lf 12885426234)))) (node (node (node (node (lf 77978150488493595035746308) (lf 868424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 999895880608120840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973401673) (lf 7674737344151785357360) (lf 5973401673) (lf 5973401673)) (lf 3473717)) (node (node (lf 385055) (lf 1026943867054456884) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 891813890684928012) (lf 105015642841239) (lf 105015642841239)) (lf 130307497435301) (lf 3408249)) (node (node (lf 5972877333) (lf 1117004865827602504) (lf 5972877333) (lf 5972877333)) (node (lf 15235375299) (lf 7969687076654419230742) (lf 15235375299) (lf 15235375299)) (lf 16040706222) (lf 105557411708939)) (node (node (lf 2886000675) (lf 693636807732150280) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 101166881308704) (lf 114912724033677) (lf 114912724033677)) (lf 17249018081) (lf 85767678918684))) (node (node (node (lf 1409359877) (lf 136354475212896) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 936856480001851400) (lf 11879702699) (lf 11879702699)) (node (lf 1567305453124812828) (lf 999907981276201030) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 918834385313693750) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 7305586274501646270484) (lf 34638576050203) (lf 34638576050203)) (lf 135805726957799) (lf 3383707)) (node (node (lf 10537361555) (lf 9150611993433217990732) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 7969732112650693017622) (lf 47834058006599) (lf 47834058006599)) (lf 2023603) (lf 112159246434380)) (node (node (lf 55528894275619) (lf 747682203089190920) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 891820483057057824) (lf 7449862223) (lf 7449862223)) (lf 3227913) (lf 112161729380396))) (node (node (node (lf 188423) (lf 94565114003500) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 127557845057544) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944727638820388896) (lf 7969885260326791331908) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408215)) (node (node (lf 1543675923) (lf 7114129466) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 747678904554356756) (lf 864796144030826654) (lf 864796144030826654)) (lf 16644907238) (lf 85769020735499)) (node (node (lf 86321998758028) (lf 114357061681184) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964745) (lf 127555698081814) (lf 48933166964745) (lf 48933166964745)) (lf 7986667575) (lf 10469408796)) (node (node (lf 10847144912192639614982) (lf 108856349032456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223437) (lf 7969759141945038684196) (lf 6510223437) (lf 6510223437)) (lf 3195163) (lf 868404))) (node (node (node (lf 1663115) (lf 100061329932340) (lf 1663115) (lf 1663115)) (node (lf 11363716796102272647188) (lf 828747003226963980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789635) (lf 1044957173836922968) (lf 15369789635) (lf 15369789635)) (lf 3457383)) (node (node (lf 10537312403) (lf 1035933474257174592) (lf 10537312403) (lf 10537312403)) (node (lf 869299194305118384) (lf 936849887495585812) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315693613) (lf 15033491552)) (node (node (lf 12819095707) (lf 675621309442588680) (lf 12819095707) (lf 12819095707)) (node (lf 51132727140427) (lf 8191327228716233981974) (lf 51132727140427) (lf 51132727140427)) (lf 136904835801273) (lf 918820090991247388)) (node (node (lf 26941055131685) (lf 891803990382395400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1605780) (lf 7969885243834116915238) (lf 1605780) (lf 1605780)) (lf 3162407) (lf 15033172026)))) (node (node (node (node (lf 1335429) (lf 125358016593996) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 108863999754248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8120967257) (lf 8191327243009885143088) (lf 8120967257) (lf 8120967257)) (lf 3424567)) (node (node (lf 1302673) (lf 100060390441014) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 7453340366678639755276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1062975421309026468) (lf 3506553)) (node (node (lf 2214764553) (lf 1026943867054456904) (lf 2214764553) (lf 2214764553)) (node (lf 11953832472922519257092) (lf 101165136347158) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 202317522370640) (lf 5771837447)) (node (node (lf 11476967587) (lf 792716001010696200) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 127555160375328) (lf 936861435992506508) (lf 936861435992506508)) (lf 3162371) (lf 1116978477548617756))) (node (node (node (lf 2483134469) (lf 136354877866086) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 909835981346619400) (lf 11745452199) (lf 11745452199)) (node (lf 15101321423) (lf 972891881070067792) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 5435957261) (lf 9150503894947532996662) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 1044917586854330388) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 135805324288167) (lf 3506559)) (node (node (lf 18143888236557) (lf 1117015860944044118) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 7969741119849947774998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958565) (lf 1117004866834595916)) (node (node (lf 10773348923200854310916) (lf 882790193923571720) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040730831) (lf 127556502716448) (lf 16040730831) (lf 16040730831)) (lf 3260685) (lf 126455380754476))) (node (node (node (lf 1368199) (lf 1116987273641525292) (lf 1368199) (lf 1368199)) (node (lf 105564995960976) (lf 5534689831825006821388) (lf 105564995960976) (lf 105564995960976)) (node (lf 141302345441489) (lf 1044949475913236548) (lf 141302345441489) (lf 141302345441489)) (lf 3408225)) (node (node (lf 3422740499) (lf 1035940071326974010) (lf 3422740499) (lf 3422740499)) (node (lf 864796144030826654) (lf 882786895388737556) (lf 864796144030826654) (lf 864796144030826654)) (lf 13355938164705535475754) (lf 425991)) (node (node (lf 103364630315148) (lf 675616911396012040) (lf 103364630315148) (lf 103364630315148)) (node (lf 48933703852041) (lf 7674728322658879438870) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 10469572636)) (node (node (lf 1035923583015338118) (lf 15569518600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556881) (lf 891813892295540772) (lf 123709085556881) (lf 123709085556881)) (lf 3391773) (lf 12214403126))) (node (node (node (lf 81000833945388945089052676) (lf 918839882200645684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 855760899175350284) (lf 34638307581975) (lf 34638307581975)) (lf 1876069) (lf 3457387)) (node (node (lf 3691175955) (lf 8486421113790339317824) (lf 3691175955) (lf 3691175955)) (node (lf 1153027620231119024) (lf 7305793440084505690132) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906480301) (lf 16644104312)) (node (node (lf 14966841503) (lf 747678904554258440) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 101165404782618) (lf 44535388872717) (lf 44535388872717)) (lf 1121531562716496056) (lf 7527091322972686172188)) (node (node (lf 11068532859376786292748) (lf 127554489204744) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106488855) (lf 7969786166841337839658) (lf 48934106488855) (lf 48934106488855)) (lf 3195179) (lf 16643981370)))) (node (node (node (node (lf 1597575) (lf 15033172054) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 15570763784) (lf 3288719399) (lf 3288719399)) (node (lf 14966939803) (lf 1071961177267748926) (lf 14966939803) (lf 14966939803)) (lf 3440955)) (node (node (lf 1433739) (lf 1116992771199549494) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 7969930265536739541004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 56631493189671) (lf 3375485)) (node (node (lf 1261056276323024904) (lf 126450951569480) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 15369609413) (lf 936831191234117654) (lf 15369609413) (lf 15369609413)) (lf 974965) (lf 136347495383051)) (node (node (lf 12013854883) (lf 891795194289242120) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 111063023042592) (lf 5436465227) (lf 5436465227)) (lf 3293443) (lf 9150593952646429409308))) (node (node (node (lf 10000375941) (lf 94562832252972) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 127556636950536) (lf 16040452263) (lf 16040452263)) (node (lf 53332690051153) (lf 127557845844056) (lf 53332690051153) (lf 53332690051153)) (lf 3162443)) (node (node (lf 3288604689) (lf 1008906379203444790) (lf 3288604689) (lf 3288604689)) (node (lf 105565801250972) (lf 6493947549655459119124) (lf 105565801250972) (lf 105565801250972)) (lf 9076870068535266394310) (lf 9060401163)) (node (node (lf 10477894764999764770828) (lf 1117019159479009382) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 126457193447558) (lf 7305703369191469744150) (lf 126457193447558) (lf 126457193447558)) (lf 8121147495) (lf 125351037157387)) (node (node (lf 125355869642914) (lf 972862187813158920) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 127556636950560) (lf 14966972615) (lf 14966972615)) (lf 3211535) (lf 475188))) (node (node (node (lf 9740205138888510980100) (lf 918828889097732140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 7674512144379207122956) (lf 3959857203) (lf 3959857203)) (node (lf 140752589668560) (lf 8191291226307494019142) (lf 140752589668560) (lf 140752589668560)) (lf 3375461)) (node (node (lf 12013707411) (lf 7114244154) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 127553281196052) (lf 175926223028272) (lf 175926223028272)) (lf 893035) (lf 475147)) (node (node (lf 4228128799) (lf 765688905285599240) (lf 4228128799) (lf 4228128799)) (node (lf 58829174317131) (lf 7674737329858134196246) (lf 58829174317131) (lf 58829174317131)) (lf 206716307144792) (lf 125354795368476)) (node (node (lf 58827831877675) (lf 101166075904008) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 1044943976207532068) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178785) (lf 125356540198966))) (node (node (node (lf 95118293049477) (lf 136347495497780) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 7969732107153134878732) (lf 105015777091763) (lf 105015777091763)) (lf 107598678076771388835266596) (lf 3408241)) (node (node (lf 84023517546408279781031942) (lf 8412724209487914467392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 7674755343157132083220) (lf 5033746499) (lf 5033746499)) (lf 909419) (lf 918828891043889196)) (node (node (lf 6509830173) (lf 855765297221763080) (lf 6509830173) (lf 6509830173)) (node (lf 100344827939109294114897932) (lf 7969885237237047148570) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2105581) (lf 1026906483658801180)) (node (node (lf 130303739125901) (lf 891806189405683720) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 882806693846089776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325) (lf 125357211287616))))) (node (node (node (node (node (lf 286739) (lf 704584) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 891809487940616200) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769431) (lf 7305793455477668479024) (lf 66526963769431) (lf 66526963769431)) (lf 3375413)) (node (node (lf 7527046286980976582794) (lf 1117004865827602484) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 828759097855049740) (lf 135802102669479) (lf 135802102669479)) (lf 130307766132933) (lf 3391859)) (node (node (lf 819742003734659206) (lf 1035933474525855808) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 693636808134836246) (lf 15235326147) (lf 15235326147)) (lf 16040902862) (lf 112159246352436)) (node (node (lf 87046201075363972919820304) (lf 972858889278226440) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713566560397) (lf 972868784883023904) (lf 112713566560397) (lf 112713566560397)) (lf 210014640652382) (lf 864776897476165660))) (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 127556100014088) (lf 7449468971) (lf 7449468971)) (node (lf 6510321741) (lf 909835988728627270) (lf 6510321741) (lf 6510321741)) (lf 3408193)) (node (node (lf 1433759) (lf 100061330079798) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 6493929535256949604372) (lf 16644513974) (lf 16644513974)) (lf 131407277777123) (lf 3506557)) (node (node (lf 10404224882845061103626) (lf 1008918473831350348) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1630279) (lf 6272631657866327261206) (lf 1630279) (lf 1630279)) (lf 679987) (lf 9060401224)) (node (node (lf 1351717) (lf 127553415331848) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 130854232637472) (lf 6375989323) (lf 6375989323)) (lf 3547567) (lf 11543199788))) (node (node (node (lf 13221798021) (lf 819749697295401004) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681342992) (lf 999913472794427400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12986944728738600517712) (lf 7969885257028256448574) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490125)) (node (node (lf 14027202705) (lf 112155286896698) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 8191048004439824875540) (lf 4228341815) (lf 4228341815)) (lf 136904835916005) (lf 85771235573788)) (node (node (lf 103914386186389) (lf 792710508083281932) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 891813891356016662) (lf 40136939708425) (lf 40136939708425)) (lf 974903) (lf 1117018060974129252)) (node (node (lf 56628540137507) (lf 12348293128) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465225) (lf 1071975465952673824) (lf 5436465225) (lf 5436465225)) (lf 3408153) (lf 15033172020))) (node (node (node (lf 1155211) (lf 1026915280154820652) (lf 1155211) (lf 1155211)) (node (lf 100067571941522) (lf 7231799293808627335180) (lf 100067571941522) (lf 100067571941522)) (node (lf 6778806339) (lf 8191327260602071187536) (lf 6778806339) (lf 6778806339)) (lf 3359079)) (node (node (lf 3556941843) (lf 136347495776314) (lf 3556941843) (lf 3556941843)) (node (lf 106115691389105) (lf 7969741118750436147220) (lf 106115691389105) (lf 106115691389105)) (lf 893005) (lf 13690830855)) (node (node (lf 6375596055) (lf 936825693675814920) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 7969930271034297679894) (lf 927853687049044106) (lf 927853687049044106)) (lf 141303956185305) (lf 7527046286976412385308)) (node (node (lf 94569476931722) (lf 792724797103849480) (lf 94569476931722) (lf 94569476931722)) (node (lf 1769668) (lf 127555698212902) (lf 1769668) (lf 1769668)) (lf 3195173) (lf 589882)))) (node (node (node (node (lf 1106053) (lf 16643981384) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 127555160375304) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8120901719) (lf 7969885249331675054128) (lf 8120901719) (lf 8120901719)) (lf 3522869)) (node (node (lf 81605370723245044590002182) (lf 1117015860944044084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 936849886958714892) (lf 100617327796375) (lf 100617327796375)) (lf 1062977070778040516) (lf 3424633)) (node (node (lf 2214780937) (lf 123151745466440) (lf 2214780937) (lf 2214780937)) (node (lf 1613893) (lf 738672804677025814) (lf 1613893) (lf 1613893)) (lf 131407076245678) (lf 4832313355)) (node (node (lf 3422871587) (lf 82465519747080) (lf 3422871587) (lf 3422871587)) (node (lf 130306155323533) (lf 882802288551657504) (lf 130306155323533) (lf 130306155323533)) (lf 17249018049) (lf 8486421093999130017820))) (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 972885277557686280) (lf 11879702695) (lf 11879702695)) (node (lf 1826911) (lf 127556637884486) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 1140957193) (lf 8265060179407863906358) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629418) (lf 7674521155976508391444) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 131407277777095) (lf 3408255)) (node (node (lf 711654513434574986) (lf 1035940071595622476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630151028807) (lf 828753600967917590) (lf 56630151028807) (lf 56630151028807)) (lf 1859763) (lf 1008918475777507404)) (node (node (lf 55528894341157) (lf 792718200033984520) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 936856480001851424) (lf 14027448523) (lf 14027448523)) (lf 3178765) (lf 11543429164))) (node (node (node (lf 319495) (lf 1116987273641410604) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 1071975465952673800) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025179345) (lf 1044943978355015748) (lf 123710025179345) (lf 123710025179345)) (lf 3178845)) (node (node (lf 1812111379) (lf 136347495497786) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 792714901499150356) (lf 105565935550638) (lf 105565935550638)) (lf 16644907236) (lf 1116978478555529244)) (node (node (lf 103364630364308) (lf 999913474338046032) (lf 103364630364308) (lf 103364630364308)) (node (lf 48933703852101) (lf 1071957876451164182) (lf 48933703852101) (lf 48933703852101)) (lf 16712130791) (lf 100066027552796)) (node (node (lf 88859811120685952352403462) (lf 114354578259976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223433) (lf 828759099465662500) (lf 6510223433) (lf 6510223433)) (lf 3244315) (lf 16643981364))) (node (node (node (lf 1155085) (lf 1008906378532012084) (lf 1155085) (lf 1155085)) (node (lf 1387172460461588500) (lf 7010456379322219577356) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15369789603) (lf 1071984269159415896) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 10537312389) (lf 105560230395968) (lf 10537312389) (lf 10537312389)) (node (lf 9445602264933595545776) (lf 972878684514615316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7315497005) (lf 15033171979)) (node (node (lf 14966579355) (lf 693635708220506120) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 1044953870872805398) (lf 44535388921869) (lf 44535388921869)) (lf 1153058410315186392) (lf 1008892084880834588)) (node (node (lf 26941055131661) (lf 936839987327189000) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497120404) (lf 7969930279830390702118) (lf 14497120404) (lf 14497120404)) (lf 3211559) (lf 15301640250)))) (node (node (node (node (lf 1597573) (lf 126457528238156) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 114361557975048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901705) (lf 882809992917844030) (lf 8120901705) (lf 8120901705)) (lf 3522871)) (node (node (lf 1433745) (lf 918834384642457654) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 7969876222341210996748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1062977070777794724) (lf 3539321)) (node (node (lf 5972959253) (lf 123152416637000) (lf 5972959253) (lf 5972959253)) (node (lf 13758931139) (lf 855766396733489174) (lf 13758931139) (lf 13758931139)) (lf 202317522370608) (lf 5771837451)) (node (node (lf 12013838499) (lf 101165136265224) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697804) (lf 104465953177632) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3187075) (lf 8412724189696705167388))) (node (node (node (lf 4630618117) (lf 16643981418) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 936857579513495560) (lf 12819226795) (lf 12819226795)) (node (lf 15101321375) (lf 999913478834339920) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 2214731785) (lf 1008906378532274230) (lf 2214731785) (lf 2214731785)) (node (lf 12953559213) (lf 6051225691885624573972) (lf 12953559213) (lf 12953559213)) (lf 128108608413863) (lf 3539327)) (node (node (lf 15944730714125) (lf 1026943867457142880) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 6494019608349008805910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958517) (lf 1117004867103031372)) (node (node (lf 125905692565667) (lf 891797393312530440) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 936857579513495584) (lf 13893198023) (lf 13893198023)) (lf 3293453) (lf 11543593004))) (node (node (node (lf 1630343) (lf 918828887755554860) (lf 1630343) (lf 1630343)) (node (lf 105564995944592) (lf 666609712812425228) (lf 105564995944592) (lf 105564995944592)) (node (lf 1153045214564909264) (lf 8191327254005001420868) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440993)) (node (node (lf 5570224147) (lf 112157300195386) (lf 5570224147) (lf 5570224147)) (node (lf 105015575691422) (lf 891794094777696276) (lf 105015575691422) (lf 105015575691422)) (lf 13355938164705535279146) (lf 425995)) (node (node (lf 1302559) (lf 693631310173929480) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095364) (lf 7969876227838769135638) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1693419988264583256) (lf 112160655638556)) (node (node (lf 1035927981531652230) (lf 130849265942536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159329751244) (lf 936849888569327652) (lf 123159329751244) (lf 123159329751244)) (lf 3473693) (lf 112162400469046))) (node (node (node (lf 81000834017446539126980612) (lf 1026926274868150324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633159703) (lf 891789696731185164) (lf 65424633159703) (lf 65424633159703)) (lf 13134604257418382426180) (lf 3539307)) (node (node (lf 3691241495) (lf 918839884214009920) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620096901296) (lf 7674737328758622568468) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 130307430383788) (lf 16644137080)) (node (node (lf 2214846493) (lf 765693303332175880) (lf 2214846493) (lf 2214846493)) (node (lf 51132458639373) (lf 855768595756744730) (lf 51132458639373) (lf 51132458639373)) (lf 1153058409375531192) (lf 8264961085922410414108)) (node (node (lf 97318390292621) (lf 792726996127137800) (lf 97318390292621) (lf 97318390292621)) (node (lf 47834326425623) (lf 891813892698193962) (lf 47834326425623) (lf 47834326425623)) (lf 3244331) (lf 12885491776)))) (node (node (node (node (lf 1204363) (lf 15301640278) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 130854232637448) (lf 4228259887) (lf 4228259887)) (node (lf 1818826) (lf 891820490707484740) (lf 1818826) (lf 1818826)) (lf 3473723)) (node (node (lf 1695883) (lf 8486367065097252634678) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 8191327223218675843084) (lf 136902151184567) (lf 136902151184567)) (lf 61029808136231) (lf 3391869)) (node (node (lf 1261056276323008520) (lf 136347495776328) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13758931077) (lf 972859988789952534) (lf 13758931077) (lf 13758931077)) (lf 958563) (lf 918839886160166976)) (node (node (lf 15235080355) (lf 909809593067159560) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 114361557975072) (lf 5436465223) (lf 5436465223)) (lf 3318163) (lf 1035913683316555804))) (node (node (node (lf 11074117765) (lf 918828887084269612) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 936859778536783880) (lf 16040583343) (lf 16040583343)) (node (lf 53332690018385) (lf 1071975470918910040) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 5436088337) (lf 1026920777712959542) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 828747003763834900) (lf 1564735) (lf 1564735)) (lf 9076870068535266394278) (lf 136348502523915)) (node (node (lf 10478164982626875818004) (lf 81371712356360) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 126457663250566) (lf 7969786155846221561878) (lf 126457663250566) (lf 126457663250566)) (lf 8121147479) (lf 7114244107)) (node (node (lf 1026915284114751620) (lf 127553683800072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 972891874627551264) (lf 16040714439) (lf 16040714439)) (lf 3244303) (lf 12885426228))) (node (node (node (lf 106507) (lf 9150503889449974857772) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 675616912067182604) (lf 3557187603) (lf 3557187603)) (node (lf 140752589619408) (lf 1044949476047454278) (lf 140752589619408) (lf 140752589619408)) (lf 3391845)) (node (node (lf 10403111059) (lf 136347495612474) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 7674584206371291693076) (lf 175926223028256) (lf 175926223028256)) (lf 7315742821) (lf 12886007872)) (node (node (lf 6375612447) (lf 792710503452475400) (lf 6375612447) (lf 6375612447)) (node (lf 12175202411205714526218) (lf 7969885235038023893014) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 141303956300009) (lf 126454307012636)) (node (node (lf 90067113590792198824411146) (lf 882795691481792520) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329751184) (lf 7969930278730879074340) (lf 123159329751184) (lf 123159329751184)) (lf 3211553) (lf 126456051843126))) (node (node (node (lf 112711552966797) (lf 112155958018100) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 7305676342096147333132) (lf 101717107957927) (lf 101717107957927)) (lf 13134604257418382180388) (lf 3441009)) (node (node (lf 819742003734659206) (lf 8486511185782886891584) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5570617411) (lf 7969930269934786052116) (lf 5570617411) (lf 5570617411)) (lf 909415) (lf 94567060389932)) (node (node (lf 53328528777233) (lf 882786895388639240) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 101166075904032) (lf 114912724082885) (lf 114912724082885)) (lf 2105533) (lf 85769020981276)) (node (node (lf 103915728511141) (lf 999892582073188360) (lf 103915728511141) (lf 103915728511141)) (node (lf 103367511432038939215151126) (lf 891813893100847152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178801) (lf 126456722931776))))) (node (node (node (node (node (lf 548883) (lf 15033172040) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 936845484885409800) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510288983) (lf 7674728336952530599984) (lf 6510288983) (lf 6510288983)) (lf 3391797)) (node (node (lf 7527046286980775231620) (lf 123151745466420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 7453277316283856453644) (lf 135802102669463) (lf 135802102669463)) (lf 130307766132901) (lf 3252619)) (node (node (lf 2214780949) (lf 112155958018120) (lf 2214780949) (lf 2214780949)) (node (lf 13624729795) (lf 7231817313704694988822) (lf 13624729795) (lf 13624729795)) (lf 16040902830) (lf 9060401204)) (node (node (lf 2617548835) (lf 999880487445102600) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 101166478606368) (lf 130305886871693) (lf 130305886871693)) (lf 210014640652350) (lf 9150449837458353291292))) (node (node (node (lf 7158066364012550996100) (lf 126458870415456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 891820483057057800) (lf 4228243495) (lf 4228243495)) (node (lf 6510321693) (lf 936857586492899398) (lf 6510321693) (lf 6510321693)) (lf 3440961)) (node (node (lf 1695903) (lf 1008906378532159542) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 828744804740546580) (lf 136352328261814) (lf 136352328261814)) (lf 128108608643271) (lf 3539325)) (node (node (lf 87421711769747) (lf 9150593979034708475980) (lf 87421711769747) (lf 87421711769747)) (node (lf 47833655337027) (lf 6493992586751244533782) (lf 47833655337027) (lf 47833655337027)) (lf 13651122103079349665842) (lf 9328836680)) (node (node (lf 29140078338083) (lf 1071939182068416520) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989319) (lf 972881979022753824) (lf 6375989319) (lf 6375989319)) (lf 3383707) (lf 105564659515436))) (node (node (node (lf 1105927) (lf 94562832302124) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 127557308121096) (lf 106114751783085) (lf 106114751783085)) (node (lf 12986944728738600517664) (lf 7969930293024530235454) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342673)) (node (node (lf 114361021636748) (lf 123151745351738) (lf 114361021636748) (lf 114361021636748)) (node (lf 106115691372719) (lf 1044919785877618708) (lf 106115691372719) (lf 106115691372719)) (lf 136355080093924) (lf 864776894657298443)) (node (node (lf 103914386186381) (lf 936825696159399948) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852103) (lf 936849887629803542) (lf 48933703852103) (lf 48933703852103)) (lf 7986798679) (lf 136347495776267)) (node (node (lf 10846928735012479320070) (lf 104457765650440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395977) (lf 127558247759904) (lf 53331750395977) (lf 53331750395977)) (lf 3490073) (lf 15301640244))) (node (node (node (lf 1269899) (lf 1116987273641803820) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703204) (lf 7969669056758351577100) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181492323) (lf 1044953874765119568) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 29139004465171) (lf 918839882200711232) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115557171377) (lf 7674638249566820237332) (lf 106115557171377) (lf 106115557171377)) (lf 892973) (lf 13690830859)) (node (node (lf 6375858207) (lf 999876089398525960) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 8191291199919214952470) (lf 1679437) (lf 1679437)) (lf 141303956185273) (lf 9150359765465805717532)) (node (node (lf 95668988559498) (lf 101166210138120) (lf 95668988559498) (lf 95668988559498)) (node (lf 1769620) (lf 7969876236634862157862) (lf 1769620) (lf 1769620)) (lf 3227941) (lf 13690830906)))) (node (node (node (node (lf 1138821) (lf 13690912844) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 104465953177608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769417) (lf 8191246178216592326704) (lf 66526963769417) (lf 66526963769417)) (lf 3359031)) (node (node (lf 1187979) (lf 125351439925300) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 972878683977744396) (lf 135802505322647) (lf 135802505322647)) (lf 1062977070778040484) (lf 3449251)) (node (node (lf 5972959255) (lf 7114244168) (lf 5972959255) (lf 5972959255)) (node (lf 55530236715075) (lf 747680004065984534) (lf 55530236715075) (lf 55530236715075)) (lf 7449976913) (lf 112159246352442)) (node (node (lf 6644097059) (lf 738672804676943880) (lf 6644097059) (lf 6644097059)) (node (lf 130305886822541) (lf 891809487940616224) (lf 130305886822541) (lf 130305886822541)) (lf 17248821441) (lf 918820093004709916))) (node (node (node (lf 4630585349) (lf 15301689444) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 999906875724562440) (lf 12819243183) (lf 12819243183)) (node (lf 6510338135) (lf 1071965575314260038) (lf 6510338135) (lf 6510338135)) (lf 3162439)) (node (node (lf 2214731789) (lf 8412634131997808754742) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814629402) (lf 7969669061156398088212) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 131407277777063) (lf 3441023)) (node (node (lf 1286173) (lf 9150621000632472748108) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 7231871356900223533078) (lf 56630687899719) (lf 56630687899719)) (lf 16510632114) (lf 112157300195339)) (node (node (lf 55528894275589) (lf 101165404733448) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448519) (lf 972885277557686304) (lf 14027448519) (lf 14027448519)) (lf 3195149) (lf 123156845821996))) (node (node (node (lf 581639) (lf 94563771940908) (lf 581639) (lf 581639)) (node (lf 97318457409680) (lf 127558247759880) (lf 97318457409680) (lf 97318457409680)) (node (lf 141302345490649) (lf 7969903274725300846660) (lf 141302345490649) (lf 141302345490649)) (lf 3318163)) (node (node (lf 5570207763) (lf 1008918473160097850) (lf 5570207763) (lf 5570207763)) (node (lf 105565935550622) (lf 101165002129428) (lf 105565935550622) (lf 105565935550622)) (lf 61030076604459) (lf 11543830572)) (node (node (lf 103364630364300) (lf 1071975466422616152) (lf 103364630364300) (lf 103364630364300)) (node (lf 44535120437257) (lf 7969849206241004863510) (lf 44535120437257) (lf 44535120437257)) (lf 16712130743) (lf 10469457948)) (node (node (lf 127005875298467) (lf 118753161641992) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553310987325458780586000) (lf 7969786163542802956324) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277083) (lf 12214288438))) (node (node (node (lf 42334217805837) (lf 112155286782004) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 7453178237092054122508) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 3391851)) (node (node (lf 85771907383428) (lf 918839882871832640) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 127555698065428) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906676941) (lf 15301640203)) (node (node (lf 12819095703) (lf 81366008102920) (lf 12819095703) (lf 12819095703)) (node (lf 42336231399437) (lf 8781623039076013375510) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315186360) (lf 1026906483658752028)) (node (node (lf 24741897609229) (lf 972868784883023880) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 8191327237512327004198) (lf 52232775721031) (lf 52232775721031)) (lf 3227943) (lf 15435874362)))) (node (node (node (node (lf 1204359) (lf 13691076684) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 118759604551688) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 891817192172601406) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 1695889) (lf 1008906378532044854) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 7674737324360576057356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892455) (lf 3187075)) (node (node (lf 5972959241) (lf 1117015860944044104) (lf 5972959241) (lf 5972959241)) (node (lf 125907840311491) (lf 882787994900365334) (lf 125907840311491) (lf 125907840311491)) (lf 1657385143260282928) (lf 7114014731)) (node (node (lf 15235063971) (lf 855766396733407240) (lf 15235063971) (lf 15235063971)) (node (lf 1062962225558880396) (lf 107764488110112) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195139) (lf 8486511165991677591580))) (node (node (node (lf 2483200005) (lf 819749693805723692) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 972886377069330440) (lf 16040452267) (lf 16040452267)) (node (lf 123160269275294) (lf 127557308973136) (lf 123160269275294) (lf 123160269275294)) (lf 3457353)) (node (node (lf 3288473609) (lf 1116992771199778870) (lf 3288473609) (lf 3288473609)) (node (lf 12953559197) (lf 6125012668180596998164) (lf 12953559197) (lf 12953559197)) (lf 127008828350631) (lf 1105931)) (node (node (lf 18143888187405) (lf 1035951066711900256) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486173379) (lf 7969759134248457289750) (lf 127007486173379) (lf 127007486173379)) (lf 2023543) (lf 123154362794070)) (node (node (lf 125905692565637) (lf 909811792090447880) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 972886377069330464) (lf 14966972619) (lf 14966972619)) (lf 3326221) (lf 136350985551916))) (node (node (node (lf 4899020805) (lf 8412634126500250615852) (lf 4899020805) (lf 4899020805)) (node (lf 1466419) (lf 828743704692031500) (lf 1466419) (lf 1466419)) (node (lf 123709958062288) (lf 1044953873959813188) (lf 123709958062288) (lf 123709958062288)) (lf 3490145)) (node (node (lf 10134659219) (lf 1117004865827602490) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 936830091722489876) (lf 1581121) (lf 1581121)) (lf 13355929156955920744490) (lf 12214255623)) (node (node (lf 2214846491) (lf 76967961526280) (lf 2214846491) (lf 2214846491)) (node (lf 12101460473106039078920) (lf 8191237156723686408214) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 206716307161204) (lf 10469687324)) (node (node (lf 1400875) (lf 765702099425329160) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 127555698196516) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3490077) (lf 12214517814))) (node (node (node (lf 81000834017453136398098442) (lf 112155286896692) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11437512784544503578646) (lf 909804095509102604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13134604257418382426148) (lf 3285391)) (node (node (lf 5838725143) (lf 9150503900445091135552) (lf 5838725143) (lf 5838725143)) (node (lf 4765294659) (lf 7969885233938512265236) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 94561490010123)) (node (node (lf 53328528793629) (lf 792714901499052040) (lf 53328528793629) (lf 53328528793629)) (node (lf 100344827939109294114947140) (lf 891813891624452122) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 893021) (lf 8412535038512355262492)) (node (node (lf 130304007577771) (lf 101166478606344) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 7969876238833885413418) (lf 52232641372183) (lf 52232641372183)) (lf 3309867) (lf 12885606464)))) (node (node (node (node (lf 1335435) (lf 15435874390) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 891817184522125320) (lf 7449485359) (lf 7449485359)) (node (lf 1818778) (lf 936856486981271620) (lf 1818778) (lf 1818778)) (lf 3522875)) (node (node (lf 1302663) (lf 864791191127326774) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 675621310113693716) (lf 12886417590) (lf 12886417590)) (lf 65427854647335) (lf 3416479)) (node (node (lf 1269787) (lf 112157300277324) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 999881586956828694) (lf 125907840311429) (lf 125907840311429)) (lf 974947) (lf 105562176667712)) (node (node (lf 12013887651) (lf 936831191234035720) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 118759604551712) (lf 6376005711) (lf 6376005711)) (lf 3449251) (lf 1116978477548781596))) (node (node (node (lf 13221601413) (lf 1116987273641361452) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 972888576092618760) (lf 1450033) (lf 1450033)) (node (lf 53332690018337) (lf 1071978769453793374) (lf 53332690018337) (lf 53332690018337)) (lf 3244363)) (node (node (lf 5436219409) (lf 918839882200645690) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 7010456383720266088468) (lf 35738356244535) (lf 35738356244535)) (lf 9076843046387410583718) (lf 774704906874748956)) (node (node (lf 10478164982626875817996) (lf 108859503460360) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1035941177349128326) (lf 8191147084731138834454) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147447) (lf 136348502523990)) (node (node (lf 125355399856260) (lf 90162369658888) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 127557308121120) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 589876))) (node (node (node (lf 221195) (lf 1116987273641639980) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 6051207673089068548108) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 1044953874094030918) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 12013723795) (lf 1026943867054456890) (lf 12013723795) (lf 12013723795)) (node (lf 175926222913568) (lf 7969732111551181389844) (lf 175926222913568) (lf 175926222913568)) (lf 7315742797) (lf 12885426187)) (node (node (lf 2080595991) (lf 101164465094664) (lf 2080595991) (lf 2080595991)) (node (lf 13893214411) (lf 8191246163922941165590) (lf 13893214411) (lf 13893214411)) (lf 141303956299961) (lf 10469851164)) (node (node (lf 90068884478223274941366282) (lf 891802890870751240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734800) (lf 8191327236412815376420) (lf 123159329734800) (lf 123159329734800)) (lf 3277089) (lf 12214681654))) (node (node (node (lf 6346382602072256233604) (lf 1008918473160097844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 7453250294686092181516) (lf 105015777091735) (lf 105015777091735)) (lf 128108474425541) (lf 3457393)) (node (node (lf 86871553228934) (lf 1008911876761583680) (lf 86871553228934) (lf 86871553228934)) (node (lf 6644359235) (lf 1044949472692011028) (lf 6644359235) (lf 6644359235)) (lf 909391) (lf 9060171828)) (node (node (lf 53330676293661) (lf 891794094777597960) (lf 53330676293661) (lf 53330676293661)) (node (lf 130306155323595) (lf 972867685371379744) (lf 130306155323595) (lf 130306155323595)) (lf 1941693) (lf 1116978477548388380)) (node (node (lf 97318390243469) (lf 127554757672968) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511405016791359471638) (lf 936849889374634032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211569) (lf 12885770304))))))
set_option maxRecDepth 524288 in
private def p20552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d602e85b48c7b017431e45bb80ba16ea340c04d0d091676057859c8007013c0014161844e058233bc041193519ce02e8d1e8cdb01040dc466986a6325a02dc04900b511e6299847888f714cc23d412180be04820e3c04d038d01d602e807483bf01840ef412380be048a092c05f02490cce027833280e301740384335809e0cd20e5c04d0395073602681cc839301340e4435d80c60d72039c05d00e501de02e807686ef0f2c1bb426b8a6a09aa134c53504d109b629a826c84cf14d413345578a62155a2adc5310ab511f6299847c88eb14cc23a44778a6611da32fc68f0cd11966347865e8c771a7c34145d38d3e174a2ccc6870b31179e34385e68b731a5c2dc45938d2e164a315c6970c7518a631586288c3f18ac30f460d8c5618322ecc62b0bb1195e32c86568c8b196432246398cb218e22ebc6590bad19ae34086728ccb1a0433546438d02190a31bc6810c6d198634086608a4f1aac293464f8d5619b2323c6ab0cc9188631086468bd3193c2f445df8cee177a2cbc6990b2d179634c85e48af31a9c2bc469d8d4a15e2341c69d0af1193635185788b371a842bc45278d06149a215c64d0855002e2cd800a8b33166400545978b2e002a2c9c593001508b6029822c99db14d46764c9f8082327a642c0551909021e03280868107019404141d180a607421b2c06b06c9074e02981d283ab014c0ea41e780d2079a0f0c06903c1078e03481e283cb01a40f2410580a20412040c065010101fe032807e810b019404240ff80a203fa096c06702590cee02a833a867b015419e4c8f860e323a69ac4ef0b0134ce1c583d88bf71a042fd4cd7843a02ec16c82448be7335c2f94d318b1e34be15a8c7a998b0254286433f80aa0cfa179c56b08310bae179857d05d5172634b85c88b6b086c0588cc503da16d2696c05d016207c401980709a57084c06082529a5303640134d278776130a31ec1f1016217f2317c0c5076202aa2ddc59500e916a631785a8811b02342dd86990c79348646a850311a505860b0805f1a41349604b80a9049d19be337869f1a471ab42c24d2181a209cc07d4d1f805201d268ec09704a516f604685bd0b56016a2e0c5c10119346e04980a5049d16e62dc808c8d0b331c0e445f18d3e1a1429345b580e216d42f84d1985821f3a320c00b011a19042cb4d1785ca0aa268ac0d71a21040602881009a2702a41ee4d1180a205c407f462d8d0e18b2687c1930421343606b80fc8c6b188431a4d0b85ca094a2cac595011934262dd808c99f701a467d4d03814a340a0eec06103b933c62988cf09a0f0b0416d4d058d5a186634f86189a07024c1294d018ad60aa219cc055075e0c0419c45f78bee16d632785b499ff1a343134cfd858217ba67dc1990466079a116c22d03a133e62ab8cf78af21a2c34f869c99eb0c6c2494cc399860612679c05101ae0402118c23119cd33c629c85568d1b1a3c34645bf8b7e0232311c53504b609a230bc6230c2d33be2a1842f0b1133b612d826699d705ac16a4ce984be0b141574ce78766142a354c6ab0d5232da672c3bf0a15338e11e850a8bdf14d42f740fd80a205bc07e45ef84b6338a2e1c6870bdd16ae34385aa8207014408140fb809602342e180fa99c7099c0ce82ae99c31aac30b4cdf814e0b522d7c6990b5d33762d38588999f31d432d46338a4e333c32d45eb8bda1a642f9459d82ae04cc04680730b2b16e434b85ac800717ac2f885950b3a16a4319800299b716f404640038006016a318c6870c61336603882450b5e335e34c85fe99ab01ac1d680aa8b87170c34385bc8c071674301400380060cca669c6970bd5172e34c85ca8c5f1a5c31746418d3216ea2e7c5cf0cee1902661c08d1986176a668c2d5045e0bd2667c6ab0d05070e03481c2999b16742f84ccb8d5a332634f866e81fb09fc07e4cc78be202342ce85be838708d40f141bb8376004c0e14cc58316071a2fec245011a17f4661c6970b71330604a82d48cff014c11c819103a116862d0867e997f10b422d4cbd8a72161c63bcc770aa932ee02a8301067531e600a802503711a6e2c385a78d52169c30ac69b0af10b3e29c8c78859b0b3c05282cc8c13029c16845a58b4a18520cec6090c2d066e0cd819d0a5d32e6213817b088d32de29c8588996b1a2c303c69f0c0d32ce11f82da996305cc65382d0995f153c2c6829d0ae132b60ca80268c47169c3114cab8a8a1622654c18305b9183e355860e994f02a421b46138d5218263558604832f09a42bc81970c11171e07c82768b47168c2e3459f8b3e184c13b46498d561922652c68f0c11328e277831b0721328620b858b0ad919562c285130d521aac33c43df888a1a34347865487ab0f5404b83de993f036c0774c9d81ae03ba2bac58b0ae9326e0778021037d326615a8580992f0d1c51d4c9580aa0ce2258c4a7096214ba649c09d0146009a648c5790cbe065e34786a0832b06540cb852e991f01541da8338991b0efc0554c8b8a9a15ca644c3b107b9321e2288580990b0ebc19c4c8385721602640c2b70b0131fe298855708ee31f6345865d8d3e197263dc4f30b0131e62ab858718ef1a2463ac6ab0d511566298853f0ab131ce27382410a3131c612f82bf05590dde272842506ed22d663888a5081e22d2638c4050812229a2aac5310aa931be1e483cd124d) (ReplayFast.packedGroup 6 0x28c048805507ba3162732c3dd15fd398e303826c9cc3387c72e4b43968604345cb4e5f969204345cf4e5d984e307e1a28c1e8293052403f4e5b891238821fdc5250a420fea72cc10d1755395e24285809cab01540288b1902122b52729c5390b09394620784030e7d393e279807d07310236046835c996f0b0465b4e4d8142027c17082d285470adc1514e4b8d1638fe303826686670ccc4ab813513510cce09b813112a900267248a1280030024000833295e701444d2497d80aa25f41a4834f15e525f602a897f068225f2718c0511c612d9e71f8b6681e703d407986409c930d241a78c1c9c7f38fc3754df98a9e0a746fc4e47820e274a722c05500a20d24721cb5d1c8304345db4e3f879a1b8269cc2591a7138f602a8053068e0d4c4f54e3b9bca099a71bcb2b13c204345bf472980a601444f78b33021a2e12392c7290e6e10443924729880e102c3944b679c6e2d9a5b8cd4b18252d9e5b886e916ce316a71ccd4b181d316e02a80511492268c1f98a3896cf014402a80a301220f746328b6718b60d2c1f987249c6f028c04f84369c6b285c087899496e3028c04f843716e138c67178e3112f20144719c107132938c602889c51c5f38bc0868113154d38be5678109162530d64cf810713052dc661a856b16e2387c5224b7196e204345e34ad98212043456c4da580a2268c6d289d096e301445b84da5820e261a328cda50ca1130628584c09c5b13f42c24e2b85b638a631486b49b4f0ae46d34e27821a044c5564e25814202441294e2388d212fa710c00d003206fa61acc351c3f028c04883dc8c7f086c340400380060722316c16901fd0c4e1cd836906ba0c4c316863e9c3b08cc0fb824e998b025c6624e1b819a04d40914e198336074270bc04b02ca16fa70ac0db002603ba709c091011e0c0c02180269c2308840e64e0f828a365a706c64d0cd61342705c64f0c093826345865d08e938162748e049933163c64c4e0788c611d2702c31108e919be33784d086f71934321837a9c0715ec1cc845307c9363627184fb08c63634268464589f636ec231865b0c9e13421bbc4250c8a0dda700c4f908ce13426ffc03f010d37f632c867c9bf715346fcc58d0add37de071826a9beb105c2b84df38792144a210c42d00d6019c2104df1856e053a6f7cc750b0d295e5678abd0266295a6f6c2691bd7183434a85549bd313c42c04de788ee3796330860a9bc7096407482689bc309641344ddf813a02640358067086e10826eec68b0c0e33b26edc53f19f314c467c4dd9856e35ca6ebc46308ed171e2a585c69bab01ac03384229ae70194033814e894b12942974b758c9a2b462d08512957f19ac30e4a738422026c0478252803f003c00f81be94db35cc26945178c9a168428b4a5994b229b213bc53f04ed296652c8ad1026a29ca2cfc59f0d5d29b65368b748b4b183455f427784ee15542d286949ba70f741ca4dd184b6065a6e7c09b011e093a6e6c5311ad12afe34a855694db2afc09b8a6c94b304c40998a589b9700fc0414dc989c2076c30a8ce10559067e0cf81a10a5d371e6c382b90101371621b809307b5164e02681870b25110e05880bb12ad10fe21f84431489370e0b5812c9b8315042c34dbf98420d3c619433181a2057c0258d0919b603ec2cb85c3066207326cfc4e31b3d1aa635486889b7b31f42ab4dbb88c611ea6dcc5151b6f16843484db586a60d3c5aa4db38cae1a726d8c46f1b5f154429745f3843209142f981dc9b5b05a406e8104867f0ed419f4dab82d608d41654da9840a09560608082849b095404a824c8c4f32943134da780fa054a6d0cda105e9369663a85849b470af41774da18c5e11726cfc46108ed3676323865a9b37195c3594d998b1a16026cbc0d90259365627d85869b2719ac26a4d91882e0f9a6c7c3bf0a190cfe183833e9b1b11d46c5c6590ce136261be83d49b0f030c0414d858d1633c26b6c4dd1ad9135626d84d485630b041584d8389ca166a6c0c31b07d535fe21685849afb186c65286229af710b420f44d589f613522ebc5d70d3935e623680269aef03b41f54d7588da11ac013413f884e04fa0f9c24103e535ce335864c9ae3185412d8ce1056535be12d82b286f3018c02e83789adb018c0308d669ad71a343384d6999ee15521bcc3cb06f104fe02f805d02fe04fa6b3c46309ad33ae11a8cea9acb00440dc4d63807e02022d4c041037d0cce19985a900b530261a2834b181114261d985089ac305a406e812c9abf13cc1cb4d5d812e02542854d5b845e093a6acc24f1aaf02a41ec4d5582de03fa6a9c3b1086d3546101858086130c242974d4f875e0cfa6a6c5c3038d352e06282529a9319b46a3c02101dd351617385809a8703141ec462f845e05cc3174c8d82e63232147c28f051614ba646c23d191935061dd833c9a7f0c0469ec3bb192917de0f785f69a77096c1564d3984ce181c31282da9a6f122468fc56b0999336604a809305a1326e10482070b01325e1808c948d5709bc15046a7804a0c8a352c5db03091a8e00c81b8841f024c16a420b841e15fc10546a189c618ea34fc23d05a11a660b781028bef00cc0c480710bee077a182c3050a5d183e30786048d2f1a74347c65708891a1e10d8685816200cc0f886828c8b191434e429981ae03fa148c2910a560a62341c05d19b1)) (q (ReplayFast.packedGroup 6 0x1542288e42930f2eec0868b60839b028c04881cc88a30fd41a8805508a2259e4b38baa930b0b9c63d824e92cf0154028810d16a1035601480d488a3024405183d908f2001c06983f508920e242c084510dfe259c15c86cf0dbb090436e4967800e1af600b800d01dd11462c08017001a394402a80511c4a044459d4449814201542c784490d7a259c2288e3892cf01547128c0b06a6303235ec58f01420d241a586bd08a2389460846bd96e23192224c0a30122014c0288047003202dc2248349068a0d2c35e896718aa31945b58c6b1cd20f645ef8bc106ce0e2c0168159065a2a724b3c05108a224fe7368bbc8d7b2fbc2288bec8893112435cc05502223902224c05500a22d745af835308a22d6a1fac0d308f2001c02a80510032112435e8a3707ea28d44cd8a3b069a289c73489df030e11742c7858b1c4a272c50280bd127e0f1435c493f80aa3894502893f0de6144416746bd8032259c5218a4b06820e745168e6913c21af422e40f781ee1bf235ec05313de061c02889a10142027c023858f0b1638944e78a0902b202f410d86b914460b4c13781c70b86336c35e851119791ae610d8159008e09cc16c81c70d72331a4b3c051068e267c08789cc92c31aa4678473380aa284c50b834714291c3e08789c48893028c048844907b117fe2f285fe8e0b27fc0f686fc8893034c22483e4865b086c0c381f106590526048800d02910cb62dd8075065a16c42e181c88dff005c0068e5089330b9c6a54449800e11e4069844906fa0e2424c45f1814200640f481e10be225640f5895a8933126464345f183da07c44eb449b8e3e090437e4499813e383c21144498146028404880550032292451c8c5b068e0d0c5228a4f145e39a422c857b0afa163c6a5871f07b2282c1c58241042a1bf20e6c38907b1034e23c80070936034c22684531432274452780a10ad607345058d4b1ce635120e6c051134605640518091002e003405d8d0107b20f8c5178e7d06ce014c4f8821b00aa28e40508047003224f4279838d148207844b383a313fa00d406ac1ed0b75034e24d800701a60354522834107c628ba06ac00708f2126c069844f01aa0d0422481cd07c62842224c05307c627a20e6c1cd08920f8c00b800d146216042b58e6a8893024400683e3146215ac26684ef09e2121c04189dd006625820e6c051039a0f8c51889991392056405e856b073a011c22489f900c208842dc85ad099a028c048801b001a13bc278848701060d944ee8961145207bc1b680748893028400c81e109e213320e6c4490b0215ac0e680a1002e003400c80ef07c60ae40f089f888930f8c51841cd873a12640e6836f089202cc05e8d5112ad12661ce80bf0893062c110806100a2005c00680ef07c616044cc8145054626cc137833086df0284048824e839b0f8c50140d588f2113c003849b002e003450a8a470ad639ec24d8a15148e15ac24f849b000e285452383e3145615ac00b800d01de03540e6841b028628f41b78964839b028c00d836508450356399870519e21a2c30386230e1d034e24d8055146a126c02a8a13147615ac51c89cb017a01444cd815900a627ac49f8047130a112439f853919e21a2c3448c750b1216141138273074203ec66d800501a603542e185f109320732224c49b00aa284c51d856b0de6126c02a84011426272c51d856b0a7a155434586890c0e31d432483fb00aa014c4f58a130892089c10d8a1f1a2e2812224c589000e112402a8a39130a02f42c283a10dfd261602a806300be28cc20d89b48dff0154028899b02b2011c2dc85db00aa01444cd8159002e0034077812f030a0b0413486fe893711e402a805109360d3c1a2898516b604345da498580aa01442268b5f021a2ee249ec0a301220dfc1ec449b800e126c23c47459bd6188a2dfc3d9093f13bc266449b87c60154028849b069239645a8449b89362d4c0868bac893711345ab810d176111e622486ea87f31a2c3038de087eb01540298beb1c7a2fa217fcc5d06a6317a003c00704eb01544bf80511556043456a400788921bac003834900a209d417e8e2715ad0bf622683e684eb014456c8ab0831f028c04883d8831b12244b84007930e001c5b3872508322612003c05312e601444b58979008e25bc0ac810f130a11344c1897d13120e741a080bd0ad6001c19783f507f2063413a818f00c6017c4c0841b12d909d6029897301420244113821b12f6342c4bb418f82b216fc6668274831b26144bc856b00a625cc49e8187031e06344b8865b0d12122423c85550e8909d607c81cc831b063c0c68526800f014c4b9805112d624f402386bb0e7e09c413a822704e6336c07d8631000e034c06a8335093e126c7414275927a0b3a138c49d0452336c3188335000e0bfc17e80fb04ea09c4741c5550a4e1a22740c985068e260a73fc3dd1305112621c84489cfb1604728c2b701dd11265b38e51089139ee735858088932d9c1e68449014602441ee8419148539e623184dd08ed39de234848e8c7318e43494e75899a132c23484929ce7028404884cd09e2093a737c21b008e16fc66680f3038d39ae0778e67856e0aa2224c44916ce1062224c3cd1cce0d2c735855b0d26195c73784489ce3118423a4e6f8146024402883dd1cdb04345b24e6b96ce1bca734c4890b51399e5b38e51079a) (q (ReplayFast.packedGroup 6 0x24402a8051008e006472e8b45127a05941ec8c2517320d9c279838d074a02d40f08a8b17ea08842dd81ed049e2ff221ec1c500aa01444c380d5000e15ac21e843f814602442df443d8af610b422d841886af07c403a427588d21232121c005038a01544b341c5800a01441a28b4306920d14003800500a207142288b52838b0d140028051038a2aa40868ad2838b03541218453038a015c1a28005000e005c006827507ee04341ab8581031e03bc1b786fd056e2e34120871e86af03541a28005021a2ecc2b5849f038909d61b383a700a22d6458b856b093e01440298b2f008e005c0068581031e03bc0a4836f028a299459c8b0700ba086c2ce424386920d1400280d500a2090c13a810d05e62d6213ace1f1759090e02a8e60838b00141a283490146024402881c507b22d4a0e2c451000d001606a805107c600140e28357156507161f18988800b0354121856b000a0f8c0038275074e1004051809100a6014402381c506920f645568ae3129205941fb872b0d761cfc2ad805909ca1a441388ad0838b035400283e304ea001c028896b07ee1cac051809107b20f244c1400581aa0f8c00241bd80a205740b2898c800b001c13a824301aa10f40e281bd000a26241abc10d15b50016003827501aa090c21e81c5037a0fdc18684010ad600141ab86370d22156c39f400581aa090c2b5800704ea10f40e281bd07ee05941d380530d9e10fc224838b070a2b8c5738afb00c60bec0024449821a295221fc367037a15ac36780ad005205940298047099a122421f810d15960cb4564443f821a2b320dec367074e02840288aad039a0e2c2298a53153e16040ae81bd09322a920dec05112d602b40148ab300a62a8c023800d0032086c19685bb037a2a820e2c43d04ea001c02881c507ee387c55641c5887a001c13a83a7048603540298051087e112470f8aad15c6059423c8a5b070a0e3c57d82fb0d722b9c0318005843602dc0238cdb00ae18c47378335000a071407d44799c3e15ac1b3847915ce1b3e73986b99c4a18e61748d4488f302b4014805315c6011c006801904360cb42dd8add037b07a424481bc8893028c0488e64887f028c0488e7e887b0c6c13a83490486262468f80d487eb13f4250427581aa0f8c13a43558c720d52169c60d04d9090e06a83e3159e0144553810d12f10356003842d00a6014400c80d5048611243678479087a0e9c1fa86b91412290c4d089ef017e086c1a083f7145a1aec7348e1713c233340c381c704de09cc511843f05a6115235cc43d07ea10b41f786b90e4910f602a842d00a228d451b899b147610f41f887370d7311542b384150e7d11e602a805108f21ae41a9873316b51ae602a80511c8511e6029805100320e9c069834506960d246288bed16ca3044734816507ee02dc5ee86bb00ae061c31f83291cdd090e06a80070146024402880470032090c23c8e1f0d720d141a586ff0e1e2abc59e8b5516da02dc7348b2b07b22c740168367071605741968a668e1f001c22886b88dff10b4051809100a601445728b3317ce2fc437f83f70e1d1ae6121805500a21ae45ae811716311c3e38783d88d731ae412147298aae32d413442d38142027c2c782d288f3090c02a800700a211e46148451169111e602a800700a20d2c3998b448487014423c8e1f01aa001c216805500a21bfc3948a09146e26841d3816507ee24fc121857b08b1090e35d894100a627bc02889a100aa28dc02385810dba159c38f89cf0e7e090c16c8271197924fe5258729800e0154028872913361cce1f886e88e530fbc374470f878200640e68e690716085437e85810ace163c39f871f18e636dc67846ff8afa116236ec58f08b11b3e02a86cf0dba2bdc1a98af48dbb0d2c1a48afc8d9f0154740897e88a30fdc37440d580a203542288479932a1c3c50b445180aa01442288c2902222d12228c0510696397a224c0550e6611241a58349186511266148353184d0fd60698a4b068e291a06ac00701aa0ba471240d5885a116406a40d38696034a06ace1f01aa0fd4392843f80a2273c52189a108820fdc39b43f580a20d241a5893e81ab387c02a80d50e4a391462c40d5885a015402889cb146e10fc4cd83f10e6d034e1a48c66800f001c23c80d307ea112422880d508ba0d141a584490142024400b800d0d9e07342c0818f1ca20942367c0a3014202446108d4b130a0f6206ac3f5000e11e4069844908ba034c1fa845106960d1402880d5175e04345aa40d581a60fd4228834b00a203545e180f7821a2db206ac00708f2034c1fa845106960354028801901ee2cf47348b2b031e052453381f10d9d063e00b800d057203ba07bc0d307ea11441a580f7021a2e4207bc0d307ea11441a5872907ea11440698007031e1b741c581e901ed1b7600386cf0dfe1b7207bc34b06ce03dc0868a7881ef086c05b834b008e006401480750b62170c0868e6916fe061c19680f5038d035622480f706960d1405180a10122014c0288047003216040e68b5517ce302449e80b704362ebc1ec8c4f02b20d9c279838d0746078454a80d517ed03de1a583450692014c02880470036003400c8c6717da31445b28c110b0239a405b848517ba0c8c016836709e60e3c54d81f101ee0cb2228c00708f2034c1fa844908a211720fec1fd0cd911461fa80d300a2) (ReplayFast.packedGroup 6 0x179c0d940cf803603ec0288af3000e03d40678e5b131d033e028801b01f6267c0e2800715e615ac00286cf132602fc1ce8053132210040238037030e1bcc35b86e904360cbc193853d0c7e07242aa85ed0d121a4c2cb86490b46033c08d815d07f903ee003801b00a2001407183491c4e2c6a07ac05103020d141a48b528037006c00280cb81c60faa00dc005020e042c0e28271000a001c00d80cb01c6028c0488053008e04244e089cd039a063c0e38957138600c422180fb07ae0d9c18d80f481f7014c4e0821b00ba02842268da502ca0e9c1fb80fb04de09cc72689c684e30014138810913a509c6083800484a3138c28941fd98ee161200dc005020e006a059c1870c7d006e00383490216071400d82f313a5006e05980070216071400d800481031214266401b873a0d240488053003600344e089d312ae15ac36789c3017e086c0fe8323010602042398485091207a415c89bf0b0200dc0c3844f036627442f483f70d76385a0fec34912ae0e144e9856b07820942059c0070216001406581c5006202cc0fe4251994613320fec349003600344e9856b03fa0c8c242825083fb0f0465181fc8167042c00381c5069202cc18d89d30ad607f61a484cd13a502ce05981fc84a311cc02e834900a627044e9848904e226fc4e18187043607c40d985e319a6164c19481c88167001c1a489d30216001400381c5082e006c0368349001a0a8c1918485091226fc059857d0b1e113c367825113a102ce003834900a627040c380b3000a00c4036805d073a0f040e280e308b609c4216841b13860ccc0a589a904361b34343833105862582151c34900a6270420b80b30062011c1b38383063609c44e180f59c4203d44df42718c720aa207ac18704360d5c19685b101ea3532128c21513860fdc24d424f9b66112a0fec3c9079a1cb2050c4530b01006602f805d00c2028404f8017003207f44aa895b03c20ae409641fd80be018c048800d00aa371c1c089b6838f02842b58d4b1ce618e2085c005021200140858005020e273a0e2c00501c638c20c7c0a3012234ca0b0c37d07b105260c3821b0d0a051c16b85b10b861aac0e3414783e201c2079c24105bd0356626834f18b9001e002800701aa038c72a40d5800a044c0034055813e005c0a3812c806b0034351402f826e02bc0394007800a0154028899b020e272a002c0a30122001c1ee802f000a015401a8a1314220d0450a4035800a00bc01a8055147628c41a08a46806b03541798007805e001406a800700aa071401a81611396272421689d30ad603cc4e18e25087e18e2079c051031e26341fb896f13a615ac22983a7043607f42c08449029217c422180f283fb10b421f418f868227320b0c035005e271201ac1c5005e001406a800700aa05740b08979142628441d3834105ee28540c7803512be052412740358b6e028c0488047002e017405780350b82089c1ec8a0f06ce01cc09781331b8626ba0c7c055142601444ca83f7074e028c0508635066a125c24e850d143905860e2802f000a035400380a100aa011c00c8161144e25fc51d856b04a2258c01a81fd031e1af41b7812f054628140f0826f0b6a27ea0fec055144e09444b18035015e0574216827108a607f42c0427180aa258c513845b146a15ec2c7837308920e64712871d042a281412086fa84a315ac2168149049e116c2bd84491ce9093e22982710b0105260c7814883fb028c050809100aa011c00c83d906ce13cc1bf81e1146627ec1d282210b7607b41278a0482c303540178005000e0584216857b08b609c40fe815d00a209444d28969015e10f2138c0a301220e341ec425181aa105c003842d087e058600380d5000a00bc0fe858108a606041fb8160830301444cc8341133d0586002802f01aa001c0e281fd0b02114c0c0858f0ad20e9c0ae84010e7e1c7c29c85550d2216842288161073106064be898282c314c438f86bb08020284048804702f2060436482711c9e050c65e8251093605844d644518a621aec00383a702ba035420080470e560f242728513030209c221fc57b087e116a21ec05d01aa0014017800707ee105c1d381c50802011c4a18a310682291c229858109b21cfc13882438ab636dc289420780a226641a0899f134a114c2b5824283fb01440fe896b134a1af42b58e6683fb0fdc0508019087a081c228898912d207f40c78a0d03c21c12228c57f001a00642b581b919320aa2103c00d0032081c0dc443d87ee15fc228857f1312278c24a818f0dfa1c1c0d6873881e7027c023801705ee1bf415c86bd025a25c44a8896d030e00e402e80f306610716017800501aa001c02a805300a227ac4f3899112e627a41fb834113da27cc229856b048615fc0c7844902920dbc37e85f113c900be02a805300a207140178b31021a2e0a121c43f0b0100be121802f038a035421e84790932114c24f859d00a201540868b448b3b114c02a8017001a167457c858101de105c733459d88a60154028859d021a2aaa2cec56b002e003473d449f814201540238017001a006456a8b99177615ac2c0818f01de05241b7812f054629d45c781e104de16d45c444999c3e11e621e8243069e071400280d500aa309c57a8c5d089211462b58e74889315ac00c82a90cda326420c443d887a090c017834f038a001400380a30142)))) (q (q (ReplayFast.packedGroup 6 0x7f629881fc80a311bc0284a39861a0f92519c31507d50cb6196895e88f713ac23d43858a720e1232cc21d017e17f223dc533035a166c32c8ca504cf09b413380e30a4611ec1f5462d89f618b2517c39b0c8128a605f85f28c5b13ac299863b0c2a18b433d864f0a2a07ac4fd44bb864a12ea505cdef0cf1194608f814c849f0f2c12742df84820b7a079c63b0c4a03ca23dc30d08f5111e2a184fb0ca2111a4fec4fb0a862772309c6130c890cd619a89fb88c6134a4fcc4fb09a51e9e26d87a693e306b431fce3b1bad189e31382688b8b181c2e246378c6e18fa1ebc0a707ad27be27d895093db0d6418683908a2f090428b49eb885e10f24ccc999084527a612085148c8f191c33c49e58f5e09043fc49df89f615142c249dd8c76348a2fac3b706c907760c485990bea07724e8c46909210b7e0c182de939311a46d749b789f606024d9c06500d6023c04e8dd2935b0f2c1e688769353119c27c84d293330edc21b49958826103444349918a62081a4c3c41907c9243620684151219261604b8dca832f14d40cb497d81860f724b9c22b03c125be1e584250d2d25a618d896786060d9234ec42f0a8613ec2c2468f8d3a10bc201868e92bf13ec729486789b6219a2b9c4c50ae5215e26d885692af139c422452589fa195224fc525093d2556715858692a336e4678494989fa144a25fc4bf097a250e1de8c94928310bc2028046893f127c1f5493f832a06e249ec4fb09a2147c2c3491b881e081a1dac53f0769219e2738866912303a4136488f885e32e2446c32f038d21960d6873f8a721cfa42dc427084a1e3a42bc4e509ce216a3d3c4e709c621923b7c21f0bf91cfe6788c7f0d16148c71f473981c610041fc855a8baf14d42eb4737835a1eba399c55108e214ba396c1ad0f6d0ca629883288e570f1c222472598fa155238fc3110d911c76181870f80860c8a383c0e31bc10ca61da859b0a420ca2382c4670d05059633981648dff379c13646fd911a109c3b846fb8df61e44212879a8df710a42138926816702ec05946f388521d62375c6eb10fe10a43b646eb884a109c3b546e9910210a43b746cf808a01041f546cd8a0638046658dc087bf0f7c2ad46c989ba36f470346bd89d618ea35dc1ad0f4d1ae66488e068d57183435546b78a0615042c246ab8a42099a354c2590056099a351c42f0b091a0e19784090aaa1a4433284a08703119c2818380863f1254247831f1af119ce6f2826c8be3154414b45598be21562334c53b0aad191612c826685a70b4c2bc463789ba18da125c0c5049518fe31f84eb09d2216a31fc86509da24a231bc4e109be215a31ac3ad08a918c61d68364876b14d46b44307860e0ed41b2462d88c6137464884768be3096472545e988c6137470645e78a9a130a2f2c62304d2096444c45e3996a156a2e7cd9b0889170e0bd87808b83104c20a89128b7f01ac1f283e7060634a22dac31d1aed167615a8d988b2f036407745938a6214cc44845079cea12520fec53d03f9141608f8d6e893f038c134426b84b209aa24dc58b0b01126626e8d6688f31514161858688a714d46e841a18c4632d467841938342064c247432d865a1aba1fec4c508d20ff213ac4c504e9114666484498cf6144a221c56b138910fe1e68512887b150471643fd8a9a12ea1fcce630d150fd66df8a16874b00540df419d9ade067467643858d5215521c0c32f09410de627d804686e73254261436f89f632f21abc3f90ab10cd633586b10b0d0cce18f8331836e124a196c68d19e10ca66528268862713f46e042ff8c76361217bc4e30af10bce29c8cf8859f35ac26a42a3858a33a4682858684e3138c49c420799ee156a0fec4051ad1073627184db111d07260588682838f15041fa41c589ba19120dec2f9062506ce1d88dc481470f04051419180660d5a0c7c4e506f1060629882ce805f00c4017416589ba36ea06ec0dd0c59058e26d8e00829302b4339414786ca0c0c1f54001893a000208ac05f00c235ba085c19103a103f627d851281f7138c23a40d58a5a12fa001c5191b6e156a000c0010005034e0c58e10819f136c27284e31251028e1a480d4813f13f427d891a8123154423484ba8113022452386691495022606982fe80ab05b46cb40538a5e0c14028c471004d011e29c81fc806b037407e402b8e921d6c0d6874a803714140548506802f00fc03f400d89d211d2003c53b08c238242ab400580a2003400d8007000a005c1a5801982262c7200bc051134204544c6400d80a2006c003800d002e2634051809107ba0d240288b1a802f0014089801b00a2003470f899f079a1baa006c01b038a001c00280cf001a0d14015844d0032044c0448051013e014c00b8b17161e2c8458f818f0ad6071c72d816314ba2c445868b05025a04bc0a44019868a00ac226805100a6011c0898b17161e2c8458f818f038e0e9c52e8b1100ba02b410d8d090b5e179472d8b0d030e07c40a380e903610036067844d00a2006c0e28007000a26344d181bd01f602840068019006a254a006c3a700a20244006818f1b8e01544cc83670702262c17b899d019a04c41ae85cf024500d6028801b019e001c0e2844d134606f41d3898d000a00c40578137134a01440298991008e071c4c9821b1a1216bc0a38071131e07a401a40fb8afe073410340f58b62) (q (ReplayFast.packedGroup 6 0x63419141d9842e07a40ec8974864b011c099858f08ba10e416b80af02b206142ee85af01e226244bc8d1f090a122431c89711a5a25da17dc06d162e1d4a171c0dd083d04ce17183e6808f04cc1f3804705c71134170c41d06fa0bea103c1ed0432091209cc043064613d401285a9041504ce2c78139025e04cc10383e308b2015417182e11a7e0c944d741c189120702192c133109e0d2c5bb42e38b1e0f8c22c812f00aa011c09982070762087417a8d0d065108761718878840f04e4023858f043a081c1f18459025e0f8c021833901de04bc02a813300da035c462812f021e2de2103c21d026e04cc103421d8b1e0c9422c8047082e0f8c19c821d01ba04dc1d3898910a3043455943a7874e347a142c27d050a18f6254852e874f0c6c4c0421d826604dc03682d7158a25b452c8ac102ba0e9c0248ac7043a214455d863d1a6e2ad2428c0810c71087610e822704462aec55b8ab9018a387431c4325808e11341f3812f00aa04bc0998139008e11341928043119a043c08b8850919b34fc5bd432580860c9407780d7118a043408789ba918b262c585834b161121ee17388798b020e246a1487788b2214e1d88d4290a332744c54847844e16e209cc58f02720f8c22c8043025e0154099812f01de035c194c8470651213e0978aec908f045c087898a865326ec0868b0a827304dc09c83e70802105c4fe8c99108e0c6c194885310f611ec48c4329909e0ca46e6853d10f1213e27384e310a1211e09b884f119a211c4628bc110ed211e0378847178220ea4fec04707ce11341c4898185f61072427c90700de213a4bdc093014e0f6217dc3ad12cd02361ac841c808f04e42c7845b08ba10b420b83e3008e023426c82fb12222604429806f12160c6c4bd498189b213c44bdc919123a14cc4fe48cd90a601bc48542fb8b1e117422d8d3f07c6105c023808d026604dc27f80dd154a02044c4408d826e163c22d8d3f026602bc02e85811932233427f80dd083605d41038aa505ce0b844bf8983130225dc4bd804f073a0bec1b6821d01192a960868e2715430d2455548cd826e04cc43d88cd10a6081c31182e70c0a33846b781ed15491656096850180222a8227fcac115860d244b642af84be0aba103c97901ba2af2023c58f08ba0f8c200845b085a14c409b8139015e01741c28047040e056c28084ff0a1e139c2728983029201242ca497583c225d25f5c16d02592a9655d80dd15492fa60b88102954b2a9458f897697cf205403787b294d3018402f8a688be706240f585f29543008c1914797804a008c55047838f2e060c3c142338b1611720ccc19904660742185c30b0846107c24885f5860617d21d0c3ab0742111231ac4330c6a10725bcca8f173e2bb609b813315da01545bc41c1808a0702185c41f08460c2c2fa486589ce2192006c3c90622144c6fe800c8cb30e7c0b3865897c719943584949879225221aac3550aa927ee27184fb08ed0bfe298842905fd254605f839f0bf911de23186610cd627ec23b418189f60604178823f12a12f7e2988429040d114622884d0893b12746164bdd89b6139440b45bd809216f2066c0cd02ae048a552c113021a2a925c7cb8f0c492f3e0868b2a84e72f8c1398c18978314f43a24bb98aa60a922cfc5430b3e33ba1bbc4e506ed2ec67148ad0975f109431d4bad9836127460b4bab88320f9a5c7c619171b096c1574b898212391a5c1c52d0a520a5a293c60704b6127c29349fb93f606940eb820c96e301f46af4a4589ba29124fdc4dd13f52dae2c7845a866713cc1994b6789ba381a0c8c4ef19e902c60588190831f10940c74b0589e22c122c9c5350b251af629986bc96bf11146cd858896b7092412380aa96af04345ae4b5381d237b2313c62715a12d4626d84e512612d1610a8213048e079a59cc2c112a92cc6032806b072d2cbe235831909192c7e089810713251c9e20684150e4d2c5e15b8152960f10940fe4b0588da06d424741938326079a57dc42f0d2d2bd621287c092f338bc4e28e3312f12bce70584d295c7096c5714ae786360e6216dc1eb05b52b9618c83ea95b307ac69d4a898afa054a540c06b15b129ee53d8bf3151207bc5e74a7b94f607ac0f88a8094f729ec0f68bca95c70b0415741e38456078a1ebc09307ad060615e818095bb00846b24ad98606009a00ccad90032268256cc1070212273a56ac23503cd2b4e14b8d550525049e093814c95a30b0416e4a07940e301c1a28c0a959b04ac5648acb8bea108a564c41d083e0d940958c92953f04a420f4a9d8aa2098c297490d953e2b223f1ca9d0f791f463f18d190fa1104e209890c84c7098413180268fc70b0c16287e28dc30014370444b884a112a564c8c3058a2282225c3c70895227e216841c913b227c281889c95632e8c50d810d16952aa601380eb07cd2a9e29a8d709547306460082d9173d2a861328304953f0b0c160889a953b33b43f14a9b81b614ba1e9c53907a52a5613182928c27377467844798c2611e2189c2c106252a2e15f8d3894eb13ec32a46ff835a1bfa4dbc2c3136d29962068415109d29761bf858094b710b44b04a55899a30ea26bc1d709ad294e6008c330a2230f2527c31507c9135e1ac84d6948b118c2684a4189f636e42ad44498cba112251ec24112a90f4e2a18545116d0f461e983d10155) (ReplayFast.packedGroup 6 0x1094395496d80da07b459281f1166925ae1848c9492bb333c5b3495b829e00ec0a6495989a62afc15645c581d204642e28de0927b0c2419d4919886a2a7a470cd750921237e1e5851291b30c741f548cd8852360a463c023002a03ba176c57b0afe0bb2462cb4715d6042450a48b98b1e0adc1774583949229342c18a228e4b1a141a78a368cef0eec3924133826619da443c53907ce0fac200830d0a3921ee12c8b52909f136c4d4476389f2144a38fc4f1092514de18c898684ef153429b827711b2221c20c83e70826038c3a242778a9a09dc4c388e104ee103438f853701f215442a6830d0ec61b2446f47638636233c20c88c707ce0f5467983c916c909de13b871e8ea30c341ac8b7084ef0b1412f80f9081a09da056c1db01590e166bd83848e3f15443a888b90e3e210c432886c8e3f14dc2a887511172229c3b184f311761c7c45647638aa222d415c8751117233c434888bb09c6290411f89fa8ea333c434885a10aa215344538737115a13941e4851309f622ea39bc41903c11c960b984368c7b14b42948292875b0adc1784161875a05820cdc19b03a512ce259863c897312dc25c852e8d83067c0f343d786fa0f5a35fcc9707d516f605c85bc8d7705cc16a422982de041205fc0df0a5d000605f822906920002255cd7d1719055666b82d902b60552252c4ab09491ae62788e748d4f0ae403c81528d0b1a14516834918a11a161a08345148501de03b8a568cef2e7c4e28111162507b60f681ef03d6298a0f6ca5f03da2c9a326cb43142118e631c818302f61d4231cc7f902f21d62070c0e1025918ce3de86bb0ff518be1a483411461093e212824e8c4f13bc18d8b308c430194034857b0afa084a2f4c5330bd1180e2798c828c032e540868b40839300a40e445ff84b6189a2f1c4f11931178615c8d728bb7176c2f0895903d625722f0c1ed03de276206ac52b01a917761628cdc8133027404c84368bb7256c4eb81f113e9172e129820a8a17027404d850a863f13bc18f43f987f233c2132c025004609922dbc4ef091916a626f84290c75169e01185a588462fac20e451d8e4a2d9a1ccc399072a0c341ac8d8c86bf0d7c219841c866313c4190833081cf0974073826889ff2e3c568447789d21cfa0e5c18703950f3e29f85a50c890ea639b8824874f138c39f436d8c6611d2194c38b1ac50c9626e86b88567096c0ed82b285fb08fc23b42fb84723862155c0e30c4610042f142898846015420e4237833608da122c0130d4d08de11c828903a1087601d802701d6021a10bc469040f13bc18d848c83cb13c424741e186360f920d8c0b70432062401681eb048a17fc0d841d98afe053a0c6c04307c902b6162825f0559022e1df8ce280ef02b403b808a82b313bc24a413581b2107a056c137011500061d4800080b702b402d4123846e079a064c4db019219ac268893d0a3a169a064c6b10c9a146c2c340b1875e0cf2045ca71026229aa03bc13516e5011e418872d0f9900ce01981f101ea02c2002c58f05ae10e4023800507c601dc09980c9056e160409181c102b20b94045812082b300141f180770192163c15b845908ba04cc1d8887b05e1048e2c782b70916048c17882010375048e24581330b1e11741728123091604e61c484f482470e2403681f90271032600283e300ee011c16b8439019207a464c84f1024619dc0e04155830a177c3004123815e00cc03885b30bbe06140aa81571b2e0ca2064c00507c601dc0648123038104ce0998e348193032403b858f000a0f8c22c845d008e10e416b803302b207bc1d8804310f603bc0108973026627da0acc0af0d7e1b04038862f0b66177c0c2815b02b2265c08b8b4e8193032403b800507c6011c0908123038207c43b14123800a010c6a440c9800a0f8c03b858f08ba1164023843901920ce409141218242045c0868b3c824307644c940c98762010c05782d710f608740778055004203241948157030a17742e58121026625cc4fb82ab141d048e091858f08b210e40c641c18382045c5e7408b815e34b434285b30116177c0c2418d808602bc16b805501de0ca40108157030a17742f085af0c0634b40f282070319048e091810d03b3043c504418d831a045c0868b3683832784087898e831b275c0e089fe8267045c0868b4882472cf44c9834b1675033654d80ee818f06542d44077800a163c1f180739a2a1162018c19f03c100162c78005005f117417e8458800b01dc057804708720b5c083812300ba04cc2268d3f000a03745f480cd136a26bc4dc804f073a09fc14189b11356056c1138cc2800b02bc03682d70872267c4cd8979073a00c40ad8157132e262c1728067018e2c7c20d899d06da00bc2db8621079e00142888c8d134d00c601880af030a17742e585af00e60db44ce841b1c36262a099c077015e011c018843905ae041c091858f08b60b8c4d1815d030a17742d7807306ce2602066c157030a17742e580cc8247044c03bc04702660bec03b858f08b634fc091815702b213fc06e8aa11559048e2c7845b1a7e02bc16b8439030a17742e58aa501ba344427f80c9024501de02381330b1e0bec22d843900ee0c944b54077930634fc4bf8989073a013c057805d05ae037468884ff0042004401180c902ae06142ee85db0b9616bc2dc812103b201dc03883670066))) (q (ReplayFast.packedGroup 6 0x1964289436b879a18ba0b1c16306d618ba5adc34514351e062128dda8edb2c0452581131785052e0818dad19e6024c0a545c382f21db2093c101024e040a2dbc78102f2170c47d45a98a6a16a218fc5b7063d28b62c7845c9373138c738491b804626e22dbc46b0b6d0a2e02f8a2c84530a2c11445278a6a149a228c4db08a121ee298891a8a8f14fc43d415581760552006c4e900190876032821c8703151c1c044d794e2135c5b84465861e119423a4795829a36b44bc47818f02060c3ca476d83061db25a9c3c918e51dde07487769693323c1c84ac785120d940538d97158d2d1e1d983d88b2b029c2ca4b458482341a42dc2c106dd1e6642d87990852249216ac09501260b541d644f7962e03646f844bb89ee12ea5a1c2c51b292bd657a87c492b7024c4ad425583fe095259accf307cd2cc634c82ee8eeb1d6c21488128ee722bc21487768e4b036439247558ee6109c21488ac83bf077c40884270ea91dce3b984250ee91e6642d8798965b205c214875e902b1d742148814964f257c4cf84d4964b030416a8ab8963f0c6453f4483890614ba2dbc3170b6d2c4601e804102a52c262348e23060212fa470c0eb01da238211cc3191611074e2c78c8082df14a4296823901ae03fc052816f03a52c3604a8d62961311a41908a9c95db0c6c1ea4adb886a116a0e9c46d03a618f256cc1790f051a7e0b5869e959b0c8455049738ab61a54314868b0c320b044b98ad91a0d2b1e20f83b70511256e15b812912b6020c6f8459587d6165420f4471846a11c22dfc18d0b7d2b1621b816d084518c65a3810d142906360c683e682e705cc0554363886610741af8b6b06c618c2127c4e5049d0b2616480aa95870a9461d4ac189f6073a55fc2bd15712af603e814e855f0b1463a8ce1055e32aa2cfc0f90b3d0abe21682ae957703a40d04ab98b1e0eb255bc4e305e50bf627d82fc931737644c586dc956b2d3c511810d174d14ee3a987d30f7e0a5c402400788c214ec2988006852f05ec2038296937f02546ab41c1838226fc5bf8111161926fe0e089be9567356c1774aad84b626d250ec5111439241e2068906955710944014aa9847e297a538c2b914e126ae695820c92d703740a6426584ca25aa042c0c101091b8637089aa93531b844d4498b8dc2262a470c6e111c101463708050954b1b8466a4a9d8dc22a72550c6e11ae90876370821c953f1b845ad4a818dc22a0253fc6e115510f4637083d084c71b84131431f8dc20c7a2dfc6e10b7d014e370805281571b8405540278dc2009a53ec4ed160d06f60de851294f725ec22d459d89e61672538c4f300fa084a17ec5a109c60bf428a4a6f856a0bd2061c0c307b129ae0438dff14d300ec1f54a6388fe14ba4ffc2410f5124464ff8910938715546db860e817f02fc07f472984b2038c39445db8b1e0adc17a4441938a28642208a14824304844e18b1102222e420f6c5db14f604440f6414b8106052a16dc4f119050afe15f82db18e1297e15c807d09e6085252cc2b909e2126a52bc3f7167909ce1398b4894930afc300476388c20cbc07d8d9d038d18be26d87628147028c3178a3a86d30da4289460f89ca37ca13cc60f04f129066c58a44946b0ea43e24137952204dc5d14a2d80ba018c53740c989f603221f9c06100ba018c53f43f187e60fc46074a2b987a144460046f38f6e090440044d39a9602a450442218aae1a2c664898303d6134a0efc4250de5062e0c5822103bd237e04b88de941b28342888a46944f04445e24a0b82222e12268c16b01c10dc604980a707b90da61b8836909a11276620849d17c9282606283dc93ff104c203891693fb018402e8a7c9223104c48884111265015602a83e693f7032c31149f988c23812350c2b90ec117f629986a0864b14cc19243a1843e0e842fe42dd85820b7467f8cf093ef136c3e549f5803a03ba4f8c4fb09b62dd247fcadb17122c82066c2b9066203323c2c78511fe05e43cc49e982622b42114c0df0451278627389e88d47150c35145a786c2169a4ecc4db13f126e601089b880b700a402d49d780ba29a2194c0c3065126ee15a8b44866b137419a463f89ba18fa28bc4e70a2d1a0e29e86829373004456649b589c227c2399c2610e6526c618083ea935f323c19c8394935701046564725831a03ba342c7250d0a0d2c1a3834314551c9639289ab06a20d3451a49ab98920d4c51347258e4a312a004c009184d115620b858b08a924f6294852d127926a607680eb00a11e160bd81830f0925361ea894c934710bc5af499f86b2227a157c2af023e107a2eec42f0bb9267664483b111bf024c21b45c7977e15ac5ce41cf89ca237a0d1c1cf0345097e12f85c69327150c1608d071c5216224c7c41701fe035c1f3498b8b1e0adc6d088b8930736e42ab465181c619424c0c469032125fe20b845885c30b841f247258e4a31624bbc4c51bf119a626d8a40800f001c18686690d16149c344493b89f613f449d46018c02283a4b6c4ef06c20c5c1cb447188e2079a339c461087a2f8c0e3444989c613ec2248b668b8b282c28941ed92da07b4530430984ca0c2214bc0f90b890a563398d9e84730a5414b8239033525d65c08b2d021a279a2bac485099113ae20b857484cf13ac0d6865d0c0e099a08dc04b0092046a4b9cddd0ab525c61608cee8e57) (q (ReplayFast.packedGroup 6 0x35741b942618a8e154c2c782610aaa141c34cc57f05e918863b283ea8aab155422b42618b1e000c22b84690aa209842bf85a985e209ee13d852e8aab000c6ea823884c311a424983190642375454e41a384c2068a22bc30b0aa6000c21583d50996375422b84cb00360c6420c833b18da022404f442b856e163c2ed8dd9157209ec14084cb0b0210ac22bc8e107d510ae240852e844b13c415a822504190c2e2a984cb0eca0c2c6b088508567132c0f24277952a344414842258996141c5828b0c83bf1054206878a839f10544834163975e1f02001c1df02c60afc15b8177039e178c27882251bbe0eac215855519e2047c34586070c32188c6b780e303ae0f9c1068401047e000c22b88a2839f077c0e7827702ee154c45a89870ab62644215868b023e18641598895084a225a159c5a9084a22c415988408b5322ec1598842844b21a429c822510d9155644a88971126109443d43b5884a0bca13bc869106e21b453e886a83bf15540b1891b057e0ae46f48621076a01ec38f83310632009c0f2853f0aae1a2c27885530a62132c5ee863b03be100413b899483bf0ae40ef8425102e1e543f34555876a215c29f855719f21a2c303855507d6038c6f08af48aab14fc2ab86910b421a2c30c842b023e33a43f887e715821faa236c331163d0ed60b183b508020afc5dc898a88971ef43d08b450f750ed61da84f102c60ae444782be876b058c15f853f0aaa1a2c30383b502c60afc2c782b710ae0f1e0c087ca876b1c1c4ad83eb162e372c04a8b2487571c7c1d0cb7307d509de39483e683bf14fc13b819f041a08fc0ef88cf0f2a24920efc4e50006260c1e484fb122901ee278846d154201ec4dd41cf82c60afc2a982a502fb22e42ed82bd14a2296c5b5417789b629ca0b1c69907420f1c0f48163057e0b5c0ef840f17ca156c1da86910d261f5436c874d0dae168432b84e508961cac0e7851902ee05f41d5876e83bf077c40184e50e090ed61d0816303be2f741da43c782c61d643ec88110a7e155c34585a910510e860b181df0d3207a415f82d7132a1f1436986d50f7e1d2c3dc87c10ab614fc3498657089605dc0be855b0d26195c1e384e500060e844e147059322376c45a469982c6215c0ef85530a8e24cc6ed87d28a8f215c0ef899085db2f3c548416382c610043b283e682c70afc2f18163057e29442a982a50b1e2b6c081876512f1058e2a38553054a0afc0b187051876274473b8a1b07c60bb434c881596f22bba382c76507d612142a38553057e163c152816308d2160424989cf06322b1c4bc41638ab61a442d0868b19922644596881502c61c144014765918e2b1a21dc43b0a251c1627c884f0e0a145443e8855115607ac2ac454789ca139c41e87650a8e2102070c0e117d92d6e1e08cbe961b26ec58681e6909322fc4248d2113c1255e2658490911f163c2c046bd89b6255a2e5c53919e233e434585cb0d7a13a43d545eb880e223a2e5c7b109da204a04dc06900ca023c04d85ca831717ac0c5425583322cca01ec03d04a92d6627284e311e12c5612087a4940f029c096485d89ce139442e4a03940e2fac501427189b609c2578cc2d16b6308a0a3c1470a021692512ce271869273e2be8be914f6040a000cbbd176e2e145c88001139d128e23084a2938f144c1e0862a8b93172409249019202271c0c1879a938f24043c34997938e045c0878996938f271c0888b1493130c445ac485190a22e244c44595944a2ea40898af0828f17d42ca8146921731bc485490182f605e4480492b89ca138c4954bef8b1615c25f6c999083d1e663cc86690df523fe360820a914f349450448a3914e228a43bc87708b9214647f811310a12da65b489a497d70d3c1a48c04922f245c5f58351069a291a5f5ca3106a6314a5f2c3cd079220425accbb3146204345ac4a4b96ca36d44d0416f88d205ba48bcc5718ce0d3c525490b92160f2c48b4b89971226925b4cb69069e2d625f1c4290d79229e1e588a692232444499c413126503de5e180f714952f7e1758a418d6e0dc466083dc940b290473c4a0394060d045024a51818a3562506ca0d14a12f3e0028ba2978b30dc50d834f184527b627d85c4801300244f68c1f142924ce208840b12652f061fb8c2e915b286c61b83491859115e1e483cd1159022e0458ce708ad27b6724834114211ade0548cde8887274c22189ce8a070c846bb44a188ce140c35b83ef094118ae32e8cc916ce27b4522442b8c8a0c0c211435d885618ac1ae4ba79b62014454e4b958aee38044cf86b68e0b14f43824a7389ca22c24f4cae313d2188a1bdc30d06f522be26e84df115d1266034806514e508962128cf883bb35b45228499044a07725c7c55309952dfe26f8bde959713ec30749b788c628e423a436d88c60db2487c4db0c7522962778e7502b11e56162836e8c8b2b2c20f42bf857e1054206890f057e19142068415114919164db82bf082a103447442bf96fe1f7c15f8b7f0a7e155434586070f96378c3af42bf8f2a2e3c29f85550d2a18a434586190c0e2dfc3e586450f6a0afc3f8479596fe1f2c29f85550d16181c2a982a71bc2038c15c8794971f2dfc3ff42fd89e60bf25bfc7d106dd2dee0718d8096f304245a54b77820225e25b9c0ed01d62a825b8cd81032203b4075862715412d7e21389908cb3) (ReplayFast.packedGroup 6 0x25aa29fc0e90ecd14de20c891118d5149e2bd86988a07293c53f831d01da0fb225dc95d1b29115e333865f0c5619f41e0862e86d7115c1b544a1885e19ca1cbcc8f135e0e5a240cccf1371115e323838088972484197892e887f17c406b8ad2885713ec3e544098cae17aa149cad519f60a4a1e3c09d19290ed627184fb138d0e9e303861906a90e960de82be86e70f8c0a9422199a20bba0dec1bd0616088427981d3061606f41108cf10d1619746d380e306e60c345b386070f96188c3f843738aa6261a1b4c0250dc10c2e01c81a5074e00e40d284e30a720c2a012c02507490d563118651171900d66868035029905b60b68a7a85fb06ec01c41bd857e33c41aa8221056a1a4417e81bc86ab1d7c1aa84e305e6109c414435584420ad40de82af89e6223a110c2d708e61e9c678868918ea1a2c29c8221055e118c364830d06aa2d0c293883686ab33c4345865d1cf2118c34885a1199220e427d89ef13b206ac5148512855f212c1578844844333c4345865d10ca1f2c2318e790a7213ec11041bd837a051c0d283a6837b138c0de88690a7e051c0d2830b98fe118c3e541bd89d206f217fcae3196e0bb608f8d7a85bb1a2c34a86070c3218a44f440e199e21a54314868b0c32181c344853901c20bfc16e89e905da2352070c78f0ed603843bc42ff90e62aec45f42dd90de05e416e42ed8eca221a173c461111909ee27e868284431384110424789ca25ba112c5430bb9060626d8180841f0b5c56c41cd8a86268a070c4630d920c342934039807203840f482d70006083c0678225048e0ed40e6424799e21a2c30387eb0c4620a40718886844b033c678868918ea1a442d08539044a0ed449484fb12be10ec67c422599e21a442d08923126a2b2c489420f828e33c434586190c0e00e407082b50006163c067820f03021fc2107c58f056a188c0718b17029a047c5c682bd15720814641414780061d940a38620839b33c43448c750d22168429c88170dce1b946ca89ef065a13ec32c41bd99e21a442d0868b199214e41798b2d08c60894364417d812a083c178403982fa000c678868b0d22197466485a1048e1f2c0e68b671cf200e4130887f09f610fc0de8a4484c333c4345865d16ce332423186910b420892123c0e102fa163c15a84e3078d089627d836882fb03840018cf10d221684440817d11162b043e5417d8006220415a858f0f96137c0c040e182fa0384001824710ca1eac4328cf10d16197429c85530f5227e41888e05082a08943d9424782fa000c07087c119e21a2c32e85390aa61efc4fc83111c0a10543e4822588be154426683c9138612ec1aa417d800605f43e38cf10d16181c15b80030aa61fb431180e3029a0374266885082fb14e431b877519f1058e27e860e81c303840018531044a18dc678868b02c61ebc3d587810f4503860018553054a05f4070416390ca058c3e24225904a204c21285ca81c318dc678868b0c0e038411282670f822f8c3a542258e921e846f187a281c333c4345860705e61dcc3748de30d5101a60d687b28007000c03481a301c211a438f809b047103860d18003044a100439380e0844b01a40d1855b0d2a18a43458607000615442348dd50a5e095c11c83eb01c609a422541f5959620ea0f3cdd501c1077e1c087ca839f0c641908dd504c6246c550852e8347068c18580690aa6164416d81a30aa610640ef41a380d2154c18581a301360eac190891b15420aca0d1c0690a72155c34886890cca168463a81a303ce14e442b8cf90aae1a2463a86910b421a2c66483eb01c6073c0fa8b95159623ac42d88c883eb1f2c0d088c111962d4c42541e780d2154c0ef83e30616246c48c80ff09960aa440a8a1a83bf01a429c85570d2219942d0868918ea077c0d1c539082a29940d1809f13c1077e2a9806903bd073e42481cf172a0c4c47a41a3834623a447684a111d5077e26582a91875068e20481a2839f2164469888312e623ca0d1c8f911de252427288ee810b02a4304406980d210040428413145a214c36e419389b627ba042c08500d2000c2a9841304f610aa042c0030aa6021427882b5041a08541128e7708d20dcc35c40e184720f92042c06914ca073c27682ff03bd01ee070852e80d3021415b82610006154c0f382e709e2141c190831900d201940fa807b00420bb203dc07b004e07940d184ca80d313c4123821300d2132c0c942e78aa602140f382e704c10bb620c8a7e85cf34944ad85370a8d079e2f18003010a09842a98a510b1e11746ec82b7047e246c28185811b522a8458b83e312ae272412b8b1701c6156c345860704d219a43e5408584c2000c042846903ce092438f8d6300d313c415a821300d211a438f85510662115a0f3c003010a09846e782390c4102161308553010a13c415a8249048e141c2658d63160a079c109408590ae098411f8553010a1e644c8408585ce0984042855309960bb431042e78b1e09841738dcf14a211742c086210aa6132c001832106320f8c24082630a5e0a1c4284547886e0d9420e44578632151a091ccfb0246130a130c261056e154c22b85550a0e15ec17a445784c2000c22b85531baa08e4283857b056e154423485a88a8f098c297427b8aa211a42ed827b15710986001845708d2098427882b5041a085438f83739ac60c6467d8551012e))))) (q (q (q (ReplayFast.packedGroup 6 0x173c49646138f1a1e2426fc40309bd177627d89368a772cbc53f452583c2000a276c043118e03bc387847f153511561e0842d08a90ed627983b489bf0f342a1842f0a4913763de87c9053a0cbc3b787b886db14cc1b6423d89ba26da045c23d01150db626e836c83e7139c0f942dd89b627b211dc4170b16116422e8d4112f628dc5db898f16ad07f6402853b100e1efc3f2825b0a6a0b740fe86130fea163415b823b0fa60a746cc84df09b21ea42ee8c7b1555137e3df82dd0c261fd415b81fd0fca1634276880310162ab426f44ed85ba184c3fa82b703fa1634402853b100e1efc3f28535084a13b42ee8225053a1f4a309c53b100e1f9440285ff83061d7a29dc1fd0a7608cc1e0858b08b210b44028543048a202a29dc41703f9137e69a880888ef049c5a042dd84c21d4c3fa81790f7e03a42ff87e484c309843df875303fa105c403880501d217ac32986070c461f92130c1fd195e1f4c3df87531bc6181463a8261100e07f440589df085a1aba130c1fd195e14ea0fec80d03fa200c40584df04c21d4c0a38429034a167c3df42618f7e09840d281fd1006202c40682dd0dc611dc404859512360c640c9872b0f1d09860fe88031016137c406800304c2202216ec7bf101a07f401c81a50c261f920fec725101a0b743cc82b500ce1d4c38288070e7207f23ccc7990f5107f621381fd10091e663df880d10ca20243f287bf16f6068216ec7bf101a33c43fa87990ea60b743f247998f32019c39247998f5220343c784e713de202a392c72510111ce626d880a8e4b2034678868b0d2216843df88650f5213cc1da880a821713140858c7909e22cba0bfc17f0ebd1ac615b8d988d5f1c9420f41c788c2138c27e86ad0d5e1ac432e865f0b4226e40e383410a2515262a484fd0e711e562a684c51612124239cc2c3147916561f2873907d509fe428827f0b291e3e4ff87f48f172bac2b58afc8e4b364420b872486d30da447f478391ba03e444d477997762ecc1a289d28b9f13ec2e7464781d21e6a315c41f07d61b3c2cb45258c5615dc29242e789c613f417386470a251d1621585ce820b1314082471f83021f2a360c46b092519ce4198823065e2032300c7b90f4606b43ed433589f613cc19a412799e6049a006c4fd0019111e203842f088d14f6103831b0c4e0e82294c1db055a3722121c4db09f6090a01dc03b01b2050c07742e185c211520a8c2b900fa0544538451f9416270228ec24d037614a4300851d0a7a219428f85c584821ef229ec5290c02138c28e873f0f41147631985c5048214f4200851d0f5914f629486330b8a0904300853d0d1619741f2830d16ce172a29ec5570a7a1eb228ec6010a5214f431985c504821e8428e83eb01c61d143d2451d861a14742e546018ce6171612682a9099a300a294c24d03761bcc023851f85522f32282c7790f95114626d84e710c110ee59489db021a2df21d5c57f0af62acc2934369803e0da21ccc399083e03744ba43999702279c4ba81131a2a2b8219ac46300fa0e641e084508667152416184fd12a90ab627d8577055a256430f851f0d6a365218fc57709f610ec4af415182a2075c282431785821712150c1a5155108ae2318577066a14844ac41058a9a15b2033c6031b4e0ae455e80d900ce01f43c58da705722af406c806700fa1e0c52f822b0d82369c15c8abd01b2019c1d5852906661e3c3ca831f0e3e157418b812909962a7467582bf020a243415086008f2b369c15c8abd01b2019c03e87828f1f369c15c8abd01b2019c03e878b8f0629c21d5c3ab1bb201f415c8da7157a03643c1c96d0e550eae6ec83aa841b17bc5c681a50c3208343128cb28f032dec31145238a6a29b429181968ef314d431d424589b629d20b0c37d02c20f5412285011c263642351cc3f17822d321efc42f07bd173e21785cf0d4505ce1d881728edf09bc07c876f0ad61dd43b58cf3146e2edc0898af68eeb32ec19d80b100460404525476f8ede32ec19d80b1004604045b4476f8ed633cc5dd8af9022628ea3b5cb610ad62d72009c0131a8d02e605a80b916351aae68d82f08b3f14c42cf45738a9a15ca2cfc5790d5633e21fec191034a184a11dc2c50b3d042e23484c50a9a12fc08580a9047632541fe475f976225c23acc1a50071138627081db15e6188a339c6730ff51d4626f8e008e9318a4306861f13d11cae0db81b5004d1ca614f854f05511c9e1f88c0c8e0f0b140e643ad946a060c31943958b1a0eb2107c783041e05ec47e406b80ca01ac1ca4111821e04444e94481890210f2382c58f1a6909961328c9485a714d416946e982e202fa373c19100051b9660983f187e22cfc1f78b3a8dc3265c55a46d38f5a09043fb46c98152347235cc7d901f2206a354cad7139a042458d46998a9e2fba34acc9718511a0e18d8158834736040d1467d877e349a339c2410f61143e5df8bc90a222e4a202c32f00de2a621efc1fd1282101428783de87570c6c1d546679692280a32ccd41067e107232bc33f016232ec1c846098a9e1822328c31b114918de367893e8c5710bc315462f927a32ec246462b888a366c21e4621959a0e82307c5350f8d10fe2a8843e8c13162c6fa45f188c613ec006445188921d4422845dd885e150c6d18cdc8b971f2c0d687b48b53153c0cd82908aab231c4d845478532) (ReplayFast.packedGroup 6 0x1c243a3871b02f704540bacd930c39056e23985530a39052e43287c519e21a2463a86910b421f2c18f862c801f003c4fa4111858e0b2202bc05703f903e6180870e81ef151416e40f5944a1aa2078cd0f0429034654f8526819f1b3c0df40c5978a07f205cc0271ae603ba05ac7c50b8605ec3b4402d81ee044401640b3832e096c3f940af84e22d440338866812b14fc41f408b946a05ec0154071991e32141c94069812a344a00cc44700b6163400c82b500d20f9a024c535048d00661f3807100320f7c223858d195e0b5c0718cf30026231c336808b015e152c07c8b2b03fa01244d0849700b202d43d086d10f62096414b8de1075206ac05940b58b1a0b5c65783df088e01c467980190026231c336808b015e03e459580e303fa01244d08059092e152c58e817b016a28d43e386ef04b237840d380b3816609e205ac071163a05ec0fe8059195e0b5c0d681a90daa1f140598b33033208b459b81b1167902ce1ef81fd00e2111c2c68b1d0c6a05d464a876b06561a040598227167a0b945a740af995e1ee407180190b1a111c0388cf30026231c045860104da182c33087db1cf21f7a045c0e3020a07840fe833b043a022c3ea87a3080a1f72045c0f9081a2f9c53340718032111c2c68caf0e9a03e41f380e319e6004c038866d165600ac082875d081a07f2038c3e70b1a0ad4034cc7b0eca0066223801900b7102c0fe402d934a045c5904019856e111c2c68caf01720064082812703fa32041f380e3005a03e43ee87df065e0dac11d87d8805b26843ba8b5d068a00b42428b54805b2db46798b00803332bc59a80b9005a1f0440980cf07ca0c3400c881708c611d4331860d0c461f9a024c40d09ba01a4416402d995e2cd404580c5056e04bc1ef8447195e0b5c58e802d057a0b9459e80bb009201c4595805b13421ac40fd8b370be606c412f83a70c2101c616b8caf07be03141728b3d03d204bc33f8b3313421ac410d820901a1016e5338b3d034a1a1c12a820a8093031402483c103762cac01682bd088e016c51a84250735016e05c84f503a500b60628395005a012405c8a50809306ec5958a2d16ca0f2c51a402d872a031458e812f03d200b40578b2b0092268435880b5040a07dc5338b3700e2062407a4049818a0e540578b2b005a07a458e8b4f02b6098409782d71342012405a86b1040a07dc5338b3700ba01c411185f70b6216b42d985ab0b72177c02d835b030a0c441bb40af8b1a0804640402d934200b40148b2b03fe299a045c0c501720adc65787b90fb603c459a808b072a02bc0d78b2b04023662045c0c5195e2cd405c87d503861f6404587df09f62dba057c0c5195e111c15b8b35163a02e407881e90faa1b5c36c812f05ae0e545a7815b1b321f7c10281f714ce2cdc0578071044616b42d985b90bbe0f0c0c28543085e0912078c1bb0c022cac08080110295031606281bb034a32bc22380f90f720adc2c68c8119360764100811f05e20af42f787ce818b02e42c680f1145a18d41ec858d145a1b7415b8caf012a031435d82f081e302e4657844701f21f5407886b903860e540e482490c0238da0e4c261088e03e465780b90faa1ae40e183cb049e043452183db07620ecc2c141c3857a109422383cb039903460e48a6681731634233860303760adc6cc8caf088e049c00c848f0386076c07c8b2b166e02e43d087b10f6a37843058661047902e60c48b1d07be07ac0f78b3d14ce0b941c6803b071e0e1c37089a114962c2c5aa8223017200b406841db83761f7c3e787a30c02076c5e541c38386078c1ca448f83762abc56f80f90c01119e15b858d1a69111e2238caf056e1f0c3eb82590b1a119c4108d35103a26d430187ac88cf07f422382b70f861634247881d020a37a440f83e70f5a208427c846701c613843f4448f904217c44074447888e07842c68447020a207c3e18caf0fae1d5c0748de10c1607f42d08163101d111e3e18caf0fae1d5c0748de10c16198440e8a3916ce2082222c04d108d02260448cbb122d103607c832f08161dd45ae8cf315ed10261c483d4880733145a343df87be04ca1f6c3650b490f7e6578b348737101c0e6437b8aaa325217dc72919410986299860e83cb1054206880480db1a5c200815307da01b41bd4051813a014433e41b38c72143a085c51f161d03460ab805f01a22d944d08b63073616f2068c15700be012c08680d1148628fc17c8a2e813f27545138b2280f710bc03d809f080e091a04fc17b0872027c03d836703660f2c4a5409f80f60d9c1e58439085e253203dc42700f617f432985ea80f7027c1ef807b1272102434e407b813e01ec213842f10120f3420185cf088a073432982c1120616743d38504813f01ec213842f013e0f3420185cf088a194c30387810f95027e08582c1058a0f7c217854303ca1ab42c2869d11da22a448e8977013d079603d86070f0205fe213817b088e1f2a085c40919dd01ee085817f00f5042e21381e502fe042a0f2c12f04c2109c21783cd0806111432985fd1025042e47888e716b214cc1e6868e80f7184c213812f00f6239c1e684030b9e23d203dc4df08d2153426284390b1a25dc085848f03ca1e542bf82fb0d5601ea309c3df084e24c40bd844687bf109c1ef44df8c26137c48489eb0813102435944df8c26109c1e684df0806)) (q (ReplayFast.packedGroup 6 0x71c01e81a10332154c15282bf038e00f40d0806103fa178c1ea80830912132c00481d908320fa20eccc9f0961020e1ea81fd143630dc1a98082838f00f40d080610aa60afc6c081e1002619b42f18418837b018c0044177872e0ebc4be40838342069411585590a721d540bb8cf8807b06f40d080610aa607f415f803d0bc607941ea82a508320fd42448c3a807b06f442b81fd057e00f43e584150ab61a442d0866901fa0dbc11f8abf045500f60de81a1057e06942a983f901c60f9c20c82b71622163c58b8083007a0b520dec06109de06840d281fd057e074c313831b0742019c0de87c507fa1faa0dec1bd0636103c2ad89910d221a242d08c750b2a0c7c3e541bd83ce103c22841a180c2057e0018981171e1a0a030c2bf037a057c03085c10ab61a2c30381a10c460d5c44c41a181c60f9c2a9841900c306f40af8cf10d16181c2f280e3037a057c0d08cf10d16181c1f383eb00c207dc0e382c50eed071e0d083e707d60184678868b037a07f420a815f038e047c1c2406180c2074a0e3c6070c322e340fb41a185fa06840de85530b82133420c81d88343071c0ed858f056a068407181530d4e07e455c82bd0d6e258421683d908b506860e38cf10d16181c0ed815f037a068444c875904d5076e2c78602838f057c15a82af037a051c0d283cf117a1dcc457859e82bf06f43e341418a9e15ba09ec00903f904ee0e3843c824b32ec1f2411d86320c84131411b882207f208cc30d090101d61e481fc80b3046c08e811900b204940ed84650aee050409e807502be17242d641258b6217340a4813b02be0492019c033028104d629282ab1b0103de3f0880103fa04d440c83c901ed04d623488010fc20b0c2a281fd0dea08f41e083cd105608ec18d8191194607bc6c0836107ca1cac64d844f026908ee40087b7047628f211ec8010fc203de16180f6847713ec41a40f781ee20d2113c34d03f9078e27d88e482cf13f42a0859b0d3617f45ba89dd0cbe19ec0b384a30a2a089c0f1423584822ce2116c3130e921ad2115c9ad0f89088e1608354843b132c29e4211817607aa104cbe503f9080632387c483ff10641ea890b122230ca0fdc8c715c907e60ff803883ef22646f1877a83eb13942cf41e793ee156435e41d98aa62b0a0cccc7915ba06645038644839f0f8c5bb41cd8f9233b43f7418b85f613aa069c18b01a5064e18c86c0819b0334678868b0c0e11a437381a519da07340c986270e321c4436281e516fd064e23486e7034a0334678868b0c0e064a0e6c1f700ce07320c9c4690aa208e40c9852e839b0334678868b0c0e11a437381a50aa214bc0e7819384ae37dc1f540cd99e21a442d081e7019a073418d81930f41073631384690662019c6c088c71539064e27781e909ce17140e6824d0a3221c41e08666819b079c06681cd0f7903363e581d908d21544678868918ea1a442d0868b1992257c0c9842d047e07d46ea8b27083e08e41f581d70076033410841d988d21b9c678868918ea121c27887cb03b207e20fac1f5107907e644f895e83cf079c678868918ea07943e5858f04862d6c4af41e78aa610640f341f788d21b9c0f9c5510c6d07be2778ae680bb017422241eb80ba19020f1c05d12a1002e02e800a83b701742cc41d9860e02441dc8c7906c9073612081930f95072614483ea838734d426441bf946e15ac51d41b998f60f520d8c4e5160d06a60748452833b0ad42c68df916622ac20cccc7915ba0fb20c7c5450545061627d879e82f70c344c3415181c605420baca45133e16120aace03089e04fe01d841e822f22143b8806f107d043e04f810f022e269a08ac01300820aa42f181b880c7113427780a1063618ac0a2841e80c315fc1c7837280bb017403085570a720172030c06100c601843e540638d16186408a871680c301740318061059e33c2064c6171a0d030e1448d8080bf14cc17b405d8186018c030805d00be1b2c0ba815480bf017c0318061084e032409f85d50ba219ac67084d505621c5a064c17b00be0184385872309b6032202ec05d03090556061817b00be018436182b10d8d0176031806109aa19d430f80c300be0554158805d0d8505560bd815480bb018c03084d50cea187c2ec805f00ba0ac43808179031d06160bd818500be018438b87230e820ac4160861f0e7a1ad42a18589085a105c170418f81d204ea061c0c30e36030c0ce8198818705ec06186df00be018436d82b1058218643128ca90dd9055638581150e0503265538702818705ec2c5818f0c06032420b80c28193162c3018a5900c60174030815513ae0fcc18389fd08362a0c06e8a6107ee1c8439d87150e7a0b0406484fb0455055602e806303520a2c15c849b03f207dc54381e9087204bc0d88a9302aa29da0d8c2351b56153c47f41a98572053c2c5841b12fd063e0bd818e8187162c11986350185063e02f805d00c2063c38186f70e0207cc2fc8ce10561063e0d486f9031e038c6c841a98db6017403081150c3a17ec0f986de82f705ec0c281a7882e00620cec61d0cd6018403184d50e8d066608a8708831f35f408a417b830a05ec3f587150e1a150c21783cd048a1c5a0bdc17b0daa017c0318061022a067430d861d194a190c3358623031e038c26a872f0b3a36042e5874282f7018c03087c502f61d020c2c06300c2) (q (ReplayFast.packedGroup 6 0x8b40fc40a3851615040f2819109fa0f2418b400d83fa0a2c00184c708c2196400681fd0516088c3b182e7061a028a031c1fd09e60a2c03182450012000c161803c8187131c6314063807a08042798c9903fa0a2c2bb806306b2380436686710582197c1c087f680c7107406181c9085a046400140098012018a0ccc1fd063613bc24a8d81022a2bc2031c201063613bc45284cb1b0204540cc4009801215444c081fb0c6e260423486270e562a6c6c040099b020c6c4c0821703fa08040f082a5193e018c25880088403080439b8254840307f4001827b007a05ec27d8463089203ec6c683cd0cb6198c1ac820118ea183420e8269085a14842c242c3870213e422b42bf864a00f2158cb990ad62eda157c77903f9022604481fc85570f8c4bc4259832a033a0d1c25b04b2068a112c7c509561faa057c0af02da08940a84003800620c207bc00301ed078e00181e2838f000c0e341ff800607fa100c0030401045e0018116812b000c04a418580060612059c00301650a8e00187828533000c4804297800619ca145c0031065011e00180468513000c225428180061cb213dc0030df909e6001890a84e3000c42e426d800624aa135c0030de5099e00186a084bf000c49d425d8006243212ac0030df5094600182708493000c39a4247800622da122c00311b9090e0018888847f000c461423d800622ca11dc0031109088e001892083f3000c47b41f58006249a0f9c0030e61079e001876083cb000c3c841df80061d9a0eec0031141076e001882a83a7000c37a41cd80061bc20dbc00310c506d600188d68363000c42641a38006226a0c8c0030f0d0606001877e82db000c3f9415f800620620adc00310bd054600188228297000c41f414780061eda09ac0030ee1038600187cc819b000c40040af80061f8204dc0030bc609c202cc00316a1012e1a781fc807b000c41a4039800602ba003cd4907d5000e01c803d000e000c3f68cf10d16181c31180e30872154c5d54003807a000c678868b0c0e057c0d2826d01c601643a7868d0a62360446687e6800700f401c8439026a000c0d284130ab61a2c3038ced0fce10940fa403d8aa6012c066809b00ce13bc18d853d007a141c0f984ca819b00e43a581fd081e27dc5af409b8f8200e40d887c28097001c3e34039809600e4678868b0c0e154c0a380e30136033413680e1034a1942066c04b007a33c406686910cca1f0c3e481df03f9051e025803919e21a342988d81028e1d2c46687c0828f012c01e8cf10d16181c06681a3034a360401c8ced01c21d3a04dc09b0e95038601c8147034a33c434586071121012e01c80070f8e1d6c55d87ec807333c434586190c0e001c2a980390f8e012c3fd851d0572088c3f6404b800e00e407082b70b1e0604417403981c2012c15b858f0e3e32043828039034a122c2ca404b80960ae407084f1093200f40668067000606d40db82db09e2154c265814b1592113c29d414b8aa6132c597404b807a033409a8003034a33c43458607039a012c3f14135807a154c0f340e1800e20943e28cf10d16181c3f5805999da069409a8002809733c43448c750d22168418984fd13c21e92003c00701c633c434586070cba012c07080590f95038602586230fe201660888b66800f052c0038059028e0ae40708cf10d161864303865d07d60c345b387cb0ffe088c3f840e7915a07f2070c0070615016602584e919e21a2c32e81a5022211f2025c04b19e21a2c32e80070072069473c88168097001c07084e3000e33c402c82f308721a2c664865d02960ae409781e500962d9c27d824306f229141cf82f906b901663448c750d16332400381e500b213ec0ad837880b323d448f892512e22352025ccf10d16186430388d50f96088c47a400783fa064467886890c921a2c66486070cba052c0f48ab70aee119439f81a5035e001c2318b67061a135c02c83eb0392127c0f280e306b209a4290825d03ba012c02783ff0e2501660038cf10d16064432e8b67061a181c4fd4007874a33c434586070322016431180e30296197430c8ab70aee05443448c75000e05b42a8879d084e0bfc49b8d31120901660a583a519e21a2c32e86070c32064455b85770e7e05440d581af03fa1a4c2d185d303d21df407384270fd6079446d8d3111820164471846104f501661b3855102da038c0bc805882a305443f8409b8c461d3a00fc01f01350646678868b0f96052c34885a1076905be11d83e4829733c43458cc9029613ec196815b933e29120a5c7b5029633c434582670855052e678868918ea1a442d08e53085a09441e0815b16d6052a0b6cdd507d628cc46c830d04c607e423a4111862207f207fca9d054901e60c88d8103c215ac0b740358bc6069c15b80ff02da01e40fe81db1bb2163c15281d3157200d408886351936133401c8851106220641f1898883a703fc10281d282db176c1028c9881ff0adc0ed858f09ee053c0b680ff047a069c26682a5156108f62c782b70b0213dc58b8dd906c6034454f8ab905020b1c1b4423b87c605520fcc45f0a5d03260648ae283ef1a140fe41ef860a1c3a007c00f09da0f4422e41e7819a08720a8cced0c4606940a841d994d2098a0e3c88901d21e4a0d0c29907d506660fe848d178a2bc423584691a9d020e0fe8bc515e201861d7837a807b) (ReplayFast.packedGroup 6 0x285c610822d185101ee2668419122205440ed876d005a10bc68a853680ef079c0a881db00f605b202ec0af03b500fe01f808f00ba13c414584cb0c5e01dc03f408f807e132c04f8683011e24f465d8490813f132c01f8c79067601dc047c28b099613f414b813118c6100c62e40778a7a07840cc8418807f00fc001828b02a2076c14b84a080730294653402b819a051c27d8114804700e4060401781ca07aa008c4e503e9003e0d3800f06e2354c00784c50022058420e4011803215ac0d3800f07aa1674453858d05ea0dc41f58e0f083d003e00c856b0b1a008c1f1800f056e033a007c01900460f8c00784c50ad6153404782b5002e0044253809f192d00460dd82ab01ba01dc0158010811f006401183e3001e13142b5858d0a9a0bbc6cc801f075631ec280808f15a6073a047c22912f1008e00780190ad616342a6813d096a129c04782b518f629bc177822f07d62a6c01184b10156231c268864481570ad42f080ed029e05ac055867d066e324c05e86b6819f008c0a9408f827a0eac640808f06f6027e0538093817e25e2047c13d191e0e443b2400f898a00642b5858d011e024c04b800f07c604f4647837b056e32040688023072613d200fc2370965003e00c856b001e0aac0d380dd11be107a007c0970d7e04f2000c367098a15342ce80270962129429784b30afa0ae4067801f0ad60f9c06b829f053611c4007820b0716056c04f81210c72144400080d3019708045da400f853e09bc2b582b90afa07a42a684970406340c1178d4b001e070431c810b01a6072c2f685af0292032c53c40d38886273411a89ca803f15342be857107c6007c4bc4027862a0c742ce84f30a9a160424c85670aca0f9c069802701ae04ca069c021033e06540298a711c29007e1f588d9003e00843998100803f15f42a6857101ba0ae42d382b5098a007c0f4802701be12c425284b30732034c5f4841e81a7105c2a6849704de0a4c31c89c5174a2e645c3821701a6171c267837d1735056e1c5845c829b05dc1ea413180ea057a06ac52d0a5612f41de80d4821307240db41078e1e0f9207fc1751425032e065896302ea2a5a065c23504022592060c53508a615e40d887eb047e18a416f40bd883a1ccc19f40ad89ca06d204ac41f08460f942198966810f0cd401e40818c42023203fc25f00360f5413c8497099631a202ec5e3007f00fc698828b000600140708281052900fe001826d007e00d40e6800903d214cc14582d702cd00fe0028003051611841368003028e1bfc070401380ba2fa401f858f054a08842bf82b7054a04cc00989790cda0f8c21d8507008d017601f858f054a088415b805d1ac2107a02ec9791b2e107a01fcd1b086a0a94175816b083d00be123815b015a091200ec075047500465e989db042e2f52002c01101c6001417189788023163c07181a7005e001400e81c70a860044216803f00ba03840f880e903c90176004827100ba14d4074818513b9017611d811700ea2a3201fc0e3034e00141f58d81099a0b0a017c44d005d0046071800512f20014071801d0b1e34440088023056a01fc04380c11b020252011c2f50b02030410283aa803b0adc0a680dd12f100162c7800508b6038c0d382a5003a032c19c8851099a132c01f8d810aa226fc67384c304fa272200ec2e3000b163c07181a7005e0b5c21c844d000a344406e8be902e200740118287034234f40408113017a017451d40bd899a08e4265405d82260a0c0718a47137a09fc4f980bd073a04c40ab805d0d490206374803f00cb2efc5dd821713a500fe23f84cc800b038c1f580e31a7e163c017844d01ea214400281a70b1e02046404005834e038c42881c700ea001401f8109139605bc14584cd08d23604190824901fd00fe4c68217163100160d380e3038e21440898107000a266c4a9816f00ca00fc14582bd08d203fa15ec1a7099903fe57280fe848713ec01e41f1834e00f403a85e307d6000c1868448812b069c04a82eb057a000c2c9800908f6090a0b2ca8d17fe07c45ea410f95fe2ba42888b02816b022c2db80b502ca1e12086cac50839027e087809f16de043452642c38586286c1628c3b04020ce461642c385860b1650d8ba307c6044c57742c3986e30ec0ba8a1a8487002412189f70a8610ac34d41fd864e07f2144c32b03f909ee1a081fc84ab0f140fe4235868e07f2116c34503f9085e1a481fc84030d2c0fe41fb86a207f20ecc30f03f907261e681fc837b0d0c0fe417586a607f20b7c32f03f9058e03281d881fb136c07e413b880e1d1208cc2dd0079045611a82c10a36148429440c38832140a051c42503b5023623683e480c7112401e40098012079c214815e801307f4004820106be169c64a806300060c6c4c08d8103c204540de4063807a08042bb81510a8613ec231808d01460c3433c81c900c603f41ac83c1197e19ba009c02100262dda051cc750c9e05d2046c46308ea363432d835918ea35fc20e406382de0faa006c5770dfd0026031800903fa0a2c001800d007a196412f801b01860cbc0ad8243027606b4216808d1409018e14585770a8213f403181fd0792058c32a867b085a332420e83590ea200f2031c28b09fa006c0fe82890cb2132c631400d83fa018c08c8201001a178c0514119836a10a40c040a3851615dc05184290476)))) (q (q (ReplayFast.packedGroup 6 0x4f40018013001e005c0d3858d09920f5403c8d2f000d008e552841c8027000c00c80170026158c04140138006069c00b8df900460ad4015806107aa004c0ac8d81000f01040034013855e06ec0458012805700ac01f40138026278a011c003034e37e42c68023006a1adc17881b9114d00d6011802b8066323c1dd841c8047000c6fc803f000637e400181a70b1a0f74504817c802f000c00c81a7002e008c6fc802b0ac600d40538371007f0994019c033007b011c6294033806628c413d8a3a806b000c00c802b0ac6008c6fc8017080200d401f803d008e09ec02581be808f31741168a46807b000c00c802b0ac6008c6fc803c807f28c46298217189a00f66478309006f34f420e40358006163464081a707aa000c0d38d5306fe1072019c04b042e3132015c003004637e415b858d0442000c00b8023005637ec053833d027900ae00180230b1a0adc6fc81a706e20882011c003056e069c2c6800f0046070c1ea40238006006415b858d0ad6003c00b813d067a0bd469282db0991005e00182b71b32000c00c80171bf20adc093801d87c6214200bc003001e15d200aca0f183208040fd8c1719763052009cbdb045a2f62008cbbb178e0fbc5e140098006108c0f0816107c9001600184170b16116402a8094800700440708535000a000c239803d00260d9c0338d810012038c48784db09f60b4c2eb852308a6065c33d86ad0a2a062411f81810a42365416c8032802703840028059002608fc00a80090352064200ac003002e0014009803d03f200440e9807509f608fc011811f0256063c310801503ba023458287330995004e01e801101c2000c278801d00120ae400982c104b60ab40eb820d023e008e00b8003002213c404a841f089e320a009c0110572000c00b81d3036a01d400a83e707ca063400980eb06320474550872b13920aca00ec05901c214d431d867b003a06d40f180750a25007602c80e10a6a1854670863b0d5a0b0401a8ae2802f01ec0088003000a1064488859107aa09e416d829917790056001801105b60ae427880050142113c20e841f191e037403b83e301e900460088005047e00ac01e4011802201d400a8009002e09c4008801d00460792008c01704e200540048037002208ec011c1a90369004601b801704e20054004801100de008c08b4037802a00240ef81350a6a090c28b4011802e09c400a80090022052c011c1a903610046120801704e200545358009000a00444a38945137e092a00ac005002a008c0a280dd008d008e00a8129023e005c0708005006e0174071803f004501761f58153130a000c4b48437083900de00b8dd500060054095862100ba00dc0c984930b02017c1f38153089e372c20e809706c9017e01b80031baa0054095862109260f8c06e8005055204ca02ec57b00da005c002801501c209c402e815301c60f8c02f826b049a057c0598bfb06ea2a1202fc0050551017606e80050286011e1548978802b005c01b8003000a107c2118645060e17d400a81930afe053c6c38076807f011c02e4037834a05b401b80e0802f0014001831b0c4e005c1d085b5007e087454e80f6807f000c63c8b70802f000c18d8d8103c2001415d8d3502aa00142c84013800a00fa006cc8f0839000e0b680e1001a005c00182c100be088c0f98543005e018c0ec81190582095428880130b0d018e0018017058212ec01e405f8006044403a8062802f0014066400d80e600340048003007a05ec192400d81c2003403980090006107401e825106b217a40f181a903090036039800d0012000c1f2830d057d00362168073001a002400b80030802113c63d80e10bfa017c133864b0c1a03a4311826907f60912039c073001901de154813c80e7021c0014047858212aa00bc005019a05b4070800302a20b0400b403f84ba0b3400282a7054611da01bcced0c0a31d41608cfd006b047c0a885431af6162200bc02f0a86013c14481fd002616242c3842d0862087c20f811f19fa13fc25581ab035e02ec00b402f93260bb406440138d5a1ad430386190c5233b43118d3b171a2b440d5803701ca08640ab8210802305e4079400d8a3a0016070803d005e004400280350026000c023846304b600343d24013807e00440178005006a002400982b70b1e34d44e4815f04ae01d4134860b0b4203f2036c3e700e611741f2802d090a04e201ac4db016500be008800501c200d404d8009016500460178009002100be036802f00ed01763f58425036900be008805d00da00f407081a3130e0c6c001846306ce0c3409783d301f60db432d8ce1005e0f842248109039209540d6835d03890176008806d0012017403bc2a503fd017615a84f318f6019c4d9807d0186106448880f105d22952008c06d00ba004439b8250802309e400880ad09ca088c11e84070e0d0176070853500ba01b604784d900da13bc01e80a301c214d431d86ad02a21a740ed406d807e027c055808f0146164c2bf84d902be03840a881db02da10bc229807701c601b2055c0ab04f1028e051815e815700fc04fc73300ee074c06140478006011c31f408f811e01ec13c408f922201ec047826d0b2605440af81db084a2bea047c03f08d2023c28381930642377c54e408f80f609e41ea8987007e11a42a88319091212fc61b827d090501ee39b807a80ff) (q (ReplayFast.packedGroup 6 0x4e0098014806b3214025805080531ecc1208074804b13f42ee4015802a033401a8024802b00a4045801480530254037809f005200d606f80cf00a2011c0308c97006900a604a806f013e0096012802900d60142014c02901620f54021831b099230b41008a1a804b0254037857b014a00a401284ad029a014401e81751439009604a806f0afa0294068802900860094014803500a20dc46a980430afa15ec013838b042a01141008a1901962802022cbfd019630aa013c20907aa0142012c025008a0c8c01381ba8053026404a80a500de15ec2be8029009e3004515805106e20f540a68d5300fe30e401380ca809f037c0678051008f011c34a80608053026405284ad185200a4118804700a100a604c80a5095a30a402784af07320344600821b142e01fc02380b700a20dc41ea80ed1aa60d9c1c58b9f186230e4547815d0746032c014805e813302e461c88df007202740418c3d14a6237c01c80830132354c0b98171154603240ea8273016502e605c881f085e209a05cc01b0171032e079842f000d02e627e8c3c813b00e46c7406b80c2011c65d80ff18510186030822702ea2842030cc210096285a023c235042e285a021c043142607ec60e4043837a0804508403d80a205d45004037807a00dc0ba8235143d00f65108c430402311a01bca23042e311201ac175046a284a00ac0d700290006030805101c2005c082803500c600dc05183e500861ccc00084a501b62a0401e83bf158900f60288061006e038400b810501460004031803507ca1294021873301b62a0420e400180a2018401a806301c2005c082803701460f94142804301e200f452780010007129c64b809d1539000601b805100c2038401a8063002e041407883e5007a293c3998043061a028c06580af0a5a011c07780010005011e07589a9017215fc035403d83de03e4296827d015d00de0288063006a005c030807307c600f40238c8f006e03540864037991e36c401b404784fa12e201ac047020e018402880e1002e041402380a3006a1322065c9cd01962ef201ac0a300c6010c23f8319006a14ba023c0610cb20144039804707c6314a00bc013002d042624480c6820f04940fb410580a202840328c670236016c40d40b59036060c02e4007800e2792001c007016900060008002804f009c00141038562000a080c007036503f60a0800281f7001c1d640f7800e083a042c007010903d6003869e81e7001c36940f1820a000a076c16100050386003872881bf001c36440d7800e1f42069c609000503462b98002819f001c26940cd8d32000a064c5a90005030e00386388183001c31940bd9942000a05dc00719b102ce003889c815f179c00140ad84ea000a055c49b000502a60038cb0814b322c00140a38ada000a050c5670005027e2c580028137157c00140978a9e000a04ac54d0005024e00387fa811f001c478408d800e0b42045c0070599021e00388fa8107001c1294081800e0b2a03ec00710e901ee262800280f3001c1264077800e1fe203ac0070ff901ce2b5800280df15c4001406d8aca000a032c5690005018e003829e80c3000c57f80510ad60f9a02fc1e90b75017600387f680b3041c1f34005800a1d2a028cb9d142a044c3188aeb01ae34441714023814e025c05483b1004501060018401055e15ac1588443045a2e5a01fcd3f001900ae5f089e304022f6a010c57b04b200aa00cc00307ca006415c80eb1baa00842bd855d007e0204244802b833e00aa01fc3e500320ae40768dd504b200ac0cf850314fe03e4264846f024500ae00389ab042600e409f4021803203ac07682db1906180c00183e51baa15d4387871d0a9a014c3cb841d158a15c413e80508033001c00182b90b16105c1f28a590316126c3018095028608cc43b89bf0aea1c3c2a6802511fd004e20b8002800b1f0c00180050042105c527802b0aee078421580070006105c0c683e70a86062c077801300b6132406d842d1a7a129400c402b80b60084215854300061f2c20b803f0036253c015403f80061f2c20b858b020a0984015c00309b627c422a89dc80431f0c0bf87c4800b00143e286eb045604ec3e1401998c2293410b8654802f08cc001401385c2000a007cbd317a208b44ed40078006004c00c800f0ad6158c14e8007002e04040818021014a029c0e88c970981005e00180070032005c007401380060064007829d00260ad42c6856b000e31ec6f4850102020072009c0131a36000c00c8007001e004c2b58cbb014a00ac05383e30a1a01945068113021d00ae00181a706e1005e2b5801c8027000c007829d0032001c2b583e302062142007c0070026005c01f8dff06360ca4015800f099100fe01f80028027000c009803f856a001c6cc800f0aea0672009c013001f000c0078dfa8027000c0038013002e069c57684c903762e8c0458bd68027000c00c80070056158400784c908fe0c64190852f002600d66ea82628027000c00380190056003c264848906360f8c0d38035002620443d7807502c900d60018019000e00ac2b0800f099211fc1f18d1b012500ae00180071bf632ec0734013800610040e48c370f1623145f485c702261102003c3eb00060064009800f002e231c19d856b034e163409e800707aa34bc4538bde800f000c00c80130ad6003c00b88c70676) (ReplayFast.packedGroup 5 0x93a012c01f004a207200fc003013e15ec0098b2f07aa007c4a1808903ee142c11c402580b6027c012808700fa023c2178048804b1f1c04f88250a6a060c2ff824f11a1007e001809f0af6004c59783d50112024405683c70471000e05080028037026c001401580e6000a009c0650005003e00180a11cad003639386e507e2295a005c0630005001600181f700e600ca001c01301a6007c0098003051a006c259802480070054012801300360e64026800f001a125c04b826f0802030c0028027138a169c02b825916fa061c0e58ccd00520fac46c8acf000603940748103001607f43ab40298b4e004c00a83e3087e01040b18070804b00340618ba2801f006c03d8469003e003c012401f801a004c00f8291010a011200fc00d00362ac425a801512f20f8c021400f814e00341b8837b01cd003600680130036003c0148371003e009425480fd0afa151a014c02902d205c420f4029803e009425484b701cd00960098097017d007e0098097003d003e00d800d00260a4400a897907c62ac40098097002a01b403d84b5018e04f4020800f07aa180c07d401f8c7a02fa006c025003e039c33b800c803f006c0148013012e007c04280a907d6325c20f80dd01ea2e0c05740298036005403d83e3027a129c036805100260a3c0148603041100a60e4804a804b01a41b8808c8037006c23980250052132406240299976009400d84730992039a012c015003611cc009809701620f540348509004a0f8c1c584c9033603f45778137093a2a243ae4025802601a41b881a1011a032200dc029006a006c0e4805101620f541b880690a122bb40d08d530d46009401784fd01ed00be3138013012e0e845b8806718f214bc2da8262804b2e645d083f71625006e01a80290036009403b802f000e13c401388270cae05bc617402f8f8a00bc3f540359036207c02e8183039213f402880690a122e92014c0930026025c0148039033602a413b402980522074217882480532e840c188248027004c5f48dad083d004e0098029004e00f400980470f8a1f640138077006a005435c8b4b00da180c3f58a35000e2a2a025c1bb146a10ea023c013039201440348371019e009c0238035002a060c5c58241156201b43018081162a29243d14047802a00d401480950026009c01e8ab100da096430180c1087500a60098027002600d401487c50fb2209c03b84fd0a920ccc23c82a10f5d00a60098035002a072402880cf148202c403481d50a120e64558806d0c06035c5d6802917f100d600a801312f2231c1f1864d0186010401a89c4808b25e400a88c707c63254021c0c3008100f6234807b040d))) (q (ReplayFast.packedGroup 4 0x4c42880dd02e22662009c003012e028c00283e30026107a008cc8f0022107200dc001002e1fac00a83e5007e00240548037058201da004c015031a0f941f38003083e10742cb81450606003c2c0838300b1000600080150012006c20f841d01ba323c00e80048037002400080150872004400283e3003610e40048001002a004400283e3076e10dc0b888508037108c009c0dd10a100461dd8c8f1589002621c899d083e10e400680d900120dc4096400d883a36241f54009883a107c21c8003028a29741ea40018872000c00083e707ca06340038409083e16040a2859680030f9c07181c90001001e1d88d5307ae2b12001c00b000e000c04f8013103602d408d8bc2800f004c1f2801f013e001c2bd89b30026293c001801b063a098c2978011174e26a406c800d0072237c672808300120402008c01b0006004c00381e104b215ec2be809f1976022406783710716354c0158011042a03ea00fc01307cd003604f80070af626cc0098a4f031a098c1f2800303c2006c20f841d01b203b40298088800f000c009800707ce34540164007804a007c003805b004d001e2be809f0036004c217842107ce107c20e83e5031a037406c83030b7e098c0298021067601e4003800c804f000c0098c6a804b027c40d805d004a14cc0c1880f0236) (q (ReplayFast.packedGroup 2 0xb043d2400d802a0f941f3800b012e042468a800d0381003e00a818d07ca375404b830306fa098c5318058801b00541f283e700aa051400c800f0181000600580050002025c05e801100ee107c08f8097017a1fac160822501c60032008c00b012e02f44ce80058016025c00180170036028c008800507c6) (ReplayFast.packedGroup 1 0x16001404b80030046000400a800907ce0f9468a8109000e003c2118055028a00ec00c80ab10f20e241ec89bf001a02ec01886e103da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20552 : (runProg 6 (evenMask 217) (s20552,get4 s20552 0) p20552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s20552 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5125 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,(R (R Z6829 u28 28) u68 68),Z1115,Z1115⟩,⟨Z2242,(R Z7693 u28 28),Z2242,Z2242⟩,Z3548⟩,⟨⟨Z295,(R Z5367 u90 90),Z295,Z295⟩,⟨Z1374,Z6978,Z1374,Z1374⟩,Z2592,Z3830⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5636,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R Z7168 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u12 Z775 12),(R Z6742 u68 68),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1954,(R (R Z7413 u28 28) u80 80),Z1954,Z1954⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4985⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z6851 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7744 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u71 Z328 71),Z5441,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7039,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2634 u52 52),Z3876⟩,⟨⟨Z620,(R Z5723 u107 107),Z620,Z620⟩,⟨(R u106 Z1758 106),(R (R Z7200 u52 52) u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2941 57),(R Z4435 u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z6760 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R (R Z7450 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3335,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1197 56),(R Z6871 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2463,(R (R Z7768 u28 28) u52 52),Z2463,Z2463⟩,Z3666⟩,⟨⟨(R u71 Z363 71),(R (R Z5517 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1557 63),Z7061,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2664,Z4056⟩,⟨⟨(R Z678 u30 30),(R Z6013 u68 68),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1819,(R Z7248 u28 28),Z1819,Z1819⟩,(R u63 (R u57 Z3029 57) 63),(R Z4659 u117 117)⟩,⟨⟨(R Z915 u90 90),(R (R Z6780 u68 68) u80 80),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,(R Z7483 u80 80),Z2030,Z2030⟩,Z3390,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5294 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z6905,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z7829,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨(R u65 Z430 65),(R (R Z5568 u93 93) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R Z7097 u28 28),Z1633,Z1633⟩,(R u62 Z2781 62),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6723 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u109 Z1902 109),(R Z7276 u52 52),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3105,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z6802 u68 68),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2097 57),(R Z7562 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3473,(R (R Z5100 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1121,(R Z6835 u68 68),Z1121,Z1121⟩,⟨Z2250,Z7708,Z2250,Z2250⟩,Z3566⟩,⟨⟨(R u7 Z304 7),(R (R Z5388 u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1378,Z6988,Z1378,Z1378⟩,Z2602,Z3858⟩,⟨⟨(R u12 Z548 12),(R Z5658 u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1701 65),Z7181,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2874 u117 117) u120 120),(R Z4307 u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z6746 u52 52) u68 68),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,(R Z7427 u80 80),Z1962,Z1962⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z6857 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2368 62),(R Z7750 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3619⟩,⟨⟨(R u71 Z332 71),(R (R Z5450 u100 100) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7045,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2643,Z3880⟩,⟨⟨(R u109 Z629 109),(R Z5739 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1768,(R Z7205 u28 28),Z1768,Z1768⟩,(R u121 Z2955 121),(R Z4486 u100 100)⟩,⟨⟨Z871,(R (R Z6764 u68 68) u80 80),Z871,Z871⟩,⟨(R u7 Z1996 7),(R (R Z7459 u52 52) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3351,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5224 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z6878 u68 68),Z1222,Z1222⟩,⟨(R Z2479 u64 64),Z7798,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3716⟩,⟨⟨Z387,(R (R Z5527 u93 93) u100 100),Z387,Z387⟩,⟨Z1585,(R Z7068 u80 80),Z1585,Z1585⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4086 u107 107)⟩,⟨⟨Z695,Z6149,Z695,Z695⟩,⟨Z1825,(R Z7253 u28 28),Z1825,Z1825⟩,(R u57 Z3033 57),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R (R Z6785 u68 68) u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u56 Z2042 56),(R (R Z7488 u52 52) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3441,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5316 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6920,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2535 121),(R Z7848 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3787⟩,⟨⟨(R u12 Z452 12),(R (R Z5589 u100 100) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1650,(R Z7126 u52 52),Z1650,Z1650⟩,(R u62 Z2789 62),(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨(R u71 Z742 71),(R (R Z6729 u52 52) u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R Z7285 u52 52),Z1925,Z1925⟩,Z3116,(R Z4939 u90 90)⟩,⟨⟨Z1076,(R Z6810 u68 68),Z1076,Z1076⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7613,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3495,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5141 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z6840 u28 28) u68 68),Z1126,Z1126⟩,⟨(R u12 Z2260 12),Z7723,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3574⟩,⟨⟨(R u71 Z319 71),(R Z5406 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R (R Z6999 u28 28) u52 52),Z1388,Z1388⟩,(R Z2610 u122 122),Z3862⟩,⟨⟨(R u12 Z555 12),(R (R Z5678 u100 100) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1724,(R Z7191 u80 80),Z1724,Z1724⟩,(R u56 Z2888 56),(R Z4380 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z6751 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u110 110),(R Z7440 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z3315 u120 120) u127 127),Z5010⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5181 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R (R Z6861 u52 52) u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u63 Z2420 63),(R Z7755 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3645⟩,⟨⟨(R u7 Z337 7),(R Z5460 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7050,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2647,Z3884⟩,⟨⟨Z653,(R Z5748 u117 117),Z653,Z653⟩,⟨Z1779,Z7220,Z1779,Z1779⟩,(R u62 (R u57 Z2966 57) 62),Z4545⟩,⟨⟨(R Z885 u20 20),(R Z6770 u68 68),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2012 71),(R Z7465 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5252 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1232 u120 120),(R (R Z6883 u52 52) u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2488,Z7808,Z2488,Z2488⟩,Z3758⟩,⟨⟨(R u1 Z398 1),(R Z5536 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7073 u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2740 u61 61),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R Z703 u110 110),(R Z6713 u68 68),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1833,Z7265,Z1833,Z1833⟩,(R u121 Z3059 121),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R Z6790 u68 68) u80 80),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2058,(R Z7523 u28 28),Z2058,Z2058⟩,Z3451,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5340 u90 90) u100 100),Z268,Z268⟩,⟨Z1355,(R (R Z6936 u28 28) u80 80),Z1355,Z1355⟩,(R u121 Z2548 121),Z3805⟩,⟨⟨Z493,Z5602,Z493,Z493⟩,⟨(R Z1656 u80 80),(R Z7143 u52 52),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u126 Z2816 126),(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z6734 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1936,(R Z7290 u52 52),Z1936,Z1936⟩,(R Z3120 u122 122),(R Z4950 u90 90)⟩,⟨⟨Z1088,(R Z6815 u68 68),Z1088,Z1088⟩,⟨Z2196,(R Z7628 u52 52),Z2196,Z2196⟩,Z3505,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5146 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R (R Z6845 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z7737 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3591⟩,⟨⟨(R u71 Z324 71),(R Z5425 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,Z7018,Z1392,Z1392⟩,Z2626,Z3868⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5696 u100 100),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u106 Z1746 106),(R Z7195 u80 80),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z6756 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),(R (R Z7446 u28 28) u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3321,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5194 u90 90) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R Z6866 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2454,(R Z7763 u28 28),Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u7 Z341 7),Z5488,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1546 126),Z7056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2659,Z3923⟩,⟨⟨Z667,(R Z5858 u117 117),Z667,Z667⟩,⟨(R (R Z1813 u100 100) u107 107),Z7240,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4598 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6774 u68 68),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),(R Z7471 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5263,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u57 Z1239 57),Z6892,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2503 u80 80) u110 110),Z7823,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R Z5552 u93 93) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1614,(R Z7079 u80 80),Z1614,Z1614⟩,Z2772,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z6717 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R Z7270 u52 52),Z1871,Z1871⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1025,(R Z6795 u68 68),Z1025,Z1025⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7544 u52 52),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3458,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5354 u90 90) u100 100) u107 107),Z287,Z287⟩,⟨(R Z1365 u28 28),(R Z6942 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2584 u52 52),Z3826⟩,⟨⟨(R u12 Z503 12),(R Z5620 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1666 1),(R Z7156 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2826 56),(R Z4199 u93 93)⟩,⟨⟨(R u12 Z770 12),(R (R Z6738 u28 28) u68 68),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1948,(R Z7358 u28 28),Z1948,Z1948⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4968 u93 93)⟩,⟨⟨Z1109,(R Z6821 u68 68),Z1109,Z1109⟩,⟨Z2209,(R Z7688 u28 28),Z2209,Z2209⟩,Z3527,(R (R Z5120 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1116,(R Z6831 u68 68),Z1116,Z1116⟩,⟨Z2247,(R (R Z7695 u28 28) u52 52),Z2247,Z2247⟩,Z3550⟩,⟨⟨Z296,(R Z5368 u90 90),Z296,Z296⟩,⟨Z1375,Z6979,Z1375,Z1375⟩,Z2596,Z3833⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5639 u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R Z7172 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2836 63),(R Z4263 u90 90)⟩,⟨⟨(R u12 Z777 12),(R Z6743 u68 68),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1956,(R Z7416 u80 80),Z1956,Z1956⟩,(R u63 Z3231 63),Z4986⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z6852 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z7746 u28 28) u52 52),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u71 Z329 71),(R Z5443 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7040,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R Z2635 u52 52),Z3877⟩,⟨⟨(R Z621 u45 45),Z5732,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1761 u100 100),(R Z7201 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2946 57),(R Z4455 u117 117)⟩,⟨⟨Z859,(R Z6761 u68 68),Z859,Z859⟩,⟨(R u7 Z1990 7),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3337,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 Z1202 56),(R Z6874 u68 68),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2472,Z7777,Z2472,Z2472⟩,Z3675⟩,⟨⟨(R u71 Z364 71),(R Z5519 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1560 63),Z7063,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2665,(R Z4067 u93 93)⟩,⟨⟨Z683,(R (R Z6021 u52 52) u68 68),Z683,Z683⟩,⟨Z1820,(R Z7249 u28 28),Z1820,Z1820⟩,(R u63 (R u57 Z3030 57) 63),(R Z4679 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6782 u68 68) u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u56 Z2033 56),(R (R Z7484 u52 52) u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3425,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5296,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z6906,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),(R Z7832 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨Z440,(R (R Z5577 u93 93) u117 117),Z440,Z440⟩,⟨Z1634,Z7102,Z1634,Z1634⟩,(R u62 (R u56 Z2783 56) 62),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z6724 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u109 Z1908 109),Z7279,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3107,(R Z4925 u100 100)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z6804 u52 52) u68 68),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u106 Z2177 106),(R Z7593 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3488,(R (R (R Z5102 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1123,(R Z6836 u68 68),Z1123,Z1123⟩,⟨(R u12 Z2251 12),Z7713,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3568⟩,⟨⟨(R u7 Z314 7),(R Z5397 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,(R Z6994 u28 28),Z1379,Z1379⟩,Z2605,Z3859⟩,⟨⟨(R u12 Z550 12),(R Z5661 u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1704 65),Z7184,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4371 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6748 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R (R Z7434 u28 28) u80 80),Z1963,Z1963⟩,(R u126 Z3302 126),(R (R Z4993 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5176 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R Z6858 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2370 u42 42) u45 45),(R Z7751 u28 28),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3620⟩,⟨⟨(R u71 Z333 71),(R Z5455 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,Z7046,Z1461,Z1461⟩,Z2644,Z3881⟩,⟨⟨(R u109 Z632 109),Z5741,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1770,Z7211,Z1770,Z1770⟩,(R u121 Z2957 121),(R Z4518 u107 107)⟩,⟨⟨Z873,(R Z6766 u68 68),Z873,Z873⟩,⟨(R u7 Z1997 7),(R Z7461 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353,(R (R Z5062 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5231 u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z6879 u52 52) u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2480 u64 64),Z7799,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3718⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),(R Z7069 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4107 u117 117)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z6329 u80 80),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1827,(R (R Z7255 u28 28) u52 52),Z1827,Z1827⟩,(R u57 Z3034 57),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z941 u20 20),(R (R Z6786 u68 68) u80 80),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u56 Z2044 56),Z7508,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3443,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5318 u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u28 28),(R Z6922 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2541 121),(R Z7849 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3789⟩,⟨⟨(R u106 Z473 106),(R Z5593 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1653 u80 80),(R Z7132 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u62 Z2790 62),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6731 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1926,Z7287,Z1926,Z1926⟩,Z3117,(R Z4941 u90 90)⟩,⟨⟨Z1077,(R Z6811 u68 68),Z1077,Z1077⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z7614,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3498,(R (R (R Z5108 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5142 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R (R Z6841 u28 28) u68 68),Z1127,Z1127⟩,⟨(R u12 Z2261 12),Z7727,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3575⟩,⟨⟨(R u71 Z320 71),(R (R Z5419 u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,Z7003,Z1389,Z1389⟩,(R Z2611 u122 122),Z3863⟩,⟨⟨(R u12 Z557 12),(R Z5687 u100 100),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1734 u42 42),(R (R Z7192 u28 28) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z4385 u93 93) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z6753 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1972 u110 110),(R (R Z7442 u52 52) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3317,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5185 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),(R Z6863 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u109 Z2429 109),(R Z7759 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3649⟩,⟨⟨(R u7 Z338 7),Z5462,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7051 u52 52),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2648,Z3885⟩,⟨⟨Z654,(R Z5800 u107 107),Z654,Z654⟩,⟨Z1788,Z7223,Z1788,Z1788⟩,(R u62 (R u57 Z2970 57) 62),Z4546⟩,⟨⟨(R Z887 u20 20),(R Z6771 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z7466 u52 52) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3376,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5256 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6884,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2497,(R Z7810 u52 52),Z2497,Z2497⟩,Z3759⟩,⟨⟨(R u1 Z401 1),(R Z5537 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1604 u127 127),(R Z7074 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2741 u61 61),(R (R (R Z4125 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6714 u68 68),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1836,Z7267,Z1836,Z1836⟩,Z3071,(R (R (R Z4909 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z6791 u52 52) u68 68) u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2071,(R Z7524 u28 28),Z2071,Z2071⟩,Z3452,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5341 u90 90),Z269,Z269⟩,⟨Z1358,(R Z6937 u80 80),Z1358,Z1358⟩,Z2560,Z3806⟩,⟨⟨(R u12 Z496 12),Z5603,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1657 u80 80),Z7145,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u126 Z2818 126),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6735 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,(R (R Z7297 u28 28) u80 80),Z1937,Z1937⟩,(R Z3121 u122 122),Z4955⟩,⟨⟨(R Z1100 u30 30),(R (R Z6816 u52 52) u68 68),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2198,Z7639,Z2198,Z2198⟩,Z3519,(R (R (R Z5113 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u109 Z2336 109),(R Z7740 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3593⟩,⟨⟨(R u71 Z325 71),(R Z5429 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z7027,Z1393,Z1393⟩,Z2629,Z3873⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5698 u100 100) u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u106 Z1755 106),(R Z7197 u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z2933 57),(R Z4415 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6757 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),(R (R Z7447 u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3325,Z5040⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5196 u90 90) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R (R Z6867 u52 52) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2456,(R (R Z7764 u28 28) u52 52),Z2456,Z2456⟩,Z3661⟩,⟨⟨(R u7 Z342 7),(R Z5490 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7057,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2660,(R Z3939 u107 107)⟩,⟨⟨(R Z673 u30 30),(R Z5864 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7241,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3020 57),(R Z4599 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6775 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z7472 u52 52) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5264 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1242 57),Z6896,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7824,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3775⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7080 u52 52) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u56 Z2774 56) 62),(R (R (R Z4135 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z6719 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1874,Z7273,Z1874,Z1874⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1032,(R (R Z6796 u28 28) u68 68),Z1032,Z1032⟩,⟨(R Z2080 u120 120),(R Z7550 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3469,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5361 u90 90) u100 100),Z290,Z290⟩,⟨Z1368,Z6955,Z1368,Z1368⟩,Z2585,Z3827⟩,⟨⟨Z519,Z5632,Z519,Z519⟩,⟨(R u1 Z1672 1),Z7158,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 (R u56 Z2827 56) 63),Z4210⟩,⟨⟨(R u12 Z771 12),(R Z6739 u68 68),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1950,Z7379,Z1950,Z1950⟩,(R u126 Z3201 126),(R Z4973 u93 93)⟩,⟨⟨Z1112,(R Z6822 u68 68),Z1112,Z1112⟩,⟨Z2210,(R Z7689 u28 28),Z2210,Z2210⟩,Z3531,(R (R Z5121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z6832 u68 68),Z1118,Z1118⟩,⟨Z2248,Z7705,Z2248,Z2248⟩,Z3563⟩,⟨⟨Z297,(R Z5371 u90 90),Z297,Z297⟩,⟨Z1376,(R Z6982 u28 28),Z1376,Z1376⟩,Z2598,Z3835⟩,⟨⟨(R Z545 u107 107),(R Z5643 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1695 65),(R Z7173 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4270 u90 90)⟩,⟨⟨Z782,(R Z6744 u68 68),Z782,Z782⟩,⟨Z1957,(R Z7419 u80 80),Z1957,Z1957⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5172 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R (R Z6854 u52 52) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2362 62),(R Z7748 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3615⟩,⟨⟨(R u71 Z330 71),(R (R Z5445 u100 100) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7042,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2640,Z3878⟩,⟨⟨(R Z625 u45 45),(R Z5734 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1765,Z7203,Z1765,Z1765⟩,(R u57 Z2947 57),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z864,(R (R Z6762 u52 52) u68 68),Z864,Z864⟩,⟨(R u7 Z1992 7),(R (R Z7452 u28 28) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3339,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5218 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1203 u20 20),(R Z6875 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2475 u64 64),Z7778,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3677⟩,⟨⟨(R u71 Z370 71),(R (R Z5521 u93 93) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1566 63),Z7065,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2694,(R Z4068 u93 93)⟩,⟨⟨Z684,Z6057,Z684,Z684⟩,⟨Z1822,(R Z7250 u28 28),Z1822,Z1822⟩,(R u63 (R u57 Z3031 57) 63),Z4686⟩,⟨⟨Z932,(R (R (R Z6783 u28 28) u68 68) u80 80),Z932,Z932⟩,⟨(R u56 Z2036 56),(R Z7485 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3433,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6909,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2515 57),Z7843,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3784⟩,⟨⟨(R u12 Z443 12),(R (R Z5582 u93 93) u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1637,Z7103,Z1637,Z1637⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4145 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6726 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z7283,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3114,Z4926⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6807 u68 68),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R Z7595 u28 28) u52 52),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3489,(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,(R (R Z6837 u52 52) u68 68),Z1124,Z1124⟩,⟨(R u12 Z2252 12),Z7714,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3570⟩,⟨⟨(R u7 Z317 7),(R Z5401 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,(R Z6996 u28 28),Z1381,Z1381⟩,(R Z2607 u122 122),Z3860⟩,⟨⟨(R u12 Z551 12),(R (R Z5673 u100 100) u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1712,(R Z7188 u80 80),Z1712,Z1712⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u1 Z825 1),(R (R Z6749 u68 68) u80 80),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1966,(R Z7436 u80 80),Z1966,Z1966⟩,(R u126 Z3303 126),Z5007⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5178 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),(R Z6859 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2401,(R (R Z7752 u28 28) u52 52),Z2401,Z2401⟩,Z3635⟩,⟨⟨(R u7 Z335 7),Z5457,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7048,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2645,Z3882⟩,⟨⟨(R Z646 u93 93),(R Z5743 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1771,(R Z7217 u28 28),Z1771,Z1771⟩,(R u121 Z2962 121),Z4526⟩,⟨⟨Z882,(R Z6768 u68 68),Z882,Z882⟩,⟨(R u71 Z2007 71),(R Z7463 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6880 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2485,(R Z7801 u52 52),Z2485,Z2485⟩,Z3742⟩,⟨⟨(R u1 Z392 1),(R (R Z5530 u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7071 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),Z4114⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6677,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1829,(R Z7256 u28 28),Z1829,Z1829⟩,(R u121 Z3046 121),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z943,(R (R Z6788 u68 68) u80 80),Z943,Z943⟩,⟨(R u56 Z2047 56),(R Z7512 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3445,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5320 u90 90),Z247,Z247⟩,⟨(R (R Z1314 u28 28) u30 30),Z6923,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2542 121),(R Z7851 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R u106 Z484 106),(R (R Z5594 u100 100) u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1654,(R Z7133 u28 28),Z1654,Z1654⟩,(R u62 Z2792 62),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6732 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,(R Z7288 u52 52),Z1928,Z1928⟩,(R Z3118 u122 122),(R Z4945 u90 90)⟩,⟨⟨Z1079,(R Z6813 u68 68),Z1079,Z1079⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7623,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3500,(R (R (R Z5109 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5143 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z6843 u28 28) u68 68),Z1128,Z1128⟩,⟨(R u12 Z2262 12),(R Z7733 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3579⟩,⟨⟨(R u71 Z321 71),(R Z5420 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,Z7012,Z1390,Z1390⟩,(R Z2612 u122 122),Z3864⟩,⟨⟨(R u12 Z559 12),(R (R Z5689 u100 100) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u106 Z1743 106),(R Z7193 u80 80),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z6754 u28 28) u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u110 110),(R (R Z7444 u28 28) u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3318,Z5036⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),(R Z6864 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u109 Z2431 109),(R Z7760 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3651⟩,⟨⟨(R u7 Z339 7),(R Z5474 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1541 126),Z7054,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2649,Z3886⟩,⟨⟨Z657,(R Z5839 u117 117),Z657,Z657⟩,⟨Z1791,Z7227,Z1791,Z1791⟩,(R u62 (R u57 Z2972 57) 62),Z4548⟩,⟨⟨Z897,(R Z6772 u68 68),Z897,Z897⟩,⟨(R u71 Z2016 71),(R Z7469 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3378,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5259 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6886 u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2501 u110 110),Z7812,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3760⟩,⟨⟨(R u1 Z402 1),(R (R Z5538 u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7075 u80 80),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2743 u61 61),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩,⟨⟨Z705,(R Z6715 u68 68),Z705,Z705⟩,⟨(R Z1839 u52 52),Z7268,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R Z6792 u68 68) u80 80),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7526 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3455,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5346 u90 90),Z270,Z270⟩,⟨Z1361,(R Z6939 u80 80),Z1361,Z1361⟩,(R Z2581 u52 52),Z3809⟩,⟨⟨(R u12 Z499 12),(R Z5604 u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1658 u80 80),Z7153,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u12 Z759 12),(R Z6736 u68 68),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1942,(R Z7298 u80 80),Z1942,Z1942⟩,(R Z3123 u122 122),Z4959⟩,⟨⟨Z1105,(R Z6818 u68 68),Z1105,Z1105⟩,⟨Z2204,(R Z7645 u28 28),Z2204,Z2204⟩,Z3521,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7741 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R u71 Z326 71),Z5438,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z7031,Z1427,Z1427⟩,Z2632,Z3874⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5703 u100 100) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u106 Z1756 106),(R Z7198 u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u57 Z2935 57),Z4426⟩,⟨⟨(R u65 Z853 65),(R Z6758 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),(R (R Z7448 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3326,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5197 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z6869 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2459,(R Z7765 u28 28),Z2459,Z2459⟩,Z3663⟩,⟨⟨(R u7 Z343 7),(R Z5495 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R Z7058 u28 28),Z1553,Z1553⟩,Z2661,Z3967⟩,⟨⟨(R Z675 u30 30),(R Z5957 u68 68),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7244,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z3021 57),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R Z6777 u52 52) u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),(R Z7479 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5266,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R Z6902 u80 80),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7825 u52 52),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R (R Z5557 u93 93) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7090,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 Z2777 62),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z6720 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1893 u45 45),Z7274,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3102,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z1044,(R Z6798 u68 68),Z1044,Z1044⟩,⟨(R (R Z2081 u100 100) u120 120),Z7557,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3470,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,(R (R Z5364 u90 90) u107 107),Z293,Z293⟩,⟨Z1369,Z6975,Z1369,Z1369⟩,(R Z2586 u52 52),Z3828⟩,⟨⟨(R Z540 u76 76),Z5633,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1674 1),Z7163,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4218 u107 107)⟩,⟨⟨Z773,(R Z6740 u68 68),Z773,Z773⟩,⟨Z1951,(R (R Z7401 u28 28) u80 80),Z1951,Z1951⟩,(R u126 Z3203 126),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1113,(R Z6826 u68 68),Z1113,Z1113⟩,⟨Z2212,(R Z7690 u28 28),Z2212,Z2212⟩,Z3545,(R (R Z5122 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R Z6834 u68 68),Z1119,Z1119⟩,⟨(R u12 Z2249 12),Z7707,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3564⟩,⟨⟨Z298,(R (R Z5383 u90 90) u107 107),Z298,Z298⟩,⟨Z1377,Z6986,Z1377,Z1377⟩,Z2599,Z3854⟩,⟨⟨(R u12 Z547 12),(R (R Z5654 u100 100) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u65 Z1698 65),Z7180,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6745 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,(R (R Z7424 u28 28) u80 80),Z1960,Z1960⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4989⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5173 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1146 7),(R Z6856 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2364 62),(R Z7749 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3616⟩,⟨⟨(R u71 Z331 71),(R Z5447 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7043 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2642,Z3879⟩,⟨⟨Z626,Z5736,Z626,Z626⟩,⟨Z1767,Z7204,Z1767,Z1767⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z869,(R Z6763 u68 68),Z869,Z869⟩,⟨(R u7 Z1995 7),(R Z7457 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3341,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5223 u93 93) u100 100),Z88,Z88⟩,⟨Z1210,(R (R Z6876 u52 52) u68 68),Z1210,Z1210⟩,⟨(R Z2477 u64 64),Z7787,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3696⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5525 u93 93) u100 100),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1584,(R Z7066 u52 52),Z1584,Z1584⟩,(R (R Z2713 u100 100) u120 120),Z4071⟩,⟨⟨Z686,Z6081,Z686,Z686⟩,⟨Z1823,(R Z7252 u28 28),Z1823,Z1823⟩,(R u57 Z3032 57),(R Z4715 u117 117)⟩,⟨⟨(R Z938 u20 20),(R (R Z6784 u68 68) u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2041,(R (R Z7486 u52 52) u80 80),Z2041,Z2041⟩,Z3437,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6913,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z7844 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨Z446,(R Z5587 u100 100),Z446,Z446⟩,⟨Z1643,Z7123,Z1643,Z1643⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z6728 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z7284,Z1924,Z1924⟩,Z3115,Z4935⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z6808 u28 28) u68 68),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7608,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3491,(R (R (R Z5104 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R (R Z6839 u28 28) u68 68),Z1125,Z1125⟩,⟨Z2259,Z7715,Z2259,Z2259⟩,Z3572⟩,⟨⟨(R u71 Z318 71),(R (R Z5404 u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R Z6997 u28 28),Z1386,Z1386⟩,(R Z2608 u122 122),Z3861⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1715,(R Z7189 u80 80),Z1715,Z1715⟩,(R u56 Z2881 56),(R Z4378 u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z6750 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1969,(R Z7437 u80 80),Z1969,Z1969⟩,(R u126 Z3306 126),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),(R Z6860 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u63 Z2407 63),(R Z7753 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3642⟩,⟨⟨(R u7 Z336 7),Z5458,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7049,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2646,Z3883⟩,⟨⟨Z652,Z5745,Z652,Z652⟩,⟨Z1773,Z7219,Z1773,Z1773⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4539 u117 117)⟩,⟨⟨Z884,(R (R Z6769 u28 28) u68 68),Z884,Z884⟩,⟨(R u71 Z2010 71),(R Z7464 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5249 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6881 u52 52) u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2486,Z7804,Z2486,Z2486⟩,Z3756⟩,⟨⟨(R u1 Z396 1),(R Z5535 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2735,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6697,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1831,Z7261,Z1831,Z1831⟩,(R u121 Z3048 121),(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨Z958,(R (R Z6789 u68 68) u80 80),Z958,Z958⟩,⟨Z2052,Z7518,Z2052,Z2052⟩,Z3446,(R (R (R Z5088 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z267,(R (R Z5329 u90 90) u93 93),Z267,Z267⟩,⟨Z1341,Z6926,Z1341,Z1341⟩,(R u121 Z2547 121),Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5599 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1655 u80 80),(R (R Z7135 u28 28) u52 52),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u126 Z2815 126),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R Z6733 u68 68) u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1931,Z7289,Z1931,Z1931⟩,(R Z3119 u122 122),(R Z4946 u90 90)⟩,⟨⟨Z1082,(R Z6814 u68 68),Z1082,Z1082⟩,⟨Z2194,Z7627,Z2194,Z2194⟩,Z3501,(R (R (R Z5110 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z6844 u28 28) u68 68),Z1129,Z1129⟩,⟨(R u106 Z2280 106),(R Z7734 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3589⟩,⟨⟨(R u71 Z322 71),(R Z5424 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,Z7017,Z1391,Z1391⟩,Z2613,Z3866⟩,⟨⟨(R u12 Z564 12),(R Z5691 u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1744,(R Z7194 u80 80),Z1744,Z1744⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6755 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u110 110),(R (R Z7445 u28 28) u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3319,Z5037⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5193 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z6865 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7761 u28 28) u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3656⟩,⟨⟨(R u7 Z340 7),(R Z5479 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1542 126),Z7055,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2655,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5843 u117 117),Z663,Z663⟩,⟨Z1803,Z7234,Z1803,Z1803⟩,Z3018,(R Z4594 u107 107)⟩,⟨⟨Z909,(R Z6773 u68 68),Z909,Z909⟩,⟨(R u71 Z2018 71),(R Z7470 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3380,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5262,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1235,(R Z6891 u28 28),Z1235,Z1235⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7813 u52 52),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3762⟩,⟨⟨(R u65 Z415 65),(R Z5540 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,(R Z7077 u80 80),Z1606,Z1606⟩,(R Z2744 u61 61),(R (R Z4129 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z6716 u68 68) u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u52 52),Z7269,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨Z1023,(R Z6794 u68 68),Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R (R Z7529 u28 28) u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3456,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨Z271,(R (R Z5352 u90 90) u100 100),Z271,Z271⟩,⟨(R Z1364 u28 28),(R Z6940 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2582 u52 52),Z3823⟩,⟨⟨(R u12 Z500 12),Z5606,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1663 1),Z7154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,(R Z4191 u90 90)⟩,⟨⟨Z762,(R Z6737 u68 68),Z762,Z762⟩,⟨Z1945,(R Z7355 u28 28),Z1945,Z1945⟩,(R u62 Z3191 62),Z4960⟩,⟨⟨Z1106,(R (R Z6819 u28 28) u68 68),Z1106,Z1106⟩,⟨Z2207,Z7663,Z2207,Z2207⟩,Z3524,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z6849 u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7743 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u71 Z327 71),(R Z5439 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z7038 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2633,Z3875⟩,⟨⟨Z599,(R (R Z5721 u107 107) u117 117),Z599,Z599⟩,⟨Z1757,(R Z7199 u80 80),Z1757,Z1757⟩,(R u57 Z2939 57),(R Z4434 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z6759 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),(R (R Z7449 u28 28) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3333,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5206 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z6870 u68 68),Z1182,Z1182⟩,⟨Z2461,(R Z7767 u28 28),Z2461,Z2461⟩,Z3665⟩,⟨⟨(R u7 Z344 7),(R Z5510 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,Z7059,Z1554,Z1554⟩,Z2663,Z4054⟩,⟨⟨(R Z676 u30 30),(R Z6001 u68 68),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1817 u107 107),Z7245,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3022 57),(R Z4614 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6779 u68 68) u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z7481 u52 52) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6903,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,(R Z7828 u52 52),Z2507,Z2507⟩,Z3778⟩,⟨⟨(R u65 Z427 65),(R Z5566 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7091,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2780 62),(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z6721 u28 28) u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u109 Z1899 109),Z7275,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3104,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z1046,(R Z6799 u68 68),Z1046,Z1046⟩,⟨(R (R Z2082 u100 100) u120 120),Z7561,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3472,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z294,(R Z5366 u90 90),Z294,Z294⟩,⟨Z1373,Z6976,Z1373,Z1373⟩,Z2589,Z3829⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5634 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),(R Z7165 u52 52),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u63 (R u56 Z2833 56) 63),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z774,(R Z6741 u68 68),Z774,Z774⟩,⟨Z1953,(R Z7407 u80 80),Z1953,Z1953⟩,(R u126 Z3208 126),(R Z4977 u93 93)⟩,⟨⟨Z1114,(R (R Z6827 u52 52) u68 68),Z1114,Z1114⟩,⟨Z2213,(R Z7692 u28 28),Z2213,Z2213⟩,Z3546,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20552 ok20552)
