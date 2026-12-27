import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s19606 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486484158687564480566) (lf 155653) (lf 155653)) (node (lf 64874877435942) (lf 7969930269934786052116) (lf 64874877435942) (lf 64874877435942)) (lf 66528037642343) (lf 1053942375476805656)) (node (node (lf 7748434236364146507923) (lf 8855355999663247949896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687899719) (lf 108858631045152) (lf 56630687899719) (lf 56630687899719)) (lf 2023543) (lf 7822230220953321111580)) (node (node (lf 6375612447) (lf 9150639019429028773972) (lf 6375612447) (lf 6375612447)) (node (lf 1071978771065159878) (lf 1071978769453793374) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 3178801) (lf 8855274919476792344620)) (node (node (lf 90068884478223274941366282) (lf 101164197412872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1794139) (lf 1080966172666970119) (lf 918833285802065972))) (node (node (node (lf 188423) (lf 900822185827434554) (lf 188423) (lf 188423)) (node (lf 136901614297269) (lf 999903580947988502) (lf 136901614297269) (lf 136901614297269)) (lf 131407411765419) (lf 954873077803057176)) (node (node (lf 954862087519248530) (lf 9150566955237920948296) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 57729796874249) (lf 828755801064947750) (lf 57729796874249) (lf 57729796874249)) (lf 66528440295513) (lf 8855274910680699322396)) (node (node (lf 11208532131) (lf 1117024657037197398) (lf 11208532131) (lf 11208532131)) (node (lf 5839151123) (lf 122058542219358) (lf 5839151123) (lf 5839151123)) (lf 3309935) (lf 9150503889449974857772)) (node (node (lf 26391299309580) (lf 6272586616372495335436) (lf 26391299309580) (lf 26391299309580)) (lf 1827034) (lf 126450683002891) (lf 1080962874132316212))) (node (node (node (lf 81000833945388945089052676) (lf 1117002666804314176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819316918) (lf 936853186433122330) (lf 12819316918) (lf 12819316918)) (lf 13503521126143666995246) (lf 1117009263874179096)) (node (node (lf 48930482233365) (lf 981896874993303628) (lf 48930482233365) (lf 48930482233365)) (node (lf 13758980291) (lf 7969786166841337839658) (lf 13758980291) (lf 13758980291)) (lf 2031856) (lf 9150539909450900865052)) (node (node (lf 125905692565667) (lf 9150639029324633423974) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916693) (lf 999917871512141912) (lf 14295916693) (lf 14295916693)) (lf 981870486713761803) (lf 9150611975841031946284)) (node (node (lf 62126769446957) (lf 7305676342096147333132) (lf 62126769446957) (lf 62126769446957)) (lf 15369789603) (lf 1026906483658555416) (lf 8855274924974350483510))) (node (node (node (lf 3288604689) (lf 131948912230464) (lf 3288604689) (lf 3288604689)) (node (lf 13758963907) (lf 1071953475719790624) (lf 13758963907) (lf 13758963907)) (lf 16174948529) (lf 1080990361923141656)) (node (node (lf 18143888236565) (lf 981901273039814740) (lf 18143888236565) (lf 18143888236565)) (node (lf 5369339916) (lf 122058542874718) (lf 5369339916) (lf 5369339916)) (lf 3293455) (lf 810742495222071340)) (node (node (lf 11208532105) (lf 891787497707929608) (lf 11208532105) (lf 11208532105)) (lf 8120901719) (lf 900818886352863243) (lf 98961818386484)) (node (node (lf 12282388627) (lf 828744804740546580) (lf 12282388627) (lf 12282388627)) (lf 61029942616135) (lf 1080958476085461016) (lf 7822338321638029361206)))) (node (node (node (node (lf 286739) (lf 8486529194683838267446) (lf 286739) (lf 286739)) (node (lf 105015777091751) (lf 104463671230486) (lf 105015777091751) (lf 105015777091751)) (lf 62129454227529) (lf 102260353220632)) (node (node (lf 46731190542357) (lf 8634031099575349706824) (lf 46731190542357) (lf 46731190542357)) (node (lf 15503794375) (lf 999917870841004064) (lf 15503794375) (lf 15503794375)) (lf 8121147447) (lf 8633886960198017777692)) (node (node (lf 35736342749213) (lf 1053962166686400598) (lf 35736342749213) (lf 35736342749213)) (node (lf 7583965261) (lf 972886383914582086) (lf 7583965261) (lf 7583965261)) (lf 3227975) (lf 1026915279751872556)) (node (node (lf 129205167022243) (lf 999903580008464392) (lf 129205167022243) (lf 129205167022243)) (lf 51683154018330) (lf 119852807749643) (lf 9150503893848021368884))) (node (node (node (lf 9739988966106397196292) (lf 1116994970223034426) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1531963) (lf 101165404782618) (lf 1531963) (lf 1531963)) (lf 130857655943338) (lf 1035937872303685656)) (node (node (lf 84023517438318590189256710) (lf 9150611991234194735176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13490512009) (lf 909828290939273254) (lf 13490512009) (lf 13490512009)) (lf 8121024600) (lf 1035913683047809052)) (node (node (lf 11476983971) (lf 8634112174264247173210) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 936857581124190278) (lf 14295916691) (lf 14295916691)) (lf 94560952975371) (lf 8634031084182186917932)) (node (node (lf 95119232770189) (lf 765688905285763084) (lf 95119232770189) (lf 95119232770189)) (lf 5973352481) (lf 1080989262411497483) (lf 8855419039062914973748))) (node (node (node (lf 13691486349) (lf 1053954470104891456) (lf 13691486349) (lf 13691486349)) (node (lf 532512) (lf 936833391868379162) (lf 532512) (lf 532512)) (lf 16040943847) (lf 128649974693912)) (node (node (lf 50031738724379) (lf 1080976068271849548) (lf 50031738724379) (lf 50031738724379)) (node (lf 129206375243971) (lf 104465013997610) (lf 129206375243971) (lf 129206375243971)) (lf 3293443) (lf 1080949679992782876)) (node (node (lf 15369412773) (lf 6272523563778688778248) (lf 15369412773) (lf 15369412773)) (lf 52232775720983) (lf 1116978477548142603) (lf 9150666019036560490540)) (node (node (lf 16107577516) (lf 855780695619272716) (lf 16107577516) (lf 16107577516)) (lf 15772442819) (lf 1116978477548142616) (lf 954863182198341686))) (node (node (node (lf 1812111379) (lf 1080983764853276736) (lf 1812111379) (lf 1812111379)) (node (lf 15369609411) (lf 118759604551712) (lf 15369609411) (lf 15369609411)) (lf 974899) (lf 1117024657037197336)) (node (node (lf 17594132414484) (lf 1080980466318360660) (lf 17594132414484) (lf 17594132414484)) (node (lf 14027432077) (lf 972886383511928902) (lf 14027432077) (lf 14027432077)) (lf 3227927) (lf 8633886968994110799916)) (node (node (lf 11879620745) (lf 999873890375434248) (lf 11879620745) (lf 11879620745)) (lf 8120901717) (lf 837769590141796363) (lf 1053941275965259828)) (node (node (lf 3557179428) (lf 101165002129428) (lf 3557179428) (lf 3557179428)) (lf 61029808136231) (lf 1026919677798285336) (lf 8855355989767643299894)))) (node (node (node (node (lf 1597587) (lf 8855473083357955145782) (lf 1597587) (lf 1597587)) (node (lf 135802505322647) (lf 855780696290361366) (lf 135802505322647) (lf 135802505322647)) (lf 13282196226605860044872) (lf 116553870213144)) (node (node (lf 83418980732527781374738436) (lf 1026930672914841672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 48933703852103) (lf 828753601907441700) (lf 48933703852103) (lf 48933703852103)) (lf 7986798679) (lf 7822239228152575868956)) (node (node (lf 35736342732817) (lf 1053967664244621398) (lf 35736342732817) (lf 35736342732817)) (node (lf 16174948557) (lf 999910180702109770) (lf 16174948557) (lf 16174948557)) (lf 3260747) (lf 1116987273641459756)) (node (node (lf 1053944578930204834) (lf 909801898499457032) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 122060489179290) (lf 136347495432203) (lf 8486457135990288580660))) (node (node (node (lf 9740205143287027277830) (lf 8855473085556978401338) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438948806682) (lf 828755800259641370) (lf 32438948806682) (lf 32438948806682)) (lf 62129856929895) (lf 954875276826345496)) (node (node (lf 1491095) (lf 8855491107652069310536) (lf 1491095) (lf 1491095)) (node (lf 14564270217) (lf 101166210678822) (lf 14564270217) (lf 14564270217)) (lf 16711884985) (lf 900805693153017884)) (node (node (lf 1351717) (lf 9150639022727563657306) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 8781650087062056714310) (lf 1744981) (lf 1744981)) (lf 126450682494987) (lf 1053936877918928940)) (node (node (lf 95119165653132) (lf 7305649320498383061004) (lf 95119165653132) (lf 95119165653132)) (lf 5906235424) (lf 1080992560946429963) (lf 9150611980239078457396))) (node (node (node (lf 385035) (lf 981901273039798336) (lf 385035) (lf 385035)) (node (lf 1663171) (lf 101166210138144) (lf 1663171) (lf 1663171)) (lf 62129856913457) (lf 1053962166686400536)) (node (node (lf 120407060603027) (lf 8855419052257054507084) (lf 120407060603027) (lf 120407060603027)) (node (lf 15772377291) (lf 972881984928546864) (lf 15772377291) (lf 15772377291)) (lf 3227913) (lf 8855419025868775440412)) (node (node (lf 10847144907794593103878) (lf 828744803935240200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4353854988144777773126) (lf 94563771711499) (lf 819754093999734836)) (node (node (lf 3557187603) (lf 891817189219811340) (lf 3557187603) (lf 3557187603)) (lf 57731139264549) (lf 94562295316504) (lf 1035927976698970166))) (node (node (node (lf 10403094675) (lf 1117018059967332416) (lf 10403094675) (lf 10403094675)) (node (lf 15369674953) (lf 118760007204896) (lf 15369674953) (lf 15369674953)) (lf 64877763379250) (lf 7822194192156302082076)) (node (node (lf 86322065875085) (lf 9150566961834990714964) (lf 86322065875085) (lf 86322065875085)) (node (lf 1827025) (lf 972888582535184458) (lf 1827025) (lf 1827025)) (lf 3195173) (lf 7822239236948668891180)) (node (node (lf 101166882275492) (lf 828753600028393480) (lf 101166882275492) (lf 101166882275492)) (lf 5973286937) (lf 102258876825611) (lf 7822320306140008218676)) (node (node (lf 99517816152213) (lf 855780696156143636) (lf 99517816152213) (lf 99517816152213)) (lf 1108016365720846502) (lf 1116991671687872536) (lf 8486457137089800208438)))) (node (node (node (node (lf 1409359877) (lf 102260353269818) (lf 1409359877) (lf 1409359877)) (node (lf 9076626847213796245654) (lf 999900282413105174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 60480320978986) (lf 128649974513688)) (node (node (lf 117110136348821) (lf 1117002666804428872) (lf 117110136348821) (lf 117110136348821)) (node (lf 48933166964745) (lf 7969786163542802956324) (lf 48933166964745) (lf 48933166964745)) (lf 16712130743) (lf 8855256896282189807644)) (node (node (lf 1335331) (lf 1080990361923141718) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 1071971073275052112) (lf 1728595) (lf 1728595)) (lf 3309929) (lf 918828887755554860)) (node (node (lf 26941055131661) (lf 999873891047030792) (lf 26941055131661) (lf 26941055131661)) (lf 778331) (lf 1080976068271767563) (lf 981883680853770292))) (node (node (node (lf 352267) (lf 918844280247222336) (lf 352267) (lf 352267)) (node (lf 104466155454618) (lf 7674638252865355120666) (lf 104466155454618) (lf 104466155454618)) (lf 7449960551) (lf 116554004594712)) (node (node (lf 18143619768329) (lf 8412670172889455689804) (lf 18143619768329) (lf 18143619768329)) (node (lf 58829040083011) (lf 8191327237512327004198) (lf 58829040083011) (lf 58829040083011)) (lf 966766) (lf 8412670146501176623132)) (node (node (lf 10773348923200854310916) (lf 8855491123045232099428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48384216547348) (lf 972891875701358672) (lf 48384216547348) (lf 48384216547348)) (lf 774704900767711243) (lf 8634058105779951190060)) (node (node (lf 7449485359) (lf 7453232280287582666764) (lf 7449485359) (lf 7449485359)) (lf 7181492323) (lf 85766202163224) (lf 9150639001836842729524))) (node (node (node (lf 5435957261) (lf 119852807929920) (lf 5435957261) (lf 5435957261)) (node (lf 14161600707) (lf 104465416192032) (lf 14161600707) (lf 14161600707)) (lf 62129789796400) (lf 1053967664244621336)) (node (node (lf 119857237680274) (lf 9150621000632472748108) (lf 119857237680274) (lf 119857237680274)) (node (lf 44535388921869) (lf 999895881279586352) (lf 44535388921869) (lf 44535388921869)) (lf 3293453) (lf 9150620974244193681436)) (node (node (lf 127005875298467) (lf 693629111553441800) (lf 127005875298467) (lf 127005875298467)) (lf 48934106603593) (lf 1080958476085460999) (lf 8855274923874838855732)) (node (node (lf 12148170915) (lf 891789699013197836) (lf 12148170915) (lf 12148170915)) (lf 6980149284) (lf 94563771711512) (lf 900819986804178998))) (node (node (node (lf 12013723795) (lf 7822338331533634011208) (lf 12013723795) (lf 12013723795)) (node (lf 125358554284226) (lf 909835981346619424) (lf 125358554284226) (lf 125358554284226)) (lf 1859795) (lf 6715425576528734748700)) (node (node (lf 86321998758028) (lf 8634112170965712289876) (lf 86321998758028) (lf 86321998758028)) (node (lf 1958091) (lf 1071971072872398928) (lf 1958091) (lf 1958091)) (lf 3309863) (lf 8855256905078282829868)) (node (node (lf 101166882259080) (lf 891813890416492552) (lf 101166882259080) (lf 101166882259080)) (lf 14564360392) (lf 981886979388424203) (lf 8633977045384704884788)) (node (node (lf 99517749035156) (lf 999900282278887444) (lf 99517749035156) (lf 99517749035156)) (lf 9076870067985174806694) (lf 954863182198259736) (lf 1026920777310191670))))) (node (node (node (node (node (lf 548869) (lf 8634058111277509328950) (lf 548869) (lf 548869)) (node (lf 64874877435926) (lf 8191291198819703324692) (lf 64874877435926) (lf 64874877435926)) (lf 62129454243913) (lf 1080963973643681816)) (node (node (lf 1220629) (lf 9150503904843137646664) (lf 1220629) (lf 1220629)) (node (lf 12027664485213765386246) (lf 972891874627551264) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 991351) (lf 810733700605444124)) (node (node (lf 2080595991) (lf 9150666041026793046100) (lf 2080595991) (lf 2080595991)) (node (lf 1712209) (lf 130854232637544) (lf 1712209) (lf 1712209)) (lf 3211569) (lf 900814488306450476)) (node (node (lf 102815948431523) (lf 891817188951375880) (lf 102815948431523) (lf 102815948431523)) (lf 52232909840411) (lf 1080966172666970123) (lf 8043699249423435006004))) (node (node (node (lf 319495) (lf 954865381355978810) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 104463671820310) (lf 16711622839) (lf 16711622839)) (lf 129207851638955) (lf 109956934729752)) (node (node (lf 116560313417877) (lf 8486529204579442917448) (lf 116560313417877) (lf 116560313417877)) (node (lf 57730333745161) (lf 828759099599880230) (lf 57730333745161) (lf 57730333745161)) (lf 66528373178456) (lf 9150422815860589019164)) (node (node (lf 11476967587) (lf 8486529214475047567450) (lf 11476967587) (lf 11476967587)) (node (lf 6107586627) (lf 130854635290728) (lf 6107586627) (lf 6107586627)) (lf 3252619) (lf 954857684774584364)) (node (node (lf 24741830492172) (lf 828747003226963980) (lf 24741830492172) (lf 24741830492172)) (lf 6376071249) (lf 131948912230411) (lf 1116991671688151092))) (node (node (node (lf 81000834017446539126980612) (lf 954875276826345536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564858) (lf 972881983452151834) (lf 1564858) (lf 1564858)) (lf 132507192090855) (lf 119852807929880)) (node (node (lf 48929945329673) (lf 1026932871938097228) (lf 48929945329673) (lf 48929945329673)) (node (lf 14698520779) (lf 891817191233077290) (lf 14698520779) (lf 14698520779)) (lf 3162371) (lf 1026906483659030556)) (node (node (lf 125906229436579) (lf 9150666050922397696102) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564368533) (lf 1071978764487688286) (lf 14564368533) (lf 14564368533)) (lf 1035913683047514123) (lf 8855473077860397006892)) (node (node (lf 62126769446929) (lf 7453250294686092181516) (lf 62126769446929) (lf 62126769446929)) (lf 15772475619) (lf 1035913683047514136) (lf 9150422830154240180278))) (node (node (node (lf 5436088337) (lf 136347495612480) (lf 5436088337) (lf 5436088337)) (node (lf 14295834819) (lf 12752191520) (lf 14295834819) (lf 14295834819)) (lf 132507124760752) (lf 1117019159478976536)) (node (node (lf 18143888236557) (lf 1026937269984608340) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027432139) (lf 12752191592) (lf 14027432139) (lf 14027432139)) (lf 3195157) (lf 7822230229749414133804)) (node (node (lf 12416589991) (lf 909801896485847048) (lf 12416589991) (lf 12416589991)) (lf 5973401625) (lf 1026919677798285323) (lf 981883680853590068)) (node (node (lf 12550824099) (lf 7969669061156398088212) (lf 12550824099) (lf 12550824099)) (lf 61029942616103) (lf 1116987273641295896) (lf 918834385313693750)))) (node (node (node (node (lf 548883) (lf 8855464076158700388406) (lf 548883) (lf 548883)) (node (lf 135802505339063) (lf 972859988789952534) (lf 135802505339063) (lf 135802505339063)) (lf 66527500738633) (lf 1026922976333217816)) (node (node (lf 46732801155093) (lf 8855392028460266979400) (lf 46732801155093) (lf 46732801155093)) (node (lf 15503777987) (lf 118754235842592) (lf 15503777987) (lf 15503777987)) (lf 974951) (lf 8855247889082935050268)) (node (node (lf 4362346527) (lf 1080983764853276758) (lf 4362346527) (lf 4362346527)) (node (lf 7583965257) (lf 999907981678854214) (lf 7583965257) (lf 7583965257)) (lf 3260743) (lf 1035922479140831276)) (node (node (lf 102266125508770) (lf 7674737322161552801800) (lf 102266125508770) (lf 102266125508770)) (lf 50033282596890) (lf 126450682822667) (lf 954862082821095476))) (node (node (node (lf 79791760533807327459983364) (lf 8855464078357723643962) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3959832618) (lf 104463939665946) (lf 3959832618) (lf 3959832618)) (lf 129207784521898) (lf 1053952271081603096)) (node (node (lf 84023517546408279781031942) (lf 8634112164368642523208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 119310502125705) (lf 936849888703545382) (lf 119310502125705) (lf 119310502125705)) (lf 16712130777) (lf 1053928081825726492)) (node (node (lf 12013887651) (lf 8855473103149164445786) (lf 12013887651) (lf 12013887651)) (node (lf 14698569923) (lf 8191327255104513048646) (lf 14698569923) (lf 14698569923)) (lf 102258473893899) (lf 9150539918246993887276)) (node (node (lf 97318390243469) (lf 101164465258508) (lf 97318390243469) (lf 97318390243469)) (lf 6308954192) (lf 1053968763756265483) (lf 9150566944242804670516))) (node (node (node (lf 13691617421) (lf 1080976068271767616) (lf 13691617421) (lf 13691617421)) (node (lf 4362469408) (lf 8781587012478017601562) (lf 4362469408) (lf 4362469408)) (lf 131957436268774) (lf 131948912230424)) (node (node (lf 85231410240267290920763402) (lf 1117004865827684428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 129207314784459) (lf 936842187961401386) (lf 129207314784459) (lf 129207314784459)) (lf 3318163) (lf 1116978477548617756)) (node (node (lf 125906229502117) (lf 6493884492663606050824) (lf 125906229502117) (lf 125906229502117)) (lf 48934106488855) (lf 810742494416699403) (lf 819754092523339828)) (node (node (lf 1466419) (lf 7305703363693911605260) (lf 1466419) (lf 1466419)) (lf 15772442787) (lf 810742494416699416) (lf 100061330014262))) (node (node (node (lf 5570207763) (lf 1117012562409111616) (lf 5570207763) (lf 5570207763)) (node (lf 15369674947) (lf 122058139484192) (lf 15369674947) (lf 15369674947)) (lf 811091) (lf 6641602571436743295004)) (node (node (lf 17594132414476) (lf 1117009263874195540) (lf 17594132414476) (lf 17594132414476)) (node (lf 114362968260748) (lf 999907981276201030) (lf 114362968260748) (lf 114362968260748)) (lf 3277079) (lf 9150395803058917769260)) (node (node (lf 12416491657) (lf 74773770272776) (lf 12416491657) (lf 12416491657)) (lf 5973385241) (lf 100059853537291) (lf 1080962874132135988)) (node (node (lf 3557179412) (lf 104463537012756) (lf 3557179412) (lf 3557179412)) (lf 131407143526567) (lf 1035926877187244056) (lf 9150503894947532996662)))) (node (node (node (node (lf 1597603) (lf 9150620988537844842550) (lf 1597603) (lf 1597603)) (node (lf 7010591510958326464662) (lf 104465953898518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925227) (lf 5771886616)) (node (node (lf 99516339626131) (lf 1035937872303800392) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729796874311) (lf 7305676355290286866468) (lf 57729796874311) (lf 57729796874311)) (lf 7986798647) (lf 819740899860201500)) (node (node (lf 4362346525) (lf 1080989262411497558) (lf 4362346525) (lf 4362346525)) (node (lf 16174948553) (lf 111063425941578) (lf 16174948553) (lf 16174948553)) (lf 3342673) (lf 7527172396562072010796)) (node (node (lf 128655344099490) (lf 7969930263337716285448) (lf 128655344099490) (lf 128655344099490)) (lf 120410617757850) (lf 981896874993221643) (lf 8634031088580233429044))) (node (node (node (lf 1638537) (lf 9150620990736868098106) (lf 1638537) (lf 1638537)) (node (lf 105015911211163) (lf 7674611231267590848538) (lf 105015911211163) (lf 105015911211163)) (lf 7584211051) (lf 1026932871938015256)) (node (node (lf 18143619768341) (lf 9150639012831959007304) (lf 18143619768341) (lf 18143619768341)) (node (lf 119311039013001) (lf 1071957877524906022) (lf 119311039013001) (lf 119311039013001)) (lf 136905708208312) (lf 9150485866255372320796)) (node (node (lf 29140078338083) (lf 8634112179761805312100) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933972369429) (lf 8191291228506517274698) (lf 48933972369429) (lf 48933972369429)) (lf 131948911722507) (lf 1080958476085805100)) (node (node (lf 96768634421388) (lf 7969732107153134878732) (lf 96768634421388) (lf 96768634421388)) (lf 1859683) (lf 774704900767711256) (lf 8855473082258443518004))) (node (node (node (lf 9961448981879765155846) (lf 1035944469373550656) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1728707) (lf 91266444738592) (lf 1728707) (lf 1728707)) (lf 62129856716849) (lf 1080983764853276696)) (node (node (lf 120409073885339) (lf 9150566957436944203852) (lf 120409073885339) (lf 120409073885339)) (node (lf 129207314768067) (lf 1071961176730878000) (lf 129207314768067) (lf 129207314768067)) (lf 3260681) (lf 8634103132980131954716)) (node (node (lf 12282290339) (lf 855766401699463176) (lf 12282290339) (lf 12282290339)) (lf 4353854988144777773078) (lf 981879282806915083) (lf 8412535051706494795828)) (node (node (lf 3959873587) (lf 909831587729326092) (lf 3959873587) (lf 3959873587)) (lf 6980149346) (lf 900814488306286616) (lf 1053942375476887606))) (node (node (node (lf 12013707411) (lf 1117019159478976576) (lf 12013707411) (lf 12013707411)) (node (lf 15369674957) (lf 122058542137376) (lf 15369674957) (lf 15369674957)) (lf 2023651) (lf 8633850931400998748188)) (node (node (lf 86321998758028) (lf 8486529211176512684116) (lf 86321998758028) (lf 86321998758028)) (node (lf 1958097) (lf 972891881070067792) (lf 1958097) (lf 1958097)) (lf 3162407) (lf 819749695953223724)) (node (node (lf 96768164659336) (lf 6494019600652427411464) (lf 96768164659336) (lf 96768164659336)) (lf 8120901657) (lf 918836583665713163) (lf 900818887292551220)) (node (node (lf 101716973625493) (lf 104465953882132) (lf 101716973625493) (lf 101716973625493)) (lf 1071983720075411622) (lf 837769590141796376) (lf 8634031089679745056822)))) (node (node (node (node (lf 2483101701) (lf 1080966172667019322) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651826838) (lf 101165136936982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 60480320782378) (lf 131948912050200)) (node (node (lf 98966516703378) (lf 8412697192288196706376) (lf 98966516703378) (lf 98966516703378)) (node (lf 57729259986953) (lf 972878685588357156) (lf 57729259986953) (lf 57729259986953)) (lf 16577781943) (lf 9150404801462079504412)) (node (node (lf 2617548835) (lf 1117019159478976598) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 999917877283504216) (lf 5839167571) (lf 5839167571)) (lf 3342697) (lf 8412634126500250615852)) (node (node (lf 24741897609229) (lf 666609712812425228) (lf 24741897609229) (lf 24741897609229)) (lf 778327) (lf 1080980466318344203) (lf 1026919677798563892))) (node (node (node (lf 614411) (lf 109956934729792) (lf 614411) (lf 614411)) (node (lf 104466155389082) (lf 8191147086930162090010) (lf 104466155389082) (lf 104466155389082)) (lf 61030076833839) (lf 981901273039798296)) (node (node (lf 48930482233367) (lf 8486457149184428113996) (lf 48930482233367) (lf 48930482233367)) (node (lf 58829979623499) (lf 999890383721447462) (lf 58829979623499) (lf 58829979623499)) (lf 966750) (lf 8486457122796149047324)) (node (node (lf 11611185315) (lf 9150639028225121796196) (lf 11611185315) (lf 11611185315)) (node (lf 5704925204) (lf 8781623070961850581072) (lf 5704925204) (lf 5704925204)) (lf 837755296490422283) (lf 8855419034664868462636)) (node (node (lf 3154468903) (lf 747674510937079820) (lf 3154468903) (lf 3154468903)) (lf 15504023779) (lf 900805692213133336) (lf 9150666023434607001652))) (node (node (node (lf 2214731785) (lf 125351037157440) (lf 2214731785) (lf 2214731785)) (node (lf 15235342531) (lf 936845484885409824) (lf 15235342531) (lf 15235342531)) (lf 62129789599792) (lf 1080989262411497496)) (node (node (lf 981886983818403986) (lf 8855491109851092566092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5369339978) (lf 111063426596938) (lf 5369339978) (lf 5369339978)) (lf 3162383) (lf 9150638988642703196188)) (node (node (lf 126456052375714) (lf 693629116385280008) (lf 126456052375714) (lf 126456052375714)) (lf 66526426882133) (lf 1080958476085461003) (lf 900818886352961588)) (node (node (lf 12148170899) (lf 8781541968785162420236) (lf 12148170899) (lf 12148170899)) (lf 15369789605) (lf 981879282806915096) (lf 8043681236124437119030))) (node (node (node (lf 14161207443) (lf 918844280918343752) (lf 14161207443) (lf 14161207443)) (node (lf 125358554316994) (lf 936857579513495584) (lf 125358554316994) (lf 125358554316994)) (lf 1859763) (lf 810733699129049116)) (node (node (lf 10537304204) (lf 8855473099850629562452) (lf 10537304204) (lf 10537304204)) (node (lf 1827015) (lf 999917876880851032) (lf 1827015) (lf 1827015)) (lf 3326247) (lf 9150404810258172526636)) (node (node (lf 1400875) (lf 936849886690279432) (lf 1400875) (lf 1400875)) (lf 16644776148) (lf 1026922976333217803) (lf 8855337974269622157364)) (node (node (lf 101167217803412) (lf 101165002719252) (lf 101167217803412) (lf 101167217803412)) (lf 62129454243941) (lf 100061329932312) (lf 1035927976699150390))))) (node (node (node (node (node (lf 155659) (lf 8855419040162426601526) (lf 155659) (lf 155659)) (node (lf 531454995955236886) (lf 8191327227616722354196) (lf 531454995955236886) (lf 531454995955236886)) (lf 66527500755017) (lf 1116992771199516696)) (node (node (lf 29139004465171) (lf 954873077937373256) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736542807803314182) (lf 114356189265952) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8121147495) (lf 8412526031313100505116)) (node (node (lf 6375596059) (lf 1026940568519524438) (lf 6375596059) (lf 6375596059)) (node (lf 5436448841) (lf 909835989131280454) (lf 5436448841) (lf 5436448841)) (lf 3350935) (lf 94563771875372)) (node (node (lf 129204227498147) (lf 936853185225162760) (lf 129204227498147) (lf 129204227498147)) (lf 51683154083914) (lf 112155286831115) (lf 8633995059783214399540))) (node (node (node (lf 581639) (lf 9150539925943575281722) (lf 581639) (lf 581639)) (node (lf 16711622837) (lf 7969930271034297679894) (lf 16711622837) (lf 16711622837)) (lf 130857656139978) (lf 981894675969933336)) (node (node (lf 47832447000599) (lf 8634103157169387765832) (lf 47832447000599) (lf 47832447000599)) (node (lf 14027399367) (lf 104465954029606) (lf 14027399367) (lf 14027399367)) (lf 8121139304) (lf 85767678853148)) (node (node (lf 12013838499) (lf 8634103167064992415834) (lf 12013838499) (lf 12013838499)) (node (lf 14698586323) (lf 909835983359918150) (lf 14698586323) (lf 14698586323)) (lf 3187075) (lf 8412670155297269645356)) (node (node (lf 97318390292645) (lf 855768600991186956) (lf 97318390292645) (lf 97318390292645)) (lf 6376071201) (lf 1035947767908483083) (lf 8412697181293080428596))) (node (node (node (lf 112711552966797) (lf 112155958018112) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564854) (lf 891797395594592282) (lf 1564854) (lf 1564854)) (lf 16175194347) (lf 125351037157400)) (node (node (lf 48930482233353) (lf 1035940071327055948) (lf 48930482233353) (lf 48930482233353)) (node (lf 15772262603) (lf 972881984525893674) (lf 15772262603) (lf 15772262603)) (lf 3187075) (lf 1035913683047989276)) (node (node (lf 12148121765) (lf 9150666053121420951658) (lf 12148121765) (lf 12148121765)) (lf 118761551708308) (lf 1053928081825431563) (lf 9150620983040286703660)) (node (node (lf 11216124826914795126800) (lf 7969759128750899150860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504007363) (lf 1053928081825431576) (lf 900819985864589366))) (node (node (node (lf 1204243) (lf 1035947767908483136) (lf 1204243) (lf 1204243)) (node (lf 15369576643) (lf 108863999754272) (lf 15369576643) (lf 15369576643)) (lf 974947) (lf 1080992560946429976)) (node (node (lf 15944730714125) (lf 1035944469373567060) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082829) (lf 130854635896942) (lf 114912724082829) (lf 114912724082829)) (lf 3227925) (lf 810742496698466348)) (node (node (lf 12416508041) (lf 936823494652723208) (lf 12416508041) (lf 12416508041)) (lf 66526426882073) (lf 1080962874132037639) (lf 1026919677798383668)) (node (node (lf 12550824083) (lf 828747003763834900) (lf 12550824083) (lf 12550824083)) (lf 65427989127239) (lf 900818886352863256) (lf 8043699250522946633782)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611981338590085174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642841239) (lf 82470351667222) (lf 105015642841239) (lf 105015642841239)) (lf 66528037642313) (lf 1080966172666970136)) (node (node (lf 29139004465157) (lf 9150539933640156676168) (lf 29139004465157) (lf 29139004465157)) (node (lf 126457260597442) (lf 122052770775072) (lf 126457260597442) (lf 126457260597442)) (lf 974935) (lf 9150395794262824747036)) (node (node (lf 35736342732825) (lf 1117012562409111638) (lf 35736342732825) (lf 35736342732825)) (node (lf 12396716465226405969936) (lf 1071965575716913222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3162443) (lf 1053936877918748716)) (node (node (lf 128654404575394) (lf 7969885227341442498568) (lf 128654404575394) (lf 128654404575394)) (lf 122060489244874) (lf 128649974513675) (lf 8043735278220454035508))) (node (node (node (lf 9740205138888510980100) (lf 9150611983537613340730) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959832602) (lf 891797393312579610) (lf 3959832602) (lf 3959832602)) (lf 1071985919098699946) (lf 1080973869248479256)) (node (node (lf 1237138) (lf 8855473093253559795784) (lf 1237138) (lf 1237138)) (node (lf 14564335817) (lf 972878685722574886) (lf 14564335817) (lf 14564335817)) (lf 16712130745) (lf 1080949679992602652)) (node (node (lf 15235113123) (lf 9150621008329054142554) (lf 15235113123) (lf 15235113123)) (node (lf 14698569875) (lf 972886378143219782) (lf 14698569875) (lf 14698569875)) (lf 4295163915) (lf 981879282807259180)) (node (node (lf 96768634470564) (lf 104463000141836) (lf 96768634470564) (lf 96768634470564)) (lf 6308954144) (lf 1080990361923141643) (lf 8486529193584326639668))) (node (node (node (lf 112161730035853) (lf 1117004865827602496) (lf 112161730035853) (lf 112161730035853)) (node (lf 5033746499) (lf 972862188887408666) (lf 5033746499) (lf 5033746499)) (lf 1974385) (lf 136347495612440)) (node (node (lf 85232590831888008332066826) (lf 8486484170782192386124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14698504387) (lf 972878686393663536) (lf 14698504387) (lf 14698504387)) (lf 3178761) (lf 8486484144393913319452)) (node (node (lf 1026919682631049378) (lf 828743704423596040) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 52232641470487) (lf 837764092583575563) (lf 7527091336166825705524)) (node (node (lf 3691421747) (lf 7969786150348663422988) (lf 3691421747) (lf 3691421747)) (lf 8634112179769926238370) (lf 819749693805658136) (lf 981884780365217846))) (node (node (node (lf 1812127763) (lf 1035953265466703936) (lf 1812127763) (lf 1812127763)) (node (lf 14295867593) (lf 12348882976) (lf 14295867593) (lf 14295867593)) (lf 811059) (lf 6715389547731715719196)) (node (node (lf 15944663597068) (lf 8486484175180238897236) (lf 15944663597068) (lf 15944663597068)) (node (lf 1712331) (lf 108864000032838) (lf 1712331) (lf 1712331)) (lf 3244315) (lf 819749694476828716)) (node (node (lf 12416589961) (lf 6272631650169745866760) (lf 12416589961) (lf 12416589961)) (lf 66526426865689) (lf 100061329932299) (lf 1116991671687970868)) (node (node (lf 29140413874196) (lf 972858889278324756) (lf 29140413874196) (lf 29140413874196)) (lf 135805726941351) (lf 1053941275965161496) (lf 954863182332723254)))) (node (node (node (node (lf 13020446866) (lf 8855491097756464660534) (lf 13020446866) (lf 13020446866)) (node (lf 9076653869361651925158) (lf 936849887629803542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61030076604459) (lf 125351036977176)) (node (node (lf 117108525670547) (lf 1053952271081717832) (lf 117108525670547) (lf 117108525670547)) (node (lf 44535120453641) (lf 7969759141945038684196) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 8412535038512355262492)) (node (node (lf 4362346521) (lf 1117018059967332438) (lf 4362346521) (lf 4362346521)) (node (lf 132505178579145) (lf 972891881472720976) (lf 132505178579145) (lf 132505178579145)) (lf 3318163) (lf 900814489246040108)) (node (node (lf 1417261) (lf 936823496263729160) (lf 1417261) (lf 1417261)) (lf 1826911) (lf 1035940071326973963) (lf 8855392017465150701620))) (node (node (node (lf 106507) (lf 9150639005135377612858) (lf 106507) (lf 106507)) (node (lf 102816351084699) (lf 7969759136447480545306) (lf 102816351084699) (lf 102816351084699)) (lf 7584211047) (lf 1080976068271767576)) (node (node (lf 13745439023113) (lf 9150666034429723279432) (lf 13745439023113) (lf 13745439023113)) (node (lf 972891882211819656) (lf 972881984257458214) (lf 972891882211819656) (lf 972891882211819656)) (lf 7986864223) (lf 9150503880653881835548)) (node (node (lf 55528894275619) (lf 8855473108646722584676) (lf 55528894275619) (lf 55528894275619)) (node (lf 5906276434) (lf 972888577166475338) (lf 5906276434) (lf 5906276434)) (lf 136347495104519) (lf 1116987273641639980)) (node (node (lf 3288719403) (lf 828753600296828940) (lf 3288719403) (lf 3288719403)) (lf 6913040483) (lf 810733698323546136) (lf 9150620987438333214772))) (node (node (node (lf 1140957193) (lf 1080980466318344256) (lf 1140957193) (lf 1140957193)) (node (lf 1859779) (lf 104465013489696) (lf 1859779) (lf 1859779)) (lf 62129454063665) (lf 1117012562409111576)) (node (node (lf 120409073868947) (lf 9150611993433217990732) (lf 120409073868947) (lf 120409073868947)) (node (lf 1053962173263995074) (lf 7969930285327948841008) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3326217) (lf 9150611967044938924060)) (node (node (lf 15503515811) (lf 7969669054559328321544) (lf 15503515811) (lf 15503515811)) (lf 1777753) (lf 1026915279751708683) (lf 8633895980591412068404)) (node (node (lf 12282405043) (lf 1071961174314958860) (lf 12282405043) (lf 12282405043)) (lf 57181383442468) (lf 918828887084204056) (lf 1080963973643763766))) (node (node (node (lf 14161191059) (lf 1117021358502264896) (lf 14161191059) (lf 14161191059)) (node (lf 116561924391106) (lf 12751536160) (lf 116561924391106) (lf 116561924391106)) (lf 2023635) (lf 8855211860285916020764)) (node (node (lf 10537353364) (lf 8634103163766457532500) (lf 10537353364) (lf 10537353364)) (node (lf 1663175) (lf 999913478834339920) (lf 1663175) (lf 1663175)) (lf 3211559) (lf 8043600165833586163756)) (node (node (lf 101166211170440) (lf 855780695350837256) (lf 101166211170440) (lf 101166211170440)) (lf 66526426767385) (lf 954865381221548043) (lf 8043681235024925491252)) (node (node (lf 101167217918116) (lf 936849887495585812) (lf 101167217918116) (lf 101167217918116)) (lf 1108012517094375590) (lf 100059853537304) (lf 8855392018564662329398)))) (node (node (node (node (lf 1409392645) (lf 1116994970222854202) (lf 1409392645) (lf 1409392645)) (node (lf 9076653868811560468630) (lf 891817189890899990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 58830449360938) (lf 136347495432216)) (node (node (lf 116558702747794) (lf 8634058121173113978952) (lf 116558702747794) (lf 116558702747794)) (node (lf 57730333810761) (lf 972881984123240484) (lf 57730333810761) (lf 57730333810761)) (lf 136356019617974) (lf 837755298369716252)) (node (node (lf 2885984291) (lf 1080992560946430038) (lf 2885984291) (lf 2885984291)) (node (lf 6107603027) (lf 118760007336024) (lf 6107603027) (lf 6107603027)) (lf 3244399) (lf 8486421102795223040044)) (node (node (lf 26941055082509) (lf 828743704692031500) (lf 26941055082509) (lf 26941055082509)) (lf 778271) (lf 119852807929867) (lf 1035926877187522612))) (node (node (node (lf 1155085) (lf 981894675969933376) (lf 1155085) (lf 1155085)) (node (lf 102816283967642) (lf 909828290133966874) (lf 102816283967642) (lf 102816283967642)) (lf 7449960495) (lf 1026937269984591896)) (node (node (lf 48929945346057) (lf 8634031101774372962380) (lf 48929945346057) (lf 48929945346057)) (node (lf 12175256454401242972170) (lf 8781650069469870669862) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 901214) (lf 8634031075386093895708)) (node (node (lf 12148056227) (lf 9150666049822886068324) (lf 12148056227) (lf 12148056227)) (node (lf 5906276372) (lf 999913473465630800) (lf 5906276372) (lf 5906276372)) (lf 85766202163211) (lf 9150566939844758159404)) (node (node (lf 7449468971) (lf 8781397853597086302220) (lf 7449468971) (lf 7449468971)) (lf 15772459235) (lf 85767678558232) (lf 837769590544482358))) (node (node (node (lf 3288473609) (lf 126450683002944) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 972874282441244704) (lf 14161633475) (lf 14161633475)) (lf 62129386946608) (lf 1117018059967332376)) (node (node (lf 119859250946194) (lf 9150639015030982262860) (lf 119859250946194) (lf 119859250946194)) (node (lf 43985633099788) (lf 114361961480272) (lf 43985633099788) (lf 43985633099788)) (lf 3244303) (lf 9150666010240467468316)) (node (node (lf 11879637157) (lf 101164196823048) (lf 11879637157) (lf 11879637157)) (lf 48934106603545) (lf 98960341893131) (lf 918833285130879028)) (node (node (lf 12550856883) (lf 909804097522712588) (lf 12550856883) (lf 12550856883)) (lf 15369781412) (lf 1026915279751708696) (lf 8633977046484216512566))) (node (node (node (lf 12013756563) (lf 8043699260418551283784) (lf 12013756563) (lf 12013756563)) (node (lf 125358554317000) (lf 972886377069330464) (lf 125358554317000) (lf 125358554317000)) (lf 1728691) (lf 7379508363183486566428)) (node (node (lf 2214846491) (lf 9150621005030519259220) (lf 2214846491) (lf 2214846491)) (node (lf 1958087) (lf 118759604682840) (lf 1958087) (lf 1958087)) (lf 3195179) (lf 837764092986343468)) (node (node (lf 58827831877675) (lf 972878683709308936) (lf 58827831877675) (lf 58827831877675)) (lf 16644776136) (lf 1035930175722176523) (lf 9150485879449511854132)) (node (node (lf 1499191) (lf 972881983049498644) (lf 1499191) (lf 1499191)) (lf 66527500755045) (lf 1026920777309929496) (lf 1080963973643943990))))) (node (node (node (node (node (lf 286731) (lf 9150566945342316298294) (lf 286731) (lf 286731)) (node (lf 64874877337622) (lf 101165136347158) (lf 64874877337622) (lf 64874877337622)) (lf 66528037642341) (lf 102258876825624)) (node (node (lf 29139004497941) (lf 8043735289215570313288) (lf 29139004497941) (lf 29139004497941)) (node (lf 127007083520195) (lf 1071971067906097184) (lf 127007083520195) (lf 127007083520195)) (lf 8121147479) (lf 8486313007608072929308)) (node (node (lf 6375596055) (lf 1035947767908483158) (lf 6375596055) (lf 6375596055)) (node (lf 62127843418185) (lf 936857586895552582) (lf 62127843418185) (lf 62127843418185)) (lf 3162439) (lf 981879282807078956)) (node (node (lf 129205167038635) (lf 972881982244192264) (lf 129205167038635) (lf 129205167038635)) (lf 51683154083866) (lf 5771886603) (lf 8855355988668131672116))) (node (node (node (lf 1122313) (lf 1026922976333447226) (lf 1122313) (lf 1122313)) (node (lf 136351858475188) (lf 972859989864153110) (lf 136351858475188) (lf 136351858475188)) (lf 130857656139946) (lf 1026930672914726936)) (node (node (lf 84022336846697872777953286) (lf 8855464086054305038408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14564270279) (lf 891813892429758502) (lf 14564270279) (lf 14564270279)) (lf 8121139288) (lf 1026906483658850332)) (node (node (lf 15235063971) (lf 9150612001129799385178) (lf 15235063971) (lf 15235063971)) (node (lf 14295916739) (lf 7969930297422576746566) (lf 14295916739) (lf 14295916739)) (lf 3219847) (lf 8486457131592242069548)) (node (node (lf 97318390292621) (lf 7453178237092054122508) (lf 97318390292621) (lf 97318390292621)) (lf 6376005665) (lf 1080983764853276683) (lf 8634058110177997701172))) (node (node (node (lf 11544002701) (lf 1035940071326974016) (lf 11544002701) (lf 11544002701)) (node (lf 532528) (lf 8191291202118238208026) (lf 532528) (lf 532528)) (lf 16175194343) (lf 126450683002904)) (node (node (lf 1269787) (lf 1053954470104973388) (lf 1269787) (lf 1269787)) (node (lf 120410282221763) (lf 999903582290165802) (lf 120410282221763) (lf 120410282221763)) (lf 3252619) (lf 1053928081825906716)) (node (node (lf 15369347237) (lf 6051162634893771505672) (lf 15369347237) (lf 15369347237)) (lf 52232775721031) (lf 1080949679992307723) (lf 9150638997438796218412)) (node (node (lf 16174686381) (lf 8191120057635816423436) (lf 16174686381) (lf 16174686381)) (lf 15504007331) (lf 1080949679992307736) (lf 918834384642506806))) (node (node (node (lf 1543675923) (lf 1053962166686400576) (lf 1543675923) (lf 1543675923)) (node (lf 14295867587) (lf 114361557975072) (lf 14295867587) (lf 14295867587)) (lf 974931) (lf 1117021358502264856)) (node (node (lf 18143888187405) (lf 1053958868151484500) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980237) (lf 936857586492899398) (lf 13758980237) (lf 13758980237)) (lf 3162391) (lf 8043591158634331406380)) (node (node (lf 12416589989) (lf 972852292208558088) (lf 12416589989) (lf 12416589989)) (lf 5973385289) (lf 1080962874132037643) (lf 1035926877187342388)) (node (node (lf 1482805) (lf 855768601528057876) (lf 1482805) (lf 1482805)) (lf 57731273252903) (lf 98961818288152) (lf 8486421108292781178934)))) (node (node (node (node (lf 1335443) (lf 8634112154473037873206) (lf 1335443) (lf 1335443)) (node (lf 135802505322663) (lf 828753600967917590) (lf 135802505322663) (lf 135802505322663)) (lf 13282160193960349040712) (lf 1116994970222805016)) (node (node (lf 46732801187861) (lf 981894675970048072) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646665) (lf 130849266532384) (lf 1646665) (lf 1646665)) (lf 974903) (lf 819740898383806492)) (node (node (lf 2214830105) (lf 1035953265466703958) (lf 2214830105) (lf 2214830105)) (node (lf 14027432137) (lf 972888582937837642) (lf 14027432137) (lf 14027432137)) (lf 3195211) (lf 1080958476085624876)) (node (node (lf 128655344107691) (lf 891787499989942280) (lf 128655344107691) (lf 128655344107691)) (lf 122060489244826) (lf 131948912050187) (lf 8412670159695316156468))) (node (node (node (lf 9740205143286557491204) (lf 8634112156672061128762) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959767066) (lf 828753601236353050) (lf 3959767066) (lf 3959767066)) (lf 1957999) (lf 1117002666804314136)) (node (node (lf 12215050386) (lf 9150620998433449492552) (lf 12215050386) (lf 12215050386)) (node (lf 14027399305) (lf 999900283486847014) (lf 14027399305) (lf 14027399305)) (lf 136905775325369) (lf 1116978477548437532)) (node (node (lf 8338730055520019054755) (lf 8855491117547673960538) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981901281160872082) (lf 999907975907491910) (lf 981901281160872082) (lf 981901281160872082)) (lf 125351036649483) (lf 1035922479141011500)) (node (node (lf 96768634470540) (lf 999876089398689804) (lf 96768634470540) (lf 96768634470540)) (lf 6308888608) (lf 1117019159478976523) (lf 8634103146174271488052))) (node (node (node (lf 253963) (lf 116554004594752) (lf 253963) (lf 253963)) (node (lf 1630403) (lf 8781650062872800903194) (lf 1630403) (lf 1630403)) (lf 62129856913489) (lf 1026940568519524376)) (node (node (lf 102814874558611) (lf 8634058123372137234508) (lf 102814874558611) (lf 102814874558611)) (node (lf 15772246211) (lf 909831590145245232) (lf 15772246211) (lf 15772246211)) (lf 3211529) (lf 8634058096983858167836)) (node (node (lf 1368103) (lf 7969660047360073564168) (lf 1368103) (lf 1368103)) (lf 52232641372183) (lf 918828887084204043) (lf 7822239241346715402292)) (node (node (lf 3959857203) (lf 999900281742016524) (lf 3959857203) (lf 3959857203)) (lf 1876069) (lf 837764092583575576) (lf 1026920777310011446))) (node (node (node (lf 10134659219) (lf 1053967664244621376) (lf 10134659219) (lf 10134659219)) (node (lf 15369609417) (lf 114361960628256) (lf 15369609417) (lf 15369609417)) (lf 679987) (lf 774704902110019612)) (node (node (lf 17594132365324) (lf 8634058127770183745620) (lf 17594132365324) (lf 17594132365324)) (node (lf 1712327) (lf 1071965575314260038) (lf 1712327) (lf 1712327)) (lf 3277083) (lf 7527091331768779194412)) (node (node (lf 828759099600830600) (lf 6493992579054663139336) (lf 828759099600830600) (lf 828759099600830600)) (lf 8120901705) (lf 1080963973643681803) (lf 7527172400960118521908)) (node (node (lf 3557064724) (lf 828753600833699860) (lf 3557064724) (lf 3557064724)) (lf 1108016365720846534) (lf 1080962874132037656) (lf 8412670160794827784246)))) (node (node (node (node (lf 872488965) (lf 9150666024534118629430) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925142) (lf 972878684648833046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 60480320979018) (lf 126450682822680)) (node (node (lf 117110136283283) (lf 1080973869248593992) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333745223) (lf 7305703376888051138596) (lf 57730333745223) (lf 57730333745223)) (lf 16712130791) (lf 8633895967397272535068)) (node (node (lf 4362346513) (lf 1053968763756265558) (lf 4362346513) (lf 4362346513)) (node (lf 131955422757064) (lf 999913479236993104) (lf 131955422757064) (lf 131955422757064)) (lf 3211625) (lf 7822338316140471222316)) (node (node (lf 26941055131685) (lf 972852293282758664) (lf 26941055131685) (lf 26941055131685)) (lf 6376087639) (lf 1053954470104891403) (lf 9150539922645040398388))) (node (node (node (lf 221195) (lf 9150666026733141884986) (lf 221195) (lf 221195)) (node (lf 104466155454634) (lf 8191120065332397817882) (lf 104466155454634) (lf 104466155454634)) (lf 62129856897071) (lf 1117004865827602456)) (node (node (lf 48929945346069) (lf 8043735291414593568844) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663051) (lf 8191246172719034187814) (lf 1663051) (lf 1663051)) (lf 7919747166) (lf 954848888681562140)) (node (node (lf 55528894341157) (lf 9150621013826612281444) (lf 55528894341157) (lf 55528894341157)) (node (lf 48384216547348) (lf 8191327260602071187536) (lf 48384216547348) (lf 48384216547348)) (lf 136347495104523) (lf 8486484153190006341676)) (node (node (lf 3288719399) (lf 7305658327697637818380) (lf 3288719399) (lf 3288719399)) (lf 7181475939) (lf 819740897712504856) (lf 8855491096656953032756))) (node (node (node (lf 2214731789) (lf 1117009263874179136) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 999892582073188384) (lf 13624729795) (lf 13624729795)) (lf 62129789796432) (lf 1035953265466703896)) (node (node (lf 102265051635858) (lf 8855473095452583051340) (lf 102265051635858) (lf 102265051635858)) (node (lf 1679437) (lf 8191291214212866113584) (lf 1679437) (lf 1679437)) (lf 3244301) (lf 8634112140179386712092)) (node (node (lf 15503646887) (lf 675614717875765256) (lf 15503646887) (lf 15503646887)) (lf 5973401685) (lf 1035922479140667403) (lf 8855256909476329340980)) (node (node (lf 12550840499) (lf 7453376395475658784780) (lf 12550840499) (lf 12550840499)) (lf 6778798116) (lf 954857684640038936) (lf 1116992771199598646))) (node (node (node (lf 10403111059) (lf 1117024657037197376) (lf 10403111059) (lf 10403111059)) (node (lf 125358017413314) (lf 130854635290656) (lf 125358017413314) (lf 125358017413314)) (lf 2023603) (lf 9150359765465805717532)) (node (node (lf 10537353356) (lf 9150611997831264501844) (lf 10537353356) (lf 10537353356)) (node (lf 1827019) (lf 114361558171728) (lf 1827019) (lf 1827019)) (lf 3227943) (lf 8633895976193365557292)) (node (node (lf 101166882275464) (lf 104465953783816) (lf 101166882275464) (lf 101166882275464)) (lf 136903762026697) (lf 102260353220619) (lf 8486403092794760036404)) (node (node (lf 101167217918100) (lf 972878684514615316) (lf 101167217918100) (lf 101167217918100)) (lf 1108016365720617126) (lf 900819985864507416) (lf 9150539923744552026166)))) (node (node (node (node (lf 73735) (lf 7822320309438543102010) (lf 73735) (lf 73735)) (node (lf 12416639157) (lf 972881983183716374) (lf 12416639157) (lf 12416639157)) (lf 131407411962027) (lf 918844280247222296)) (node (node (lf 116560313360530) (lf 8855419050058031251528) (lf 116560313360530) (lf 116560313360530)) (node (lf 48933703852041) (lf 999903581887512612) (lf 48933703852041) (lf 48933703852041)) (lf 2039929) (lf 8043618171436002656284)) (node (node (lf 2886000675) (lf 1117021358502264918) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 1071975471321563224) (lf 6107619411) (lf 6107619411)) (lf 3285391) (lf 8855355984270085161004)) (node (node (lf 26391299309604) (lf 855765302456254476) (lf 26391299309604) (lf 26391299309604)) (lf 6376087639) (lf 125351037157387) (lf 1053941275965440052))) (node (node (node (lf 42334217805837) (lf 1035937872303685696) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819316918) (lf 972878684917268506) (lf 12819316918) (lf 12819316918)) (lf 7449927727) (lf 1080980466318344216)) (node (node (lf 18143619751945) (lf 9150539935839179931724) (lf 18143619751945) (lf 18143619751945)) (node (lf 12175328519691862294538) (lf 7305703380186586021930) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2040049) (lf 8855392004271011168284)) (node (node (lf 15369281699) (lf 8855491124144743727206) (lf 15369281699) (lf 15369281699)) (node (lf 14564368595) (lf 8781650092559614853200) (lf 14564368595) (lf 14564368595)) (lf 918820090991050763) (lf 8855464070661142249516)) (node (node (lf 1450033) (lf 828755799320117260) (lf 1450033) (lf 1450033)) (lf 15369789635) (lf 981870486713761816) (lf 837769592020877366))) (node (node (node (lf 5435957257) (lf 128649974693952) (lf 5435957257) (lf 5435957257)) (node (lf 15235375299) (lf 96764002959392) (lf 15235375299) (lf 15235375299)) (lf 16175194321) (lf 1053968763756265496)) (node (node (lf 1286173) (lf 9150666036628746534988) (lf 1286173) (lf 1286173)) (node (lf 5167988748) (lf 118760007991384) (lf 5167988748) (lf 5167988748)) (lf 3260687) (lf 6715425585324827770924)) (node (node (lf 12416508069) (lf 104462731706376) (lf 12416508069) (lf 12416508069)) (lf 5973401673) (lf 900818886352863239) (lf 954862082686713908)) (node (node (lf 12282388643) (lf 1071933684510949388) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 1035922479140667416) (lf 9150485880549023481910))) (node (node (node (lf 14161240211) (lf 8633995070778330677320) (lf 14161240211) (lf 14161240211)) (node (lf 1630279) (lf 999907975236206624) (lf 1630279) (lf 1630279)) (lf 135255098540210) (lf 7527082315773431414812)) (node (node (lf 2214846487) (lf 8855491114249139077204) (lf 2214846487) (lf 2214846487)) (node (lf 1958111) (lf 122058139566174) (lf 1958111) (lf 1958111)) (lf 3309867) (lf 837764094462738476)) (node (node (lf 90067113590792198824411146) (lf 999900281473581064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 136354006204616) (lf 1053944574500093963) (lf 7822338320538517733428)) (node (node (lf 30239925518358) (lf 104463537602580) (lf 30239925518358) (lf 30239925518358)) (lf 57731273498697) (lf 1035927976698888216) (lf 1116992771199778870))))))
set_option maxRecDepth 524288 in
private def p19606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c04b81f8988f0e641c24c45808a06ba621c265002931060a281fa987f0dbc2534c39872e30e261ec493077211c261dc1d3183d0c1e18384569873029450c4c3786120eaa4f2c407094926760a483dc81c727a44f280e3133930d624484a49867073428a4c31839a07aa28ac08703d5138628a84e0985f0edc1ea4c2d86d22faa5bfc08301f1125624a8b7e98570c6c1ae833698530aec20e49a5826213d24cfc99f134928ae18e839916b9267e4cf89eb01ca26b24d2c9a51455309e1cc8386984b0da45a849e7863a0cda4d2c9e701ce26924cfc0e101c6267a611cb99014d308621c8b92983f05f4115412b825604b423f4c1d8076136a60dc1a7009530560d2812303152f0620584071159229e200840507fa229a5cdc31d070d210620383d889af0edc1eb44698382091a103cbc1050507fe0ff8469040d0b6600b82d90081032e081806d0195017642084d680530174014417f80422e6a08ec11d033605fa606c3c517bb126c23f45af87c20a122d6c077015d16ae119818a8b4b00fc17045a1808a03ea2cac31b06ae0cda2c5c3b507a915f60a281f48aaf01c406b4543886612e2298c5570a8600dc01a853101d5155e01d80370aae2fbc2d245578b16306c2d6803500722f7401b80390afa034c60d85ad0aae00dc01d8035007230544d0818717f216aa2abc5a10b5e303401b80390aae03e4069857d845e15f22abcc1d0aae01142ca4c1d980a162a60ac03b007203c460a85ab18362fe42d64c1b8b4212fc2d74c158b4216bc25f8c1505960e4c1c88c1988f2305e17f8424982b16b42cac03b006a2f342ca4531821e14c2609c0450365304623683d6981f0c2c204845c981b12fc2d64c0b85ce30261288274980f0c941a24c05806a00e45ed414b829607e2601c0d301f12f862418be0980307341014bff84a609d25fec18704792fee1ca838e97f310cc20d4bf7877a10925fac2cb07192fce069838e97e30f0400a4bef87320e225f6c483094d2fae19b8467094d2fa608a83b088cb11941e945a18b422f9e2438361094d2f96192838c97c7121c2534be186aa129a5efc09903f12f762ab8bdb838206825ecc08f01d92f5e0a481f497ab061c2134bd3877a0f725e8c187046d08c60e78230979f00ec01a8bcd86120b725e5c037006a2f2608980ea978f0edc20e4bc5863a0e2a016c24d05360a145d3802c97870f0c2124bc1974e00aa0c0c197023a06025dfc3cb17692ef61c083a084b7096c12c847e977720ec13a4bb985d201225dbc1d503e92ebe1da83d6974b06f42634ba3848a077411e49dd813a028c03981f493af0844106847e89cb139426b498f93ae0f9c4ee44f3839e08aa0e2c1b707c611442798150836b04f400a4127824e05320c0c1b5038a0602420c4d1005120ee12a825308fd149e0e681e885b70c1c16d421b863a0cd2109c21308ee086a265c023099513160db84c48a4b00ec5d1452390762102290c0ff175d146e07f8ba4823f06ec08f4519853e263a016c01f005900a600f8028805f007c017402b803e00aa065c0370195010e01a8042830300e40c040cd806e0332142c02505090a0e01282828157008405540a9804202a2053c021014d0af601d82bc808300d402042bf80760afa272c52309c9136e29284da89871494261450d8a4a1432282c5050a35144e28285128a2b145429044f18a2a1462264c52709e10036264800c8987130c0064bb5879200525d9c06f015d2ec61cd872c975f019c05980a6975b004413d4bab839e11c226fc48d09710546011815080a7137c0294ba9863e2d725d3c5070999143e293850e9737014c5cd80a8898b01741f384c4974b007c05c80a89747105415f44c58536007c26244db89b6014a265c4cb02a100c600f8030974301bc0564b9f824606ba5cec26516c513fe18f8397070d05fe01c817e89b313fc28a84d889c31384029451f839e07aa284c48d0a070e6c25d44fd87fa1292116c1d3045913de0e7822c89eb073c0f444dd8a4613da268c52309a1071627e85030389047e01c8023023e2e740c084f50a4e13f2263c4dd00a5131602984db09ba131426384cd0a12147c0164b9d823e0542281c5270a0513a629184e8973713a429184dc8a3f000c14244e78a4a139a277c51f09dd141e29285068a2313bc28f85109733139c29284cc89c7149c27144f9876e105a265c4f900a6132c2704b9780ee03725cac48309712e4e24584b89723120c2524b8f821e0eb25c6c48309752e2e0df8246971304542ee4b8783aa07da5c2c48f09752e0e08a82489703044c1244b7f814a080a5bec07f00fa11fa5bdc2390476078c0c64b7988fe2dde007801107992dd6096818c96e7123c1004b7186360cd24c9c01104e9049609281230479263611e898b82460632280c50113260a4c4c64501931e265414b898a89e7071427985250a01263e14e8291131d13ae28f84ea96df075c0fa4127824a049c23f4b6d80ea0cba5b5c49709652da61cc83ae96cf01bc04e4b65855e00ca5b1c14300292d862448b5f86e6129a5aec2bb07092d6e094818a96b30aec1c54b5780ea01fc07a4b55890e0d942534b5380fe03625a8c489094d2d3e193832900292d36253846903d12d2e0e0845c9693074c1154b478252056a5a2c397063e0e1241dc36106de20ea420c86306be21020cfc1c1033d) (ReplayFast.packedGroup 6 0xadc67a8d4b0daa352435a4d4b9a9621c46a4884c9a97044c6a5808f01de353601e8d09035d352e3d887891a930b7c26b8131007a06c26a3c1c7026206b26a2c1831a7e303a6a1c13103d1350602481b29a7f0cb406a838e8f5f1ebc64487ac9a7b328c19d48e791ce34fc1b08d3c9a7f12342538d3d897e240269dc3571221165636d8595123d2fae0478bea9a7334e434487690f3e044c1ab8d369a732f1c3b2879b06ae34e2606c1dd181934e65e386850f36044c69bc39b0759334e1768cd29967034c1c78c8d065a09746594d35828e06b25d1c0d9174534ce18f84709a6307741224d2f8a121d82696c0d9047934ae0e381ae9a530b9423081ae9a4f04ec00a4d21893a11fa11ac235030601143eec7dd197b2d3c1a28251012a00523eec2510686005406780f8846b09cc66f84c103062d3c3ee823502f60adc69084ab181e079465e847e9a43060c1288d21002934962468d23873e12ea3eec7dd0982348c11a8183169e0bd425582f9181e079411c847f16ee33ec1224d238fba08d40c18251002a1304690c1e50472091468fc499044612ca68ec10f0761346e1cc8b8c99a70be428c46158c2a1a9a658c36f19370dcc31347dd858612fc3ee84bf150709b41be4a7d85f2118a3eec2f5056e09b417180330fba32c464d8cd314fa04542e2c1130b8929f65a28967150629f414a889499a72d1442f4c9b913a1944492840b193532c636d88751262044c1cc8a888fbb1f7461cc36f06e618aa3eec8b306be247a11ac183169e08d2367cc39068908d611a84c10586060c0bd8273097e1b3c3ee8c3980e2303e12880148fbb0adc5e380c7068a0d545f687dc914b0e6c48247dd97de249a367c4bf04da031c15b86cf124a2d1448846cf99a61b3c08987dd17de2274484840b07362a323eecbef12611b3e5f786ce846b08cc11a82c302f60adc25f826d05da03640388077068a0b9c25884ab042e11fc1d98273196210743ee88a51a3604c40d981bf181e30e2452c6d31272196404388a49a37346c61cc92f0cca247461c88149a3710241ec47dd913a18ac44a8c390fb9346601981769a2f01c404d4d1586c22d42689c08301d1344606382309a1f24c45a2891e99ff33fc3dc49238872248a686c399188e342e23384ba9a1306fc12548e386c2238a683c17b178d341667a89309a07071c0d94d01891e12e267fcbc70f6133f604f80f899f7055c1f94cf98022027a67bc31b1215324e649841c999f04b46674a038f1a280c3c94cf586d22fb2679c35b0d8d33c606380e899df0eec6734ced811e33ae08980ee99d30ed41fd83d29407313c3ca48a5914a249418583991405339667288fe99cf125c1f74ce5886a23e2456c433087222b247dc433087223ea671c39907362382654c36b195133861cf8b8499bf0be41888519838e118a151c2a30a3133762058b9099b70e645c24cd982260eb266bc31d188d33563d28b450f35334e5f78866984f0c746134cd18a0222c22cac08f0b2930b60478c2c999f048c1ee4ccd86b62f8a665c08f186133262848914998f0d6c5a84cc5811e0cda661c5090f3d33062358334997f04c40f74cbd8766107265dc357123d32e604781ee996f051c1ee4cb58256064a30ac10f0c2932ce0c1801481d3044c0744cb1883a1ebc3db877908120f4a2dac1150b6932be0948192995b044c43b4cab86ce0da41ab889899530d9c1ab8622994f023c19e4a0586c218e23c7c78f178e1e4a500c9ed14020e9c5024ca5866e328e23781ea99430d9c1b4877c993f0da41b585f0993b044c1d84c9b86e612a263bc3fd18ed000e02f8002989f10cc6274bc187fa2f0264cc0770159325e1fd858a8a4300842904b75883e2dd22bdcc8b0af532560b68462992711ac1c54c9181a60e42647c0d3191b0e3c23e823c991700dc01c823099130ee420e4b2981a6321a4cac47b07e922be0eb823891572cc44be440d8812100c20689368a0310d421988aa85470a8c28041a5847a06944c645198546265428c899685472ca415148a787f6102420388ae914722a445388a2990f0c941c74c8588fe20ec641c3c700293206094818c98ff0f241648424805300640144c7d86ae0d8442b4c7b8242056a63cc187035931de24284a48a23073423842bd857a14440664c7581fe01840bf4107820e029a02bc1c10495010600e805700812cb621a8b9296530a6414d829516712c9e533829514c90a8e151829f05422cb2151cb2705462ca2265c3bb07b90fde08b84ca87e70fdc23983f28083039c0204c73890612da638c2cb0849318608d8c6089cb04dc1ec404180821394048433986360ce2637c3b507a531b624684ba95d70a545754c6b81160cf2634c48b086a12da633c97d017625425a1c0b312a12cc659880b9017e2782598c9e9016a281a55ec0b914d52aee4bf8a19016a27e255bcb3115762adc1f08abc96632d0c59783e316612d0e1f383e9168531961dd83f498c7022c2ca400389a6142c14a8283000600aa630c1b70995317e23c847d025d31760ee82388157040c03680aa98b7097c23f4c5984ee09ec1a182b498af01ec05744e189c2110231ecc570c7a170404586b88c7b021c047863c98af17a434280890f1d31562ff83fd0bf9314e01f80ee98a30edc1e94c4f988e11ac20b44a38906128a626c46b07ad312e16282ea9893)) (q (ReplayFast.packedGroup 6 0xe3c2a480eb056e1bac3d8826d008619dc359813719a613e41ff842f0db2149c34d8157023b0bd41f94043808616543884043856e0c941c782d7018e08a427c8bc7037a2f240748083011a0d141aa8c9d09ae016409b811d09b2010a3d8c6eb01422ca40bf8325071e152407587b10b2a19da3d8c17f0a920adc5c0884d19661c42375c0a10a9221c459486d5064a0e3c063811301d2020c1a2891506aa34da075c0c7056e1bac34687b10eda33fc0898c5b01d52f7601f8bc88f3705541f94725881633ca2f4c40b026e1c0a2a4c0a1165234fc5f0809b180d106e089824b037e0bb423141bb8bd22d543cd417f8586028469f8b29056e106c392817f10e20edc20e817b1a8e135a0bfc2b717ba2e0434d86d50a922e141ce839b039a123c5b983b7178e11c40f58203049206ec03580b3022e05fa5eec325056e07745ee817b181a353467e4c0d83ba0c946064bdd978e322420e893707662f72392c41b0e4a02826a7c083180d344e24184a706aa344c603468798621a1c5a84725890634fc59484a706aa301c128808303de00540988183009206c2343c08306aa0d1220dc0a11652106c343876505ea0adc27c8bc7085e353c0bd824517e208da343c72505ea0adc27c8bc7085e10e40bd8245046e11dc23d83ef17021a1a392cb810d09106e20d81dd014234fc19282b7133630343b3441b83ba0284192838f018e2ca415b87250835303624d8c0d190611fa392c1dd16522f1c0bd8d4d0a121a0a20dc68502263534074817b0106106c1a283550e49358609b8c10814312fc0504d5f83ba126423f467385ea19ca6a8c25105a90e16122823681430e1405082b71aa223c45a288ea9aa3346c69c42c18582005412281e5046d34e65f683730c7534261b088e49a0f341c11b4d05863a335e18d890c870b12fc1c280a1056e335c6824c11982207a21c2c4bf0709334e33b8cf30da90e16050838505ea094417c82d506221d7415b8cf51a7130fe063817b04792f1621c848b096d12d61b3821a870b334c05082b71aa2357c18e8cf51a120edc27c8bc702f60e145e284b5018e30fc2384d5f85ea0adc67a873d1a1204dc27c842f087224b429383f302ae201a6a8ccd719ea1eaa622c1c71889352e0c682369a73266c66b892c9a13335c4934cf3826e30ba63ec1dd1a5930fe0e5823c97e311dc23d83ee974703645d1823a917b0c0c45e4b8b873612da45ec42f08c522e65f883dc8f5f2e2c2314727890630fa392c42f07620c0c68484628de3123c28146e183ba1af624d82188d7304c41ee4681893635422cac13709ad028616180a0890b124c27e42df826e2eba050c0a1191e121416f86810d7a0bd415b899b0d76165435c82ed0ce70be43ae4595856e1af44cd86bb05ea13e421783f3029e055c36b869085bf165424286730e5222f401f82b705bd19ce24280a105ea165415b867305da0be43ae86e1133622ec01f87af10a51b864cd87268ce712142ca82b705ea19cc4cd86e1196622e445d813709f207a421781cd07e6055c3f046e193361c9439384f9085e0fcc0a781570de21b5e0e68b728da710bc33fc303037e118a339c6e319661dfa242c0a1191e0bd42ca86e10cfe31f43398d390da60bb417c875d097e1b5c36d8485097e1b6c67984a69a7304dc69c84bf0db534e61eb846b19e60cd263ec0a1191e1b8417a82b718fa0bb417c875d097e33d467ec99b0db131f62ca80a1191e1b8467a8cfd056e34e463e84bf0da935162178d009a7312fc35a4cfd897e19da678c1370a4d19fe17a82b70cd61a2433f8c8d85da0be43ae899b0d0d19fe15b86890cfe1a1463ecbc705be316e0cd84d697b3097462d48f393361d12473c99b11b11d7626583f302ba118a370c6e101421654616875d011e12fc64680c717b200fc074884c8ebb023c25f8c8d19e21c42370c0a10b2a1b8425f87890dd6239c3b646e18dc20adc659875d06d2352a370c8f30dc1266e1dc8439082d23ce1b48113075a0e6c37248e7807e1ebe64680c717911e3e6a2804b0f5d02862ca8d4518fa02843c788e702f60adc5e3804b0d72034c07b47af81a633f23c7c0a10b2a351463e817b0f1e23cc640817b05ea0adc3d7478f856e16540bd8d4518fa02843c748f38e5222f46ae88f48f5f2f1c644841b11e61ba621783f2814316546a28c7d009632040bd82f5056e12fc0508cf50dd21b6c06980f9071e020c18c833a8dd32f1c20e841b0daa0ecc1dc842f01a624dc1fc8475071d02862ca84bf1a8a31f40bd82b71a72028443a8bc710e102862ca8d39097e351406f80a118fa05ec17a82b70dd21ebc3a388dd1aba24ea3d7c113056e05ec5e3808f009612fc4cd8741007e2352374ccff0dd22f1c20d841d0f5e10bc1d98ce69abb04dc6abc03f034534e62ca8d4518fa30b40bd80df056e34e26a2c00f03191ba63748785196700fc16f4c7d84a2333c00a4595897e32cc2ca8c7d0d6f1b0424184a706c21ada63ec5951a8a355c63e8d5d10ad31f66ae8483094e31f44274d5d9a9a072c0f48131035a356e0df8d598226092a6abcb810ebd337e66f81ec9aab071c0d64d53837e06b26a8c15707e916566a285951a6b071c69a4d4f88721d9a6a6c113047a031c6a68bc89a97044c1d6839b0f0135260478d3c99bf11bc19d45959966337c67a85950f71337e6a28cdf1966) (q (ReplayFast.packedGroup 6 0x2b563c18781063e2b52420c84106de0d7c3d148418efa0d843b947ab8f560d843cc47b3872e0eaa2f2c7b30bca0d8c3b947b386e20d7c2f341ed96f61ecc42082f503d921063c387a90f6e1dec15d88408f671e1c3d487b70f621eca5bdc39b07321e625accb3b17d92cfe3c387a90f4a1eda59dc37306c2179a56ac78515aa1e0a599c7a116aa17ba56ac4ff16b21e02539c8c90471249e2f183630e6923ce32a83631219239e1b9836106de188a46ec8c9002a236e067879a91b3012c07d48d791ae2c5c1d48a7291af0e941d18a6e91a70e9c56a48d194e22c541d38b1a9193078c0f280149143129c44fc489090e1f2a0acc15911030c9459480d310ff0bdc1c94159874205623d2c2bb1a191a260f183c108fd06f615d8c4e82b309c413981bd10fe056418b888104e21a243d2839b091a0d7c25b8433113d1e96138888f06e2190a344c7a504e222841d5839b0d1122861848305113d1a263d2826b05c200f407b80fb019e0d041a1890b08662cec225890d092e1a223d2c27104d609cc46988d110fa10cc18588c107360d7c59f8b3708960cfc1dd84970f4a1a22440c3991a1a0aec450884904e209cc440835f04e62322450c399178a09c413983ab114210cc18584b7091a21ea450c27311be235c464848d063e12dc1a8842f04fe33ba0acc4bf02b2234c450886b060a1954452c37117d105661cc8d0d178a0aec46c8159170a1faa43fc1bd04e209cc452887f125e233c44e8309118f2424458c39b06be0eaa43fc271073221fc45882e1007a03dc07d80c70106328c1c348b186120c14458487f84e209cc46d887f06160eac1af88c6914b12fc46e893110ea22cc1cc8305075e045433341bd84e209cc0de88a517ce2fb41b7888e914b343415d8bed06c20dbc43d41bd890606f2424c4330979211e1b9864290830c14599483f8936055c1dd83f0900f0e6c42c47b18576266a3d2c1e508fd1e3e0418cbe82b307741dd849b08fe2d3c0ac877787ea0bf41f84769925620044838433091e2e2a0f6c2f919dd068e0f681a3007a2dfa39ec03f19d51c360e08d588db70e6c1d546c7886a116e0e0845a8d67323c161878e8d3723bc27c88f88d1300540f18c848ce70e6c5c74549891610d45c544f9873231a21c5c1371081010e021838b1aa1010e02180a1071612fc15b8d0f17da09b461c438b897e0284192838f018e2ca4021838b0f721da468986888717010c0508b2905860c941c780c7071613e436d887501d2021c33344f99a7e2ca45f6836104a200540248183035e06fc3638d5910bd0e2e050804316520c941c780c705860e2c46e86db10ea2f743a3438b8142010c1928b29071e031c1618bed06aa0d8460380830d8e03a40768849007e1c320decc39094d010e25f8042831b0e644524043808635440c681bd00861eac15b8b450f4506f60de838b008a3034050438b837a02840c68043056e1a6c23e8b4f09f20e2c1228d0687170be423e831905ea0adc359838b187e2f1a27cc04305f20c440c682f509f219cc35986ea89f302840c682b704e613e21c5c38b0a911a6e34d82730dd60edc39e83d7026e336c37d473d900e33c439e46eb924e336c406469b856e07743d88273058213e41db889b11e515264cd892c89f3266c49b42c189360f1c23f41bd8142063402181bd0a920adc5e3817b17920adc5e3817b09f2135c09b88f30d360b02367c24516f513e615b84f9085e0bd426b813719f623ca0dec0a1031a010c15b8273124e2d1448a418d85f20bb428c8043037a0b540088013014206345d18be1197906f602186cf001e06f40c18c45174506f602186cf05f2078c05081bd05ea0adc3d2826d13361bac66e87768f4b120c13987a50fbb0e6425d46eb8dd632041f946b388f211d435946cf8142152405081bd00861b3c13987b10fba0adc5e3817b05811f7668d87a48f6307743cd80cf181d1e6e0c6823c8d9f02840de8043056e09cc66a8bc702f60b0415b80a1037a010c1398cd5178e05ec367832918f91b3e0ee8bed06aa1b3c11e41bd808606f46a84725860a0eaa11ac46f188d06f63d880a1037a239c11a884705ea0b9c13687dd05f231dc3cd870b0e4a20fa606c7dd03063112473c0a10a92239a5e4c47d065234b2473c3b7108e19bc44dc13707ad211e15b84f9085e0b8c3d7441d883a08ea11ac23518891ec6050827304da32c45f64549846a1522375c3c70d3608dc23a82450d6705641fc469b801e078c64282370bd3126c12241bd80860adc06f81bd076e17a416a8011174610760bd841c8bd302840de83b7056e107427c817b085e17a469485188bd30edc5c0826d07a617a41eb41bd808606f46a8454985ce34aa26cc47b046d06f605082b704e609b4393889b168a22420bfc25104ed010e0508325071e031c69f8b29008606f42a4817f05ea0adc17682f90eba239c47984d917ba33f22a4c0a104e6010a26cc99b10e5106e1e0813f07b906f602180a104e6010c0de80a11a7e106c12884d917d9106e0508b2905ea0adc64641bd81420c9469f838f05ea010c06382b7083606f417682f90eba2f84603808301da266c423803f0e1506f65f08c0704a2020c0768015007a05040de441b85f2106a26cc355180e020c00a81ef07821ae20dec183036105fe128801501d70f040a083dc80870284594817f064a) (ReplayFast.packedGroup 6 0xd8442346f5813207e419786f5027a06d45a7834504c60df2383c2dd0e0e2fb22f6c5ed07210b76197850905ba2e0c32647718a121ffa3b4c13109ad1d8e1cd890c8e770e6432a4459985e11640cb84f88e7305ec398c42f08311cb60638c088e0f0dcc50246c784421b1a37ac00f11b51b9e1ca84ba8d9f0aec5e346438a122e0c32146c7813207da233c467070d1ace1b183aa8ca30dac635463b873212f231cc08b03dd12be11284b2865f0cbc06384bf095e18e431d86510e6613fc39d46518c62194427f88490e61194631885db0d361cb231dc70509fe1c1a31cc32f018e12bc25f863b0c721a24328865312161a6e08a836307591a261cc839b121518e634486390ca3342c1c346398382316c32186390ca11a260e08c5b0c4118ee25f863b06821a2427f838710be119c650468990b218e4433463b90c213fc4344639891a3282318c3991761068e09b81a28c430e641cd864286830e64403432f865e0774367432f8f3608f4096832f1abe33aa197c0f5095e1e6c009800f06820cba2f6c2b7178d12be2f2847d064a12ba2f2c0d310fe2fca257c0d3131a12bc5b7822119d513e61db8418895f20543cd436786ae2dc20a1c08b186104fe31c888506c61882092c367024a034c0a1813e87ef0c243c04367824a034c0eb8ad485bb1424431421b874e0b72099c1c118b50496646812504de0d9c0998143120224c465d821a8267049409983f7095e1e9a1fbc4bf028604cc27c87850f261edc18485ed0f3e0dac3d94367824a09bc1b388f1026613e43c183f7097e1ea21fbc43306121b9c22d876286cf049413788f10266050c27c83f7097e0d9a1fbc31d07ee07742f284bf167d17961cc8b5d19461d3227cc1d709f112be46e8a2b095e0f7227cc22517ad12be0678b9c87ef2dfc6134125824a23c21b3c77f0f1a1e4c15d8a02824b0d9c25f826907ee04cc0a181250dc61e4c3b88795095e1d7a092c367097e09a41fb8133024a1e9c37387a90eea1d8c257c30b0866116a092cc7d02490fde2f281d7047a033c5b188b886cf050c1fb8367116e21e442183990c7212bc318436787ee13e443e836716e2230227cc3f7096a20e41cc8ca90c3e12be08a83ac87ef050c1fb84af09f20c1431c8ce3075518e61af83710c7113e644482bb189e12fc44544af82860b5c09984af03ae23fc0638c2707ef050c27c83f710a113e627c8625107a0dac08a83ad0a030e6c44744f9828604cc257830506ce231c0eb833506320c6c46e847f092e308448344af895e13e43c982bb097e280a27cc4b50f4a1de2257c78d0eea0d9c5b887988267079c099443d801e027a1fbc8870c760e7618288a48267050c09980d3027f1acc09f8ceb08fa21fa09fc0d3027e050c5e48cd71abd04ce0a184f9073a0fdc1ef83bb0a0212bc21e813308661a2468087cc8d13340437a87390fc904ce402873b0b4e21a40e681330a4d10f634d86c687ef0e7427c813f07ee10f43448c210ed11cde2198d008d1334341cc82bb178a2e143f3443d82861a24063843d119a2194610892b0e6e10cc39cc30908b510f66868399184e0aec5e288ba87ef0fdc13488c90bca0e121fbc4f9027e09bc0ee8ad5018e050c1fb843d11ba0f746af81310632337c19a808b06ce189221ecc2111d90fde1cc88dd070e0c646af439d897e04fa099cd01170a2dcc1248133087a0e741fb46c79a1a309c1cc82bb170a1f8227cc13f028613e428083bb10061a6e0638cd28a0304fc1dd81431abe12bc34480cf197e0eec6af814317fd12be1dd84ae89f312fc0a187390a021a6c36384f9018e2f2466a450182860494063826f0a011ce625f8143113a1a24063869b0d8f309c467892f1252219c39c83090d8d227613781dd15aa031c0a185018d36309c497892910ce227439c84030a01200e4778c2710061bc448448ef91de336c3f94ceb848a08e25d1c48b112514060e08b4b08b20c2c2804815801e2e8a27cc803102a13e44074cd7865a2e8a66ac6b90a4d1a260ee84990f36004c3444cd395aa0f740e58d42997f09941974cab856e0b72651c433091e12da650c433096d327628489209813020c07a413f91e2034c51588f1027e3022359c0d30d660e42604c14301a630245ff839294572b540f181e5188523c609f8c8d1456050c4788c9d06ae243264eccd7066930360aa83f49457303464e8cbb06ae28ac4654c9d843630360a18c0c991b346c67a8c8c90cb308443248cd98422332646c1431a7131f60638c2698b704541254c47811618ba47fc8ff0f35303648087a5117d2fa6219845691ff004c13a48dd87820efc46e44af84d212ba092cbc907ba09a409288dc895f12bc1ee469b8d3623fa5eec1cd091208025e4c47b07821e6a5d1c09f01e92e3e4808c2111f92e2e5c5877d06ce1e5a5c5cca106de1dc259ccb3915160e9c5a04689801e0cbc3444b37919208da392ccab11ce19041b188ea8bcb333c46e413f84d223740078269027e22e2257c13f11b907b6475835f111905660568212828709cc0a1809911b1050e1398271028612fc18b888104d605641d081ed16f61dbc2f28b37067e237434484af15e9050e135872503ae02640fc814311b91c9644087248edf0c24185876e8e4b09ac464815904e209cc3928b7f818e2b563cd8ccf04791c964208b7b15aa1c943bc87a50ee9)))) (q (q (ReplayFast.packedGroup 6 0x1bba38bc4bf0e3e1c64486871706ee2dac38e83fb04e21c6a486c39b091a1c7c1ab8624907b08940a4883c8bab0d942ea48ff81322e1a461c87f071d1b1e0ea86c69183055c24d889d87860fc243cc17b09e51f86169838c8c632d1c0b846258756113c25b45e9826206ca28dc3e907c62bb2141c24d050514560c7818b025a1092262c3bd084d0f061e18bd486a7077410c432180ce0c841a9436f94322af44bf42bd856e109210ec0c909fd083e23d84730431081e0e9820080072f540c384d8800302e4001829509d6146c0058001040d082e4c9809c83db051c2654105839e1452065c3bb133901fe03f80ab82920f0203fc7e100fe01140a38d0280ff1f8413987e10156106c134801500fe11e41de83bb07b6032c486819108e611ec00a837f0e4a0a340f6820f07421c94032837f05ae037c1058ae915f62bc451f824d0706041415e420b8416090c1d0872506fe08740b1836f05d223043188b1a86df0e8439288d0841f302c07b41ed88e611ec03b8071041e07b4114c243042d083e121821c83db059418880c70546222431184ff0c4901fe03f87e1083609a400a832d01970344161839280ff0f7409880ab03da02ac1bf889d083601fc3f08269002a032c105c06f01e9032e3f08269051a02ac065807f06fe21e4403820b16da03d2105c3a106fe08a4019847f041e082c5568afd142e2bec574897d07ce0d3c14d889284530f741bf822911862b7c0b5815f04520e841bf8b1d098a2c6a03fc3dd026202ac03f81ed971607b427a836e80ff02ac20d80cb0fc209a400a807100fe01f403b837f0bd222764968879844e1ece1208ade8bd3031c1ee8d210bd2090c11484ec8bd310bc01988890c4231cc44e44ed8622118a114c1671251032e20d80ab10f21c940c58427085e2fb43d940ab8fc2106c050826901560b2c394832d002902ae05087e104d209cc1bf83bd0452106c06f88e3002a033c07a806f00e61c941d085e9051a12740fe820b142e28fc5748afb01960d3c27684e901551f8620d88ff028e34d41ee847b08e60efc1de8bbb10ca1f82496c49b02ae1dda47fc41b11fe09ac3db88ff06862362495c163043924a6109815d07ba244623d8473042d24360ad8227121700cc0ba470789061c1a484c3ed08fd0fd624d83f4920b239c5f648ff809623c2432c865002923c607d80f700e2027a477c1e101b923b61888c4a91c700540678a7291c30c1436d48dd983e247a46dcb3112ba2d0c4a648d38886109a43cc3bd0996110c43c8427119f2d6c08e48cd81ba03da463c0cf012603e2461c25105aa0c4453e48c191822b044e6819b153123064608197033a2712460c9b303322a5245dc2f107211e1e0688786916f234c52e48b382460642452c1d703ed227630786670be2178c0be823088b3243422c891e86df0da41b74889911227b44a780b913c5223e1de888b888a109a444c88912aa02fc5054889816602d44b34887815a08623b1c3990ec51c1e246870690fb123c6004879877a10ac091883890d72c9c4ae4867865a034443f838f01a20052432c095019e03d2428c49b100e11fa424c39b1051207e41c819086df0dbc40f4847843201ee03d847e90870a4c1508978907b0f7423d81f49073062c21543c187ba11ec1df83c103f220d60498014902b07640ed80148fcf09ac3f3480783be078400a44c5961e261c5688ab514861314584480585fe0bc423144c58076041426247e781321f9a401c325072603c460347f395ba0ea453147e7989207e40ec80148fcb20d421c88328fc3333c0c947b987ce2ae23aac3590ea91ede5a78015012a0d123d9c4bd17260e6449647ab808a0baa09fcca9027d1e9e1cc886a8f4b12643d2407380e601d423f42dd89060b723d2c1e104291e7e1de8cb68f0f0cb41c7477b8f0e0c143bd4799830e0ef43c9c42b05f2109a3aac75510ad0d661ac835b06b20db4309461185f60ad21acc84f06ca18420f6c1ed06d60d623aac86306ba18721acc62f06b21932394c0d307251c1e245891a8deb093c14645ed87fe250a22cc2bb119510c618e8cf687f306d40fa432f96e2247a16ec48d091e1ffa092c3fb08621162050c0a1065e049416e893b07f20d8448841e386c2078a16ec70711020b74050812517ce24143d28bed11860dbc136889083c70dcc32241cb86d2238a050c0a103ca078c19785ed0e52072c37a8c3904c6232237ac667002a0dc413188b2839702842f687550f2607740e581e9026e1bd23c9c7550bda0cbc6b087468eab17b405081d7065e1d543dc47298bda02840ee81d705ba0fe41b487930fe633c4394475583ba2d443aa45ed8f320b741db80a103ba17b23ccc0a103ae2d6416e45ed91361bdc2f641a383462fb23c6c3c519051e161e38c0c8f07034c11c477f82620f5a050c2dd1a36028237bc37306c217621c3c1e9018e11bc1c346f596a21bda2f6cbe316a21bca1fccbed05b9068e1b08c9f0f150286050888105ba1dd45f640a185ba120c2f680a1094e0d841b488e081430b7437a80d30bca08f423a847902f632040508bed06c20da439140a1826e034c24181a3097611b41ca839b07aa12e41c883fd080e10bc05082f507f224622f6c2dd0dea0cbc2f687ab17d917b616e86f501a608f40bd8b8d072a17b466146f58dea1c1e16e8cf50e0d1de65a783448eeb) (ReplayFast.packedGroup 6 0x1f7e67e87df091e140c44c4cff85a6109267ec5f7143a2d42193c099064d33ee02280f699bf2e4467d840719bd33ee3138b5511210c9e193834499ef287c4c380b914e133ce0528a1a8bef17dc5aa87d8805b017c0164c9b980e0d1419480dd01f122a664d88a899c702644524cdf97ce225a66bc24f0a09317e0aa8c5e99ab326407a4cd38b5a03d265fc09912e52e8e5d181f8997701140d8446588ca129259fc267167d2eee37780d5059608cc5dd44d9830e13645a147e199221f8400a4b3f84ee1bbc06a8b3e996b04f40da83c9193d31ae17a8bc2943b31ac50e4bf3991e2fcc0c18c90995f061c179842880f701ec0564cad81322f7c23e8344995304c45e94ca382922f4a510cca314411e0e0eb878296a7328c50f4b3d830e2ff4698823a96270c945a9412b825610aa564cb23162610545644a8d951a0ea459e40f381e6028406e49a7806a00ec4d341af884a06ba455c9e11155328e651834f06922c22651cb0b06962c6a650c28717e106be65781ae993f11fc648c32d0656005252dc47914b5294e5478a8107d2294a646cb4305f22f5255cc1bf1571320e1e58185084d020606a832d010131f60218be498f731ec54283a3167131ee1d28b388a372c0c28d8ab0885b0f24169842c8bdf1e542e3808f0bdd31ce12088c919d531ae47383630c5d2a1e01c8035138129860c384c4864f11f41938329036a2f7a50ec8e70c9a0dc444c4347868e0d2450e4047808e0baa501c48b0fb91e5e064822c8be303ac6214405880a2bf2044c5f11406022404387968be319042e4808f0be1296e040878c940b281433447658eca296c2288a868ecb11542278a608d0b1a14089876498cf27cc53180b31425315e30d81130b8d312e65686dc81c303841244bfb818e2fea52ec079015d24a623b847d19690d4603e80da863f0c7c1cf835090cf0b1c52e4055801e219a00bc055002d1c6601a8718908f078442348f3892e0fc23bac77511e50b060ef82c08baf175c0bb4103820624a261cc011015d30be12882e704ed1036239847b08191aae04a878c8b8b171408781150d5517162e2861888af10d422b4c2783a6125260ecc5717660d125a5c409169530361768be4840f0ffc637411f840e047c5a44c0b8112314a4a1cc0b128610e44a24c0b886610d44a04949929225da604c3c3078e064a600c26f00fd2ffe16589ab065a02725f1c343174d1fce3f98ade825f06240974bb794a2283c05c8970844308845db4b8d971a2fb45ebc3a5049111b623683d497932cc423c86ee97830adc5f24bbb977e10aa5d8c2b104f92e9e67c82789747003c04e4935844a15f2451c07101b117b61108b86881b096c1464405914610342f6840b080a24d22f6c40d127a0f3c20685ec924b004c0c5425f84be0b52491c92312492e7624c84b29717110c1e04b7f902a07e256cc14512cd1e563ca808901161a2a3cac6bf010e1e52390c74906121c824f0c37313c12b5e1b48d08940b1b7404387ba93c30d8c1b588ea92a328544fa80b512f525364a68b3d08a22b5a4a6c44f08a62b62477c39b120d22ae502864106ae1932061c1dd11dd02de45580b713c2030c4a840b7817a02dc4a64a0586d22812496cc9906fa126410b48d197ee234421245cb925a172a0a5c1db0126052a5b6c1cd1a862f4a5b1c20306922e125acc2ad06891da63b481b29687061c2154b3f802a0f2c0c48b31859610aa10ac47b08e60852453c0a311b5131e03084c685cb0b9402548a391462f0445388b4964f112c578c2f908552b561628bc29583075c0fc40ed806e03b2090c1210dc5131e0dc84c68b5f0a6c2d74a3f82023072269c4d3006124261f58908940f0f0c21083f080f701e403d46e390760052338c4bf06f919ae04e8b8681cb071c51f40e381ca038a2ebcc7b02f1172e534895d017a281a2d9c5b30b9619c4045866a8b97021c04486e28b67175c2d9808f0b95033608184eb09de02a41cb80cc913b110c44e4abd838e2ae60988c7881af01f406b4a99891a2e8a54ac15702ed2656086824892e7087c5c3496f885e2e524b6c37317d9252e10f81d517ad252653180b91425251e4a4896d128e065c4a5496d8332066c4b7450588ee265227dc50509f525264a4896d033a25ca53ec03302e52976008832b1487035c1c94a3f828a06b2515c409060d07460e8808503d511b623681e894532e9c1414a1986da179a0dbc11b036e0542505c5f1026e1972501c6c101161a324f6c7a3011619323dac66301161ed24f1c3c3084d27360bd8d529367086442380ac9357155c1c949a3830608f24d0c28f11cd26761658c90929f089c0b8492f80262cda469c3c311a503964a780e5125d264e0388075071d259e10f8bb692ab110c5e1494f81ce24ba498c91b0cc60d7447e44678732119c25b492f935603844d140e581ca28a2496cc67018a02e450b492980da02a2486c06d019904ae095818a91af0e0406c48d184aa09da38fc01101351c761268284802f005c015471b856e0e3238cc039006e268238bc01104ed1aa62e181150d511c4e46b88d0840b0e6c011c023022a044c2de40238c26043c35240218042008c10246ef85960e4a2eac6ef0e4217545f187188bab1c6437785d50e411bbe38c87130de21bba389c223097e1c5c38c871f0e26102438d84030e3a0eec1cd8b85125a)) (q (ReplayFast.packedGroup 6 0x189a32bc4030cad23be326810f0d9521be18288de905f2bac57a482796ce07da407c65f101e029448b47f59a7623d21abc7f506ae2cb448b47f5965a23e23f7c50912391f9e4ee81fa8fa733041e947cf86163472070c4f701c2147a2f8c5f100fd1d36471874d002903a666c8bfb01d11a7e00981c71a4e1a7a3e4c32510fe321a3e3c17b16911e565e585468ebf02bc46d474d819e31ca37fcc0f0f551bb649c8b2d126518fe413809c8297052c53e45ef8bde1e5431f414b8a4a052c2f845b5822616d236fc1490fcd1ab648b865f184e20ba343c1150d59185634381130c291a9e1608c548d2f127c67e431f891a0c7a000c05b0001015600880548d2700dc4d34691841a2972066c48d16c501b603680cc8d1f2ecc66946878d4e04542e041b1832606c233cc193197519be2ab8d2c8cdb20ec13d4487890e12a232cc13d03e61de2327cd13036a07ea2fec1571a1d17de6848b6e890f30d41b441e39722003616081e3001a0d961b48bec801b17dc160800d080e078c3fc848706ca129a0f1c489094e00340f185fd0bef09c42fb400d801a0b0432741ab8356012a327c64f0ca725b4301464f8912003469446338f2e194a2efc5df169d0da61b483610fd917f624f88ab16a10d963fc83650bf9078e20381e28c170d843fe460788ea1e145a745df8306317a2e7ca13017a25da2d9c2c10fea101c3f7452f893a01ca006c00d038e14bc4b784628a5f0c4c2fb44a1838e1282292c26f0e4d12860a28d40892b0ff4322400d8bee358c00641bb873223ba006c4950a5e00342fb80a117da0d5413684a10a4a16cc0dd8d368a4b026429245b387fa16cc1b985de8b6733c42f5452f801a072c5f644958bee35641388bed001a1284160852f07fa125421c8d008a5f14541b986168a2b353412441bb86e606ec61e865889430b041b98c5483972b5c1fe81ca8103079404044959ada2f5c437400d801a35645f68355064e17dc6ac8bed001a09c4050835509420b0459d84950a3e13d40418c07068a0c645d583d10a291256305851719e207342e784950dfd14960258c9a8a2f0d843df450f813207dc18dc263102907ae0f585f483430c6c09e81a089e3127c455431b902a07d20d0c835023720540fb400d801a032c18d849f03420b045f688ab081e2e141238d01072a046c0df842f181a118a207c96d0b6d0c6e0d082c10d1e2d842dc41a19702003416085f7034207a41ad8489094e0d541ac826d170a12e41ca842f0682301c6068be5192a098c17a8c5883432e042fb82c1063606841ad8489170a12e41ca842f08c630341a0435b92da17d20d0c31b037e068424484a706b6058c5c284b9072a10bc1f982f517ca0d021adc241170a0e94531431b863612241ac84a6863733d43e442b982fa29520f5c6190ba230ec30341a18dda1ef43e9817d034200fc13687c683d309140eb8b6f131608da08dcb610c4102160ec8ba2801b0b042fb800d04de132c098828f07be11341e7840f0a2e143c0428cc30236122413884a706b61d7a08dc74d0cf21b7c2418cb31aae0aec15c8525097102162fb800d099604c413882c1010a149c3488ccd0d2502162fb800d099604c4138852702620b0465c8696801b0034042808d8912129c5f38bd70ec10216160802197ce1d42006c00d004202146b986a6810b33c46b9866e80430034160866c801b1f3c18d85b3039a0f7c22685f7051e11c420784f116a207ac1aa8083010e021404681e9180e003408d8bdc801b07342448021001911c60e68489064707a41e8868708e1003631986590a5e193c1cc800d06462d723e7c2c11aee2e043e74d7785823584612cbe70de51a5e5c087c88cdb1a5434b85950cd91d4e18984628b6717dc136831b86361d4c24484a70b661d7e5eb875e8b670c6c3a9852706361d4c0e685b28ea70b042418b5f0bf116ce2d981ea86373094160831b0ea61a5426b86968ea70c6c1608c2d1986135c3a9431b85820c6c36f8d490cd90c6e160831b0cf204dc34a431b85820da418d4a7d81ca05140e38b4714f935ce5eb8bec987b073461e868786321a1a393c1c7028e35022fbc5f709121c9c6b984a68bef1c9c16085f69aeb18f46034bd797ae2e126b9c49f143935c613581d91a25210e421897b05362b9a6b7c7cf170617f26b6c7cf17021a5218dc335067a0c6c0478750905730ec4154d6b80e602726b4c3bb0eed359e21984de9a5334a42534d658836005238dc99b072a1c6a160c2c1120a358e1388d59893e22ac5f64d53855205846324d4d82261aa26a3c2f7008534e65dc8462917309a445c482796ee01ca305c82706ca182a5aac5c10c6600fc2ee45eb8bd62d543ce42c18582343263cc1c718f134de1b0890e85830ff41608bed06e60d843234d3184c61eda696cc8705ee18f228ac18d097510a628a84288c7b0c944d545b38c7a04dc2d94d2b864a11fa34fc18303591a7623c83c51a260d121cfc69d073e1a7a50cca15017225ea3eecc9107190d6e1ad8a1885830b045f3877592da184a160c90517da12845f38373093e22ac1608b810b790b0624f82c10fba1dd2694c37306c2192a689c0970029343e10c80ad00de2e1a160c3250582098c02a80149a1b078c5f64d0b97ce216a662c31b198934264c688a51a0f01c404e4d03872a2e12623c0d303ae33aa3becc470ef9) (q (ReplayFast.packedGroup 6 0x250c19a435199ce130219ac37f0e4a2c7a166c01b04a70f2412884248037036c0d0824f01b6006c12984bf08be046c0d08261059a1f7a0f4c82d101a07a43a042cf989a0cd2166c03306fe0a8a129c0db0342036c00d82cd0982094c2258b6b123a09841bc42538342004c008825510720bcc37f412b834203ce1e4802d924a0b2200dc2cf097e0b3c41e82cd01b60d44287827b175a004c1298255003605142828145092e321409581f105fe012c1c680f280370b3c1a8883d01b6143c1668241175a02bc13d8253002607d423b84b305620ab40fd83df05fe0e344a48621162e26245888b0b16422a7c00d802c8a0b24e42254351859e20f404cc0db04fa026462088d8865f0f2441c42cf81b60b3c19387b2863707242eb42cf81b60df4287837a859b036c12881a0856710840c8425784ae2fc2155c93d165a24da0fbc1e312862e4c0fb41fb82b605d20fbc1e31286340440941eb865e24020f4cc3b1275076e41488dd0e6906c61858882824b02ec12440e98b9e2b7a06dc31b03f6036c3f3814501d207dc0928145027a06440ed847d0362290c166881483630aac0f485f2824b11ec23b847d048204ac40a82cf05a601341a8899f0b6e336c2df40e98fce036c0a288cf027a0c6c04e8125032212fc07481b1135e176461d86ad165a1992074c9af16d60d5403a80830556264c1ca8b8503d603a42db42ab84820e8431085db03d22b1c0be8600824b0c6c04e80db119e049425f81b103d2340c4c941e98c422e12092c497078635aa06dc7e7028a0c6c0f480db03ae342206dc1e901b6233c3f3831b048204940fb81db015e319a092c4bf029202745bb80751a0e07c409e8125193e1204373838e824b090409241e9863607ec06d88cf0fce05240a2824103d207dc23e847708f612fc40a812b05a604920f4c0db119e1f9c18d84bf013a01d468381490482230c092c3a10249036e46780db0fce051418d849716d612fc52e82ab03e2341c4c681e8855707dc0ed80af11b60584155850483d30514120814902622ecc6b583b3129205a415983d703d129761e18d6b03ee076c40a80af050e236c0b08504919f0c6c0fd88ce8397072c25245d98a1217623d9c2410f6527765f68b850c09233e120831b119e1eca3f3c31b0fcd26be2848608919f0c6c1bd47b391562b7a2ffc61516aa26ba18dc0db0bfe0c6c0fb875f827a19c61318d128c7b044c30e45ff81b60c6c0fa45f7970a204a0fdc1d7114a07666838cea8363180c59685fe82ff2c3c5628415163d036e06d857d08ee075c0bf863d06f205fe06d857d028a075c0ec8c4102fe344c13380490361036e0bf80db03f6075c2fb41fb81b607ec33881f708ee18f6259863c8ce3277404e8149002209e231ec7250f6507ee06d837883d3090430a873f14de29d206dc17f03d2036c0fd84bf048231520fdc67101b705fc0f4803301b50496571868915c1036e0fd813d0ba600440a4817f0c7a04941338c07009a1d7c06d4125802204f40a482411872172c092463d83f604f42e98011169e052431e834304ce236c02680db181e290a327c49706f918f661c85d283f705fc0fd81f5189207643278a5d1ae218f40198bb30b9518f6120812595ae2dac0928c0f04ce18f418b86350742233a56bc1e30bc61724334870d0c3929761a181fa919f188458b417f82fe05143f3817f0afa07642e981451216076452e815a859f075c40a8925181505fe1678149027a05fc56b45c191a6255422188ce82ff00cc0bf45bb996219720bfc5c1097e0b3c09e85d304ce0f245a781490b76075c23f849d02fe25522ddc5c1097e0b3c09e85d300222d3c5a580af0b751706167813d0ba62d3c2e081d700220f245e182d3182e1f825e1c01101b117060a480331696004405785c104ce236c02680da969700445e145c1802202bc1e481f1181a11fc24085bb0b82188425d45c1892e0e841b78689164d16ee1208a1d06fa172c62c40d981b233aa06dc24101b6176c4cf85b90b76171c2e0863516950b3e16787e698b30e843108b1a859f07d40fd8b6f03b2344c23d847708fa0b3c0954c55943a2b7a537ca5908aa29ba52aca55164d30f66828336981b0b4c31e4bb58e922ed43344c0b88f60b2440a45438a862e8c1cd891e90cf219c00a468994aa1a225fdc43509712f0e1698a42976b237c4818c0b0db92e8e16e84ba96cf22ac5b1c37b16bb0e845ae442d885a0bfc3f042c9859210aa5aec76315f52cee284864695df2bbc593c98114da02e450d4a5583760fec0c649458d120dbc284864a9273062c52a482b8e92251441b8c3b102d176e2e68cdb0bb51cfe39f880b105624e2105c2a30686082a4c8c3831321046e04c811a910722d418488828c3f18b4184861e8c5732641094405943a1012092c1250c5528765938a1c915b22b466845d3902a174a31ac305061618d2593c8e7122d2bbe3108afe95d70c2c3444ad784f2094400883c90856062c04e88a495172a2c1f183e715dd2a2e55383e11565297622482cf178529565938426944f269c5da8b26934f2efc21349979516265c05c8a2692ef06a411e496f80220272499cd070f3514061cc8500824b049431648f582be1dda421c84311e924761a1811b84ce046a48bc37106be193247cc273062d23d64c08af7052a2bb22e9cd1303ed049631485d3024a) (ReplayFast.packedGroup 6 0xb2c1f280d9028a0dfc058834317ca0e542fb89dd07fe07ea0c5c11502c5059e0098225143a059a0b9cb9302bd059e0408013044a1f7c04c86eb010a09041be814482bf117c331414594e22c740b183ff1a9903661aa8d750e49026600982250fbe02644d0840b0102004c112824106fa2c7204cc17316a235ba042c1e90b8202060f4815f0102052c04081e9028a071c0d98ac103ae02140788cea810b02040f484a1010a09b404081e902be29f2042c081028a2b042df850502be004c112896f013a0f342974081810202ac04080a10102075c0428bdf027a1d3412a883b04a212041348424810b004c11288ab17da004c112815f010a10bc04c80d9067a020c5608131059d03665c98936810b02040f48013010a07cc0b381b508c60f241768424810b057c00981d7044a2b0404984af177e0a2421240818102021465180d8810b075c0fb82f905fe0d440078335010905ce45483750b75036606c808103ae0e1420f818902be004c11283c481b3057c009822501b22b040988173031624c45d783568317120c0e5417381b22b040098225026202042178bed01320b3c1ab40d98026020c1128081085e057c06c825b172624c206cc15f0259020606c808102922f4c13881728103057c00982250102078c2a1841518421714124408181b2057c00981e9044a020409881f3027a059c231818b169e2d620c5c12d04ae0d5c1678baf126104b624181cb094d020606c81d7158207640af808108ed03660eb80d902922f4c20d81f681b3062c0eb8351002608940c5815f03ae07dc0428385025a003c06c849d1a55062e0f480130316059c23182ed062223420c5c013044a057c0eb8ac1031631244d38bbf031210946898289893a2f620c5c18b15810a1e451879a82c7187408786ae82bf004c112815f03c6058c623828882c7075c0b18287028a16fc560867103b10a1e0f48447050d0a263b18ba2850f057c0b181d7050e0a221f5c76309750f9640686f1122905ce56081d7010a24ca0b1c1e903ae058c1f28145038e2b04019817307da24241f585df1ad50f960eb815f050e058c1c28b750eee1204134c42f0971058e0f48163028a071c69c81b282c7075c0af8287002608940b1837d0cb204741f981d71892036417d8be482c7004c11281d702be078c1f2872506fe058c09881f302d62224320814904d1058e0eb808503ed057e00981e90886057c3a9816305130a241f9415f8bae004c11281e90886255408e88d30312057c2e7837f0e4a2b04651818b188e0bdc3b182451635175e009822503d2110c4aa811d11a606240af85cf0e4a2fb22e7cc49181d16fe0c185be882b10543314419877210622dfc1d70709150e43a8c2110e512be0eb84af106906d656081d7036a033c675450583ae081e0c383848103075c1f282071582020413181b4840f0c940eb8013044a025c10344af83120e1223bc1d7012e036222fc873082b265436c43e58b5a33aa1e2cb4f1a410d5e30a824910e10d464c58384866b2f9406c431b8636031405d89528637257c05e8a08850f32041c242798d46183c4ca881c84d30b3c32e425b867a095e3608857132a1902129c3430315081e5df8d2083f727fc51180b314e907de1228d4a83eb19a4234861c83e318f42e441e980260894260418d856207ea0c5c96f04f105fe178804681b7199c26b865c815f096c00a401381b6004c0d081d70afa0284057825282e3034c19582d30725046e2fd80e986ce17e2057c0af097e10bc06d80130342075c5b78149026203a412287831076120425b868907b20632074c0af01b6004c0d081d7092e20ea057c01303ae15f406d80a1088a130204ccd010fed006e019831a8027036c0d0801b01b602640bf811b040e02640bf8265097e036c120801b02fe026408d8013032202bc0f181e904a2093c130804b01d21f940f883b507a60f5c1f08b051586274420a819b0e8d03a61208b23161a07dc1f284b8815f078c2878011050e328412883f303ea058445580af06f603a208dc011002631fc1e4842505a6046c2be8145038e32840ad817082ff026400d818b02fe081e2be892901c905fe06d8099097e01fc3ef801b0316078c009824103220944127825502fe07a412b87e5040e07c212bcb2307fe07de0f8883282ff00441f98bf107de07d43278161122e02bc074c0e902fe199a0c5c3c9031610942be825714f907c63a289411876204a0c5c0110026062c4d3411b8096233204cc0130036036c04c8c7f03e207dc134811b04c20d5c19a88ad06a210241ff893f0e8620c461d8810866b0cd439f435784822b921a8c2cd027e1f4a19ac4330dd90b3647d8ce483ef051433c41f18132098400d809918fe078c12081f10fbe093c1f98bf103ea057448b837d15a22c7c58e8451193907c61e2824f19cd02661278013059a026419a81f703e215f40a2847703f60ac425741f18132036c00d82cd066a07dc00880131886143c1288241032207c4257847703ea04c4057835106360abc0b483570e7e1fd4564843316321154569435789ae0d5c3f74351963a2c7c50f817f16120f8440741f18022004c04c8c43059a036c19a81f70a1e2ec40fd81f1095620ea0f8c1f111b10cd6166809904aa078c00d8ce719420fbc2be84810a8620aa04cc24101b60b340f1801b04aa0d4404c86df107a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c24c801310760682009c02d0102014c24c822516de04f40eb8935114a004c4c680710dc5004e04b802d00a612fc0408499044a22945b781d7126a20f4009815f040619ac4138d6b1a0e05740b08075047a1bbc5ba83a1061e251406a894d0139035652a8620812f014c01682250102025c4524081805a089441e80130102014c56c86c7097e12644b98221010604c409e812b034212cc225835501b602741668339066e0c742188923192e241a04ec3a116061a24580408180a6020404b802d044a08a41014097805a12641128343096502161bb8d1e810300b42f68052805b00b4029821f15b2004c2608081034202842228c7e8103014c10f802d15b2004c4b3813d170e075c0408287131a324403883f9058e05fa040c053043e004c4b3813d170e020445580d9013a0dec68380750dde2d72016c0850026025c06c805315b2087c4b989670106024c09e802d1156068406a80db99220b1c1c9838d01e20bc417540858026021404bc09700a62b6406c80db03f6020c4558b8f066e0ce423781da81b7025c029821f002603640fd88ab17fe2d8a057c2810c5d025e0098117027a07ec04b8867002609b4029821f01b228741be8b5c80af0dc43e740138196015c05781d716de338c0a480db0402004a06dc0cb015e075c2be80570142032c02b80af19c603640858b66815f015c065801303aa252c65f820100ae032c0098cbf129602bc06c89670262036c09e89730106278406a8c9103f207ac38d8bc481ab30f45c740af80ae032c06c80af00262b640ea894b12e6259c0418131027a068406a84bf065e22ac1bd82f505a60e843b18c3d165623f447b88eb0b160f8426f40d58262020c1008254815f015c06588ff00a5015e05780cb16de075c2be8057131a229468380cb015e2dbc0eb857d114a020c06c8ba101aa12fc3af81d906fa00cc2e540d5815e032c5b781d7002604f445284c1093204b202bc0cb00ae12fc0578b6f0292051406c81d70afa229404181311a0e08f40bd81f680af032c00980af16de04f412b8c9103ae015c24c8cb501aa230a02bc057028b032c0578b6f027a095c452809702ce095c06580af16de04f464885d305a60e4c45280970fc202b40eb80d90afa096c0098083028a05cc0b0815d03b20bc40e581d3022a2c9c17f876483a71b7446f81d30e91015e06c80cb015e07cc0eb857d114a020c45581d903d2045402b4257819602bc5b78257114a04f40eb857d050e096c00983a1093212fc02681490262209c0af8161128a2bbc344836f0bfe325c59d425b812e2d3c5df8d5f00a5095e06c80cb015e075c2be88a5010607641d087630396045453541f783ee235436a8d570e8108a600981d50932347c1bb8827045102be0fd80af04ae096c3378117029218fa12dc1fb015e11d44d582f70aae0e3a12bc1fb015e045c09e8c9105a226aa105c8eb11fa0a04446415f802607544138218815f032c009815f03f6095c41e84990c7e057c065801304ae12fc24c81fb03aa025c4438153022e058468f8377015e0c5c1058501115a2a6425b425781b21d8c38384ba84031264336415f8196004c56c8ca30402045c09e815e84ab07dc155420386f2347a100c0d90196004c0ea81fb012e2efc100849909020faa0fdc0cb03f508064d9847f02a62d3a0fdcb87002507e648d836711f907de1eb846b076a0cec47e41f390c60d9c42b41d983b218720f4c6dd021a2ed20ecc5e30c6e1cf42e441d39896314a0e5c1cb0e21015e1d880570e41072e357884d02c6314a0dac6350c3d036606c814903232f4c0f141818936055c44e417f82fe0e320b9c62b0471059e22280e482bf2eb413d8c0f065d00b65df802d002903965df8cff0029036608b813d0262036402980cb01ca0b045c3867107b232c20a5c2c109490516119842c825b025c371411792ce014a085c1710341039627880d980a60b042544099845a02645a440cb843e014a042ca83064d02061338d1280a7020402981e90196052a040c0530156004c1128053083602040a48bd30322078c120808517061c4443a881d02c60ae2042c1e300db042c30e405380da004c112805303c607a404280d901ca05ec5c18b490c0903660368b830026089402981e3010a199c2f18c3b0c0902160368013044a020402981e3028901b600982250102014c0f181e910ea1f5c40e806d0e221f1c072406d8fae30ec40e405380260894040808503d201b4072817b01b2045c06f8052822f2e0c085cb810b9103663eb8b49103902165f6837306c2184c1b9835517022f5c1b483270b6d01b6009822501b2020404280df025a014e3b8814503a6123c12484b90976091c08a8117021606e429b853500a6080c036822c828b2e0c307412d8fae123c281886281b30214009822517da0d5419388aa813305ec0638bc8810b104c0098225010209040f4844d010a02641ab82790ee2074c115817b11a6057c1da849304020364124824700c2060425c83e307a903660b184b907c629d204cc5c1090609045f6804d013212941fe851512da185a04cc615135a0dcc5aa40858102004c1128085013209b406c812d04c20f945ff815f076a20543bf81f8825b004c112808503d2026406c831502be122c0b984bb085e1ebc3d340d9810a0264136812c813302140408241002608943ef809902ce) (ReplayFast.packedGroup 6 0x80c2e54163980e27dc0b1820a83b328741be825915d202bc0f9820b02c62e9c4fb41638efa1ed414089ec815f28741be8a6902c623bc08a80af1a99030e0ec803302ae0c1c68f80c3044a2f8c0ab83071a3e0de466a81e9064a17941218cd5062e094e46d81b515b908961838d1f06f20d541298317044a080c12c88db108606d436d8622844b1bd40b341e9862e0e84167895115762bac2804167862e0e8416783150a0225fc4fc80bf14d5030e0ab830702a6347c061803303d1030e5f1804506f203e413381670186219416341e982ae0c1c68f825302ae0c1c68f837904ce054c0b381e902ae0a344218153060e347c1bc816707420c3c24c82ed067e0a34421861507420de419882d7044a201c1748065059a32bc16d8243058e27cc07180bf0d520ffc4c04167860e12640b38325059a00520f4c3a1061e14044bf89f9017e07a218ac3a110d60814417897e83d307a431441d980660762187ca6d0d1229aa16dc62105b500a666a8a17005203fc534430786fa10120ecc153029a076216dc9f9139e010453542cf87420c5c0da862115e90b360f08b7885932e2438442c7848624b2162c2c115f9087e50585e2816f11d410f4029942e25f40fe80b713ee00a40338c22857b1d945428a8f08a6297a15cc48b0a05045e17f811684b30bec17a828d04b20e32095c40302550aae24d82aa85670d7c47042ab82ae35a2144c18f083e0acc40f419b83362afa143c6570c4d09e624c83bb02ae3194423824f1ac909a610182431221098624c81c5029900b624d802c84b704dc31c425783ba2ff40c38229111509560ab81588453033c5df41598f4a0562112c267002908060ab82011932230c110c499043f11e423e89b2842f08045d08cd4840732643e4420182ae07ee37081f98486084a0f4c6230a9218b20b3c32503d21bbc23d8c99042e059c12141f78932055c1e183f105fa0fd20f9c2670f6d06c60d8886f116907ae34f801483d32fd417f8c7083bf0b14214402d805a1af206dc1dd01b5076e57889a683b307240bc41d588c20baa0e9c183125d07466938cd70dc5072e22489e2838b003c0ef8153110d06e61138ae2819b033c11e40cb819a11e406541a182aa05320b9c7870fc1057617982f90f55042663f842703120052066c2cb0e51032e63882ff1339032628f872d09ed02660b988e28043004c010408d93760fa44ec40219722023404c81e3082603340648021019606841fe840702ba33c42ac855b021105766788674819703245c88407011a0ff406581e280432e4404684070132078c066802102ba068437c415d880e047609b815c8197104c2b3868b0aca0422064cb91011a026420381e3019a1dac3ea8cf103421c3a046c09903c60334064844312aa2e2c065831508c606fc12381e3019202645c5835b011a33c468a87048197078c06683c318e22e441fe840b080e104c08e814f019606e436b867d0abe158408441b99a361f6a065c75b0f8a33c438140c981322e441e780c91ae6120c5af86a681930ff40f180cd0fa21d9c67881a10e1502660e580cb01922e4420381e3082603340dc81c50786074404c81d3020a101c31941d387fa101c2c085830211026604c8c330c19074640d879710d221e459841cb819603245c8840b0d2e078c06683150372071422183c308c631c40df824719e2072c3cb8be710b1072e0e386fc838b03345c8840b0d2e06e40658b8d07fa09b4616885281932e4406480208373032c5c880c90912102c34b840703c603340dc86a101321b4469186c883730ff40dc81c511a605ec5a4839f1709071666d86cc83730ff4165895504da1aec66386c48193101c20780c90f82041430140c9819a0ff42058697081e078c18a81b9059603240e284431ab6118a0e2cd1b100103263de87cd019213fc3e541b987fa078c4aa826d185a1fc2065c0cd172200840dc81e308161a5c0658b7b1709032e1fe840701960b2c4aa826d0f2233343ce41b997ce1a0a065c7590132032c11641a1830e05141228b3682ff061c0a288c917a105ce0c48b3682cf0c9459f411185962d0c26c84791775033608880cd026230420aecb4d0a4e182a066cbe7032203340ae8b810d8505760c880cd1a1504f615b817b085504d618c8baa819b03341608464819b04d40098b91027a05742388191027a1224066415d880e194a09ec407166504d609a8b910026127c0ae8167039a33c42ea81c7027a053c5b9416797ce1e020aecbe70fc504d65c8811102ce07345f68cf10a4e04d40ae824716e63404124806103890576244815d06b1059e5c8811103c62fb41ad816711a605ec20780e10a2e31e46ae8c2482cf0ff40afcbe70ff50446009808d004104261248247021204445ca81b909c103362038bed02be21542d986bf0b36091c0e68c3310fa34040e88249019a06e463a415f9a7a352419986990a220f44293415d839a0c8a0a4c2c1172105161e482c8827b004c4a741278026049a097c3c70d3904b61ca8c7a812700440498b7e825710d41834117981e1f72085c30705b610bc15e40db82a604ba06ac32501aa34aa06cc26511c5035e138807e81ab035c46140cb81921ea204ecbd30019025e1b1867281031bdc49340758caa0aec31b405388f6296a016c06f110d004e00980cb00a6075424d85fc802700b4112808103ae)) (q (ReplayFast.packedGroup 6 0x2abc178801d04062ab200ecaaf003a0bec553816903f225c200ecaaf05e2009c00089ef155e05a44b8801900b600ac26a8513099a134417d8aa7155600744da8025141e03fc0244025955e00744da8aab00ba00a417d8aa700122aa41268027000227bc0b489710032016c01584cd0a0e0a1424884d50a26134401283550076012407e820b145e2a9403b85ad042220ec00a81190642130a024c009155209342838285004a00ec26d821715460bfc559816f086e2a84024830c803b00044f780e700390176147800915520bec553824d000227bc01382ad05622aac4b88ab100c6006401584cd0a0e0a1417f8a8a809710840c7404985ae306a004c00113de00244da82ed003a039c528400984a2017400089ef004e0b9c02480df020625c400c8009051e0ab4555805f0056133c271804b04f60cc4033809080970b9c02580eb181e0bd455882e700920bdc17c8aaf0f0e2a2c1f981ba801300241768aaa80130b9c025804904a209d461783cf066200044f7810312e2006406f82f5154e0654013829500be00ac26784e3099202440328009025204e4548410382d2017617b8aaf056e0172034c8c9047901765568aa905da086202cc29b044d0076555801d04aa2ab200ecaab00b200044f7801d004e05a44b880691552017416c4069955601a41aa8103075901a655583a705ee2aba033c06700d20802081c3a714a1005e5b289708003000409f828f004e0ab415782a5155a25c45538225141e0d2c1768aa9002e0a0c4da850b177213ac0788102844b04fc0008225055a2ab44558b9d176500060008259155908661d18aaa842f131c17f8ab280032aac52882190002085c5074001827e0a9c55382b112e2018c147802700020d3c55784d307420e0407f80df09de243451780d304862a9210cc225043104fe1308225027e2ab2130c379044b0d0c556822504b32aac12ac3a914a1040e0818a2e802f28a400b422594a20d0c1128aac844f0bbc5534225874a0bc455742218c8e1254326402794a2009c4b88225141e02ec1104225804e25c45d089ef0182088655681698562242c0b48d18804f009c0628aad017e27bc10b8bb68433004c0514217802601be037817c841f0e9c555420b81fe2a943488a0e84070ea45554201945e326450741f985362ac20fbc4bf180107660ec8c71190611ec23986e281f303e40bd8d1083d3034c59e41e1844608020ecc0d1065a1bba0ebc0cb0141035606a8c5683a333ec2d08071028e22e2049c1d7019e231c4bb8092838b091c0df85a10f1e304a0dcc4f50262091c4e684f2835f091c0df89a5182506ae284891a83230b8c18b4095812a2d4a0bec343013d05be01c8ba482c7030c1ee41598776125c47a414f8a1200a601481588283051c0c8402982822244014889302c620840a7842f086a10e444b889514c21c5425f807f0d6222640a08891098a05ec5e981311aae21ec13988850e4a2faa0a7c029029d058e0148a99097205044488029112610e444a8153877a1ae427a414f953212e20a0c0291532224c0a084fd1131050625f889700522cb44494029829e127c0a981410fb2004c1118028828335140a0415980261dca0a7c15302b2050422184bf029d054e15584cb02621f6400985270ee505060a987df02c6225c0c0814082c7054c44c80130ee6058c38a816f071622420b7c83f02a6226400987730fb2059e0e68b911a8602720b1c1ed089a054c0acccdf1131054e0a083c318d6339a0a0c141029f078c44c4141912a004c0a084bf112e053c39b87d8829f088c0164141892e004c3b983bb107e0fc43ec814f0dad048623a84790eee0ca423e8121099504a60a08014820f019c083412388e611ec4958910822f137c2de40d5821e1a1a040c49f01aa0034160840b0786234c2218081113a0fbc09487df054e34c2040c48101aa020425340f78142063a06ac1e30302128c1aa895511a6127c65e8123031232b412081b881030d5424f800d11a625542218cbd1906048c656837306c202046b085e68187045c06a826f0185035606a80c281b3004c11340d5822e0c4c06a40bd817602f44b540d5822e048c06a80d9182a0a2423140d581aa048c2d5844508c606ac07b4117897e01fc06140d5814222ca061c1230026053205cc5e302fa183a057c31b19ed02561a38a208113296450880b912e900b604a80298052030c0578b6b143a2d74044802d03ba045a044cb6b143a2d7460389f7042e0222057c0c3005203540a98a1d015e2d7405b85e5022f045c5d341538186347a08bc20303f1035668f8a1d16ba058c12c8ae8818700a41be80c303ee095424c81c5121609840e881e10d7a326468c81a50485030e019802906fa030c5f1822119aa084c1078d5f0485030e014837d04420de406a80c3093205645d083530485035624c80d48187030c014837d0442045c24c81c5097e0de40b38267002a201c3d282cd043232645fe824281ab080c1078d5f01a9045e2068d5f04860562061c37d093200a411084bf024e07240b740298052025624f837d11ce0b12014c0c303b200cc25f837d143a071c5668b5d02ae00a40578ba702a632442f28095197a09a408b8803035d02be50e837d015e1c7c1468ae880532d7460389f7005202220ecc033018612fc50e837d16ba055c0a981d9029a2a6c10f827d06fa) (q (ReplayFast.packedGroup 6 0xe45ed856f0b32123c25d821b0491012e0048011014203742c480cb0b0a12fc5e7858e804f077401b803b01a628f411e81890846327a008c0270022088c01d824315b5009e00880090076090401381a70a9a12fc2c181c103922b3a013c0370ae208b42b5401180220e54004801300b2009c02540598ae2322c2ae4027897e069c2c181c118b614aa008c0390022009c52b81a70ae20454295404b897612342a84027834e0e6c2bb40118022002407b40118012012c5ad8423002223cc29882f5156d004600480110846012c5ad88f316b60bd403340118012012c00880f105da12fc0e48027057a01f2013c04b097e07245ad83a7074a326402c88b714022894059802680b312c42558a070a620bd402c40278a5214b40e0853280230024008804b001200440c78009006e009c52782ed148e12fc0e48a3b08a612ec24685a2804f0bb40048037004e292c25f807d039205cc51c40278022108c00484bf004e01f61cd85a2804f0c240138c050b0a0e646388588804f153c63883990aa5004601b8039146e00dc01c871900120b9451983a3146a00dc01c84b114610026004802702950026008807d00120bdc03e8cfb002200d401c809f0466271c4df84b113520e944e2409f83a6033c008807d0dfe0b8c004c03b006a00e417589c30d2632bc0c1800913a501f603e8011006a00ec3498039138608cc4e9407d804e004403e825f05aa09746af8027097e048c0d1407d830e32341148718804f004401380d30f92004c069869305ee300c3c3809e804f004c013801100fa0b2c0ec82f305d501f601380e5002201f2072c037007215fc1188cc280fb12fc0ae81d1048600ec01a803913aa10cc5e385a8804f009c0088168804f12fc19287c900fa009c168838c804f1f2406882ff19060392008c4bf004e052c008802702be011459e81a88397061c23d81e503b506a601d8bcf0b26313c2cb415f806e00ec5f785a6804f00440af8027006e00e4105801117e601540f5832b10fd009e0228037004e06a41218a40835300dc01c8309045e15ca0b9c4511491057e17688ba804f07a401d8039179e057a008c4bf0022009c068817301a6011410881a282e72efc212842b030a0bfc0b941a7806e00e41174027804e052e01b803901ba08bc2bc40dd806e00ec5f740278022033c0138bbf1685009e25f8045034600dc01d8039179e16c464985a6802312fc0228027034601f412f82d50022097406e8d5f02472f3c2d3856f19c2168a03ec1a3006e00e4069820e804f009c3cf81a9097e01f40e5853080fb122c281814a804f12fc10b807d019e061c01381f1144d01f610b879f05ee12fc176803904a201f40d6824303e205cc17a8b970f260be41e181230a62056c55b868914a60e9c565407d830a069c211801516ae01f423f8499092e12b43184217897e011401b803b0072068c10b8bcf0b62160c1188bc70ace02ac2d4421781a63542108c0370072083e5e7820b845e160a0d1c03b007216640afcbf90b2d052e2cf8ce90b45019e298803500ce057c4db82f907c226f2033c531029600d417c806682bf00d41f183e713b61084543414b807600d44c789b8810300ec01c8bf88043337434b808106c2008445040818042227c040411f80261d82040cb5f0c2500860f18021023a127c0a5811f01022f9c37980d90bf6143c1b981150ea2092c55c8b4c81032f9c244802102960f3c24f89e51a5202045a88373044230d208fc49f17ce047c3df8b61027d047e5f3811f170617ea08fc1e3082604742448485023d052e243840707fa2f9c0a5811d19ea208c391801303721e2a0a5ccf503c604745f388e511d22e2c391411d890604740a58020823b004c5c882c107fa101c10581a302be020408e415f99e2057a105cb91080e0ff40d18b33010217aa0d1c013093e068c0a48cf106c9080e35a811310990806127827683f32e7c0d941f1879606143c941eb802a23244d1410f8b6a043c33d41a18a3213020c5c18b03e102f64cb80bd0341075e0e980a0838713d44d741bb86be053a0d0c957018a28320cfc01f0a3e26ba0cac6f5054505e6009879c81f70ffc0a7403d81f600f41704177849619fc1d7416f880e06aa0b4c01311e104fe3078be70c11017602e837c827b088c0098139810a00b2096c1b9003d04a612382490386037a08ccd530995036e1e580da82172ccc3dd410388922b52080c68f142503f6262817b033d03e620d81931a69039e0e78c1e81bf07345c2852716e6040463040b587a60ecc08540a5844609e2048cd57027a32ca046c4b7072a2f0420b40779896092c43b4075816a2602033c08d13bd018e414860f014a1f0a02fc4130caa011c5a2405d86ee2f84326805d00be0e6c1aa81c709be22f41d5405f97c20ddc138865d0026007c6b085e280bb2f841bb826d0c6e19a41aa8c3717c20ddc1cd864c808f01d4333402b858600ac0eb8311008d0166545851a8057071c01582ff09d900ae0158d3f071a0cac0f5404986220baa015c1110026010a013c449078100960bb81a102f1007e28485e6803b011407c8cba802f04b45468b388003000452840098466064a000c01d041e00045b2897100b22ac2000c01700122aa400e800113de009c00f801900b600ac26685070a1a28fc17982ef15662a9c12682830e3a0e5c21d82be803b) (ReplayFast.packedGroup 6 0x21618480b306ee021405487cb1862020c603806b0c2603045b44087861202cc1db8433037a2fa4515806b07f6053c014809f0f96184c2478143011901a605980b5108a004c3b0808710be01a435280b903da029438287cb039a307c0508818817302cc25f886110be10cc05c8028811b023402740b98f6201ac1dc848b083212dc0bd83951336323c15b8819026a0e32034c0b3097e218405a884500261d8405c80290256053c1388068817302cc05287cb1866184a05ac0130ec2021c05a86a51a9202e205ac85f03a2028438280e71031021e08f80b50d4a32a40438cb9017309cc02740b58166021c137814f097e218405a80cb06160d041d583710c2502d605a811e810f21140098761010e1a945e98131016612fc430830903de020c01e40b582a62062043cbd30262004c3b081ef010e184a059c77510c5004627a851f02620042054c377186e02143e58c311a9e0d0204fc0130ec2021468f804f06aa184c0f0808b13ce01aa04ec247032e08aa035c64300d5026e201814e812302844d740818f32003203ec3b307a501b620480b4808f011c025406b8a122162034cd49009d019e1fd816e80c310d4405405f873601760dd83ac808f122c1da85111a0230c443e8b850492091c035843f01660d340234055965a0002028cb3516820e0c526401781f2003600681c71009003665b805d0a4a017402a84bf0e4e071c0a3802b00a20df40d98bb9002e00343b18b1a80bb01541df80eb11c501561228479008612fc1c6805500ba01fc1be8a1d02921d8c0c58a8880bb0bf423c838d048a0eec0a081ab0ec609c4455837b15f62cac5a082090f710156021805505de146202ac4bf06020c4c188807f0e4d01461398724805300a447280130f3a1944323402980aa243c138802910ba0144462839d0c8d01460bc8055121e01440e886c500ba23940478ca500ba23941b5864680bb0154139890e80ab015402e814903550176323805d11ca004c328879c80bb015400983cf00b3088c09c405590ba1fec009879d0097091c1248061009501460bc805512321cbc028890f071606ac02c87fb09ca102401480850c8e096c472405980a2243c678872e80ab12fc028890f0e5e04740d5405180a2191c39784bf123204cc42e40518356004c028879c8043052401040518292059c3fd404f8a12213a000c0010251012e00080de808f000463a403b91b6001201cc76f0ef5009e184845b17a610bc09880fc803b00fc676400983ae238a003c199033a2a4a002c61d0026007c003800900da07140024009800e00242f180270c6e011c00e8cb30b91007600e8007014100760038009004e011c3338013003e26bc05c801d09ea322432e8131099606aa013c0070cce178c009801f004e028407389ae804f004c00f80390cba17246a480268073001c33385e30026165400f401d8bc6004c00f81370385001e00e813f000e00e402587990075012e0d5866919d2197201cc3c3000e19a400e813f00720bd45a1803b83ea178a01cc00107860f7c009801f02521a043024007803a04fc009801f000e25542218b8b05ea178c01c865d19e20604302403985da1d72003c1ab003a04fc009801f000e31e409885270c0a095c0364007800e00e42f18013003e0b7c32e40398bc618dc1de8bd30262223c04880c30b910076009801f003a13d40dc821e800f00e400389ae8073004c03680350cd207dc01c8187043e002432a8013003e1cec0f78083070e03d201cc03900da0514464823d019e005406d83848073004c03680350cd231140048655029a003c1e58109006f10bc31d4035889a1302013c2730c8100760098153003d0046041801c80131304003813f0012004403680d3014205c41de816300d10046003813f0012004402a85f0802300ac3934009800e04fc0158013003e197400485e318222af400240098cba004c6b0801e800f001c2f18013003e073c60f866709ea04c45e9821e800f004c0964005800e0014320400783ce199c326805d00be301c3e4808300e2026c069819e800b0d9c326400180120524004800509121294000809d0262001c01a80111a0210bc5308527004d000600380010012001424484a5080214c42038035002215546a283c0800f00e46028001800200160048be70ad900060088009093e12242528d01170a10bc00283df07c600dc2628b4701b20002002c03900122d440088413000e001402780510882147427484dd02a207fc1a48125015100de0048489094a31dc1f18bdd006d00d60d380390ad234042178011007600d45fb84c504a2333c0258b810a75012e0048b5106aa127c3db857506da04fa01dc021001100d60098034806f004c2b140358af6158a008c1e30013004429680130aba00d4004808701d9009e009854a80232f2c004c0090a7a009c29c8011097e30142a34027804e002401b803b00962fbc2a0404b9796009c01b803b17de1622013c027007314242c340279796009c004803b006a00e4088853f00962f342a3404b897e004201cc009006e00e4117853a804f004401d8039097e009c2c68bf90b1d009e0088009097e009c0408bcb0a89009e3ca8009801200462c88b830a6d002600480dd0a121672004c0110012028402584990446009a025c01100120284065804b097e01642a78bcf0ab5016625f803b006a)))) (q (q (ReplayFast.packedGroup 6 0x1bfa024c4bf001a05fc6a38045009101660738013026606bc0854053933226444ad4041808229ec54281ab12c9010602081bd029e25aa020c96103622a0201dc0a502420eec24b827304d609c40038d6902aa005423f8073119201e4265824102b2058412940078076001c25f81d0800f00ec00780070d8e0162003c03b001e019c030849716ca0bbc1798ce701621e34355805316b21c5c06782d705d20c4460485a1039202c45ac8065015608fc1798331024e001c020807f01121be43808c270e6502260cd8451059229da03fc5e103361772003c9470356001a033c0610076125c5a782ef0f09003e030800f054a181c007806100760ab41528b6516b2020c5d082f319ce2fc43c6812f00e2347c1228ceb015e067a007c2f105de003c0338076801f003c5b2806d05da022403f81ab14f20e0c516407f92b20e0c4b1400f85de00ec033807f11ae003c038877916ca01dc2588a6503562572044c969035629fa03fc06716260644178808480ef18540cd80d480cf12fc01d40418112272452c804113e100ee03082ef05e60fcc0ab806717662d9401d406780c20bbc17983f300ce01840aa877880cf0ab41be403b800a03642e5834300750186030809500ce0714009827303a2005c0e2812301d601fc18185a501b5019e04a806104e2019c0b1801300420ed4084889b01d5019e009806104e200840b183b500ce0ab409d8bb900ee17a41eb4077837e071c03b413b9a6204ec0b78011030a35520b7c14305e6320c0a584de827b2e0408840178f3e005a04ac16f00c312fc0e681d1027a07f403082ef048a07641788c1d012a07520ecc13d00c207440e68191067e0bc40ea8ce10109075601480fb1225073609e806105de0abc15681fd048a0bc40588095015e192a09ec061097e04f40e6860283a309c447c41cd80c204f425f83030faa1ff41cd8115075d04f668f8377097e0c5c139813c80c301841fd8509005101860e881cd089a076413881d51a3e018426f87f883b307440e6844d01360c5c13981d59a3e20220e8c1cd089a0ddc04d819b062e09cc09e8808839b073404d86f10051073617782ad04e207440e641d3811a0d120e8c3fb03fa09145c283950052307404a41cd839a0154436854900ad07360098b2d0f5907160b180fb0041070e0de8af683770e6c0dd8cd8805f0a3c0174031851e00c207cc28f01f1053e149814e83830a440a741bd852a053a0d9c299029d06c6150814e83570a6c0a741a9853a053a0d3c297029d068e185814e833b0a7c0a7419b8812053a035c38f00d506661c8806a832f0e4c0354195859601aa0c7c2d100d5062e169806a81a7034c0354189891a34ca06bc4bf01ad02ce0598c50830704244208cd9073604e2059c26d029e09cc2048020800f02cc00389c1032e272a003c007033506060dc80ca82f7044408980ea819b06540a740b3952626c40cc8a968057004c059400d805600346aa4043860a053a006c02b001a234c0b1848b097612e41ca842f14062f5403583c91a7e349a006c013026203f4006804281570794066404389ae0082015c1c7030e03f4119817b00260034010802b00d613e45e3842f056e22ec231402b830e00ac009800d004202ac07e817b0086004413e40438d9e0602015c0ab029e061c1198cfb002600ac0358043096a013c5c086b68303059c12481228157004c0c380fd001a00841db817b0e621d4a040c0ab01010576458814e82830e5463e815c81670044284808781662e0405a4043802e03f4010801100560e8402180871772135c09881c7076e118c39c81ac810f07543b4401182820114008802b0742010c0ea81f9010d00460a0801102f10346068806a82f3142409f4011802205262848138828305040a481718a12015a0a4c509027206e409f41418292005c0108171028204a40b9c047025505060b88149002e00840b98139008e05020b9c17316520e5434d800482e703f4035815d175105c60a482dd01fa005c01083b7021203dc02b81cd110234cc035416f849204540024149802e03f401083b70a1203f40928139016606e409f81dd110201ac0ae8149185230fc1c44105820a0012086c10d000903f628480fc8043008466441698042212201dc02100750016010800482cf008410140638042018a03bc02100ed058e01081aa82bf00840d8415d80421d8a0a8c021189505360108a04829700844a14149804211620a2c02111d5050e0108920828300843ff413f804220a209cc0210f4504d6010881c8267008443b412d804222fa095c0210fd504a60108788824b008446541238042213208fc02111bd047601086dc8223008433b410980421db207ec021123d03e6010841081ef00843eb40f180421caa076c0210e9103ae010871081cf008441b40e58042209206fc0210df50376010881681b7008435740cb80421a8a061c0210e6902e6010868c816b008436540a98042240a04fc78700d50236192806a804324146b180211a19021e1338864810b0e34035406d990e01aa034c2b3029d015e02b8861097e02ca02bc0130ec201a442d8085029e102402b84e50e09015e042814f061601a442d840900261d84036884508ba11b40df813118261a9402b8612810b01b4422826d009e004c046876080db047c034885b010e217c036814f010a013c046c6510c25) (q (ReplayFast.packedGroup 6 0x19e68f800280cb33bc0014063895a000a02fc4ab0005016e24c80028063125c001402f86ee000a013c4b10005008e02c86be8013026400440198c9631a4014400b8006002c032806b0562347a005c00b00ca018c0338af500d2027c03581fd12f6017c0568a15004627d400c8107173200ba011c01302f9002e53383950046019403581fd12f62bdc02f805b0062133428384e7004e2e8417f82fb142a2be457380ff014e002c2d7402783fa27d466a85211429008e0018065097e018c033837706aa004c57b802714ce008c246862480d7091456e4069840a299a033c00309660ad4308847505ea0212032c06515e6019c57381a715ed019e37a800316d601961bc8063001a2b9c019808880c70e64052405f94ce004c02f897b018a02fc50c8af300de27d202fc05f0562018c1bc805e80c7000c02f83770065017e0018a6715e602ec0608a1513ea347c5d9400d85f6003202ec223000501665c0804e804f17bc0134049809e23a43f680550f1500fe25f8002807b122c2468028807713ec07c4037806e196c07d8660806f066c143402b8b8616f42a485c6800b02244bc8089000a2bb2013c01301aa028c4f440218f421bc43ab401d8076000a00bc003092e35a2008c003092e0462002c1b115cd000e00984c1000a005c00140058026000c002801d0022048a00ec005007a015a002c021004e001409c806902510016002802700ca00fc0248005003a000c04181ef0262132c0b18bd300ca03f403581411789009e032827100050076010806500060074138815e803b00840328005000600740b183bb005609c413580a9029202ac02a80268057008401b80fd00920194001848d04e200aa01bc049006e030a00ec00500ca0f7c245801d01fa052c1dc8417056e025c1ca84b6803b008400e81390a92042a00ec00300ca007422b827101350126032800304d60194002808d0092034404f82f7032d01266b28002806f02d43868142800b0014010800300ca0e6401b8049024a02d408983af04e2010a024c005000600dc0108065007a059c138805e807b000c032827100d10086001801184e60192002c0051a4a04fa002c00300ca349409c804901c2035c05a4003800a2e0c001400d85ea025a001c011000604d400981090142015c00681230022000c09a80130212137c217851f010600f418181a08023004c075806702110036031806504da003400880570a460c7a008c0590022008403c811080430164009806d00ca00341cc826d004206ec02e4079802601b4033cd610041017606184e5022633640d483ae80b3000c008801300da003402c80671a4a02d2006c01300ca0174006806d04da008403c805f1ac2030a03cc02100ca004402e800d00da35840bd406d8022019413681830171017603c801100ca09b40368169026a04fc049805c80db0044036848d010d01b6065806c80cf0924070809280b3015c06d821d0269004603c803700ca09b4008806701e601fc02c8103051901fe04e82ff03bd0166031805880cf004402288ed098101665de839906fa2874595401183ce00dc032802101fa019c00880b300b1019e010859501860204636406380c6019c064807880c7019c01b802100c601fc09f816309be0f84637406380ce00dc12080d900c6040203fc067006e04fc13f807f09bd032e06384f680ff055c374406780ce000c06580130292033c082807f027d033e00181808197000c06d8135020a01e2033c0cb02e2008403380131ac202e2065c13d01d501b603286e700d9028608280da807f0df40e9402b80ca02840558433005612dc1ca83990102025c01f8caa815705740a140a9811a2142052cbbd15e902860ae8124813b065404bc08d010901ae046806a81030e6c06140658982004c0a48097010201940e784f50142027407840a189ea073c1b3809d01850206040803702f1020604b80810d6e0514089848d073612dc1d786d3049502066a4808080cb019400180970372039204bc01302120194027406b8aae01aa04ac19b0fa5024e08980ca811302240d5814f12f502260e1898080d7065c17b806a8057137c05a40038026130400680030056020628480b4805705240158b8100ad00ae1cd84df085e00ac3aa811302ed00ae66c8cc5009d0036260802b098200340018187046e079411d84d911ae062c464407f812e001203cc0130291019e0868248803b047c0f380ed003a008409b84f501ce00dc08e8151007e0534077401d803a019c08e401d8266047c076801d04e2057c2d2401d803a02a2033c03702a6039a032c6510009012602b814308d2030a01bc03707322e8c00180a1009200dc1cc88c1085e12f2024c163140600de06980030142063c0328c19032d009e06f80dd01ee009c09540358492013a001c067004200d407e83b70006034c260800d047211f40cb82b7083900d600180d3030e08ec00684c08007000c01a8bfd08f600dc5ea403580f2000c033802101fa00d400688af18ba052402482bb02e6048a024c3b7083900d607e8079006a047c15d806700420edc11a80488007000c26040498312050a001c0c7009201fc1cc800301022e6c096408180260042001c00d000501fe006807f01fa000e001842f08cd01fe15d8bee80f30124260406781021302032c0d30331012625f800d02fe075c02480930622) (ReplayFast.packedGroup 5 0x13fc00c40018002132a014c00b0be9009e55a8b15163a2a745688b0907ce06dc22a803a800700f425b400180060002012c1650001008e0318000804305b4000401d82d6000200dc0270001001602880530366001200bccf904f5004628485fa801f11a4372400b80ba0006005800102ae07ec000800b02ae00440078175152a005c12189d7041a0f0c64c81a4802f000402d8213042a01ea008c0b70001003e03382b10016000400982ab0059002e284803d005200fc0058bfb0c95002e02b81150492015a002cb25165e0e0c5224001816200040078147000a002c033802f026200fc00982b10022229c00f802b03de023c02c40118002003c033800507b609946b2801100be01ca008c06700be2df407a400b80ce00bc01883bb002209bc13282a700ca10bc6b2801300e62df407a804d114e038c08b4005800200fc033800503a20de2002c00100360eec018800b007e019c00282fb05ea0a2c6b28b7d03320e5c1bc801d15fd0016000801b001e005c0b08004803700040078147007e006a007c0010996003c20d815b1215003e00084cb00ce106c0c6400b80ae000400784cb006200fc033800b04e600741a18d6900f2286c4fd816100e9002e0428001001e132c098803f00ce004c017826f055a0a9c0058065085e008468087fc80430fdc29385fb0c721fb2007c029007e2cb4035400180022e0c0b84001801e000408d803f0042009401186f10c890096378864a8047004c00f83fb086a0154581805705fe0e6c57f40218026007c0258616801f003c01f8067005e000401b824515c5003e033802f0066004c033802f17c6236a000c00117060004033800f005e00fc0098057009e0e6c26f80210046318c3a5402380fe113c359402180ae318c010400180ce003c017803f07be0d54000805716e2013a000c013003e00041cd8b8501d1000632580010bf5003e01f83df001e0c5c01c800b0086068c425804b0fd1003e0078081007e00cc0e480130049003e01f806706aa004c043800f0092008c5b887a1194e1b22024c013007e003c1ef806706aa012404683b101121a12046c15d00ad022608980010d29003e00582f10112023430a800e811b066c536820515fd022606a800f801e29b2043c1a301aa29b40d8803312b902161bc80668093019c1aa8013012a0eac1cd80488103019c0098be30b4100e600983170072002a03fccf300ad01e6033802f062e06d4005406780ce091403c800b05e22b7c53183a515c101e60338303048a1fca037c07900de06740e0898280f3261458381b3162901be4c381bd161101b602b806b9706192a034c11506d6013a001c1590005))) (q (ReplayFast.packedGroup 4 0x7c0038171001601540084007800a004c00f80070016180a003c65b008e186a002c0130002001c002808b1706013a003cb831a5d0016002800b0489001600d8001001600540038009000a004c0068bb319f210f40578021003a238c0c981ac8013002c0048241001e005600a801b13f90056000836b00d200d2007c001000e004c007879f002d003e00080050026002c0048241001a001c02288f0801b0004051810f13d50026003800b0396081a003c0130002001c0278c2b00ad001e00080050016001c3a88c2b0e9d001e00380050de2003a003c013000a2e0c3b540059706000402b804f06ba3292000c00b000e0904002800100363074009803f0012074c041819f015e00340108057022a29d4537806c801b02bc1b1801d004200941548026801309045de8712800f002c122800104c6004c00d800914e6345c5898344800b006c00582f1000e09145908a75074a2c72000c03300320004002800d0402002c00d824500dd0036002800b0036005400682fb048a0e6458d8989033a2c5a00ac005007e006c13380190002008c020878503e600543bc861500ee01f403940058032008c1778785007e0c5c00d826705e20bbc00382e3002a1de404b807100090066005801b183a00fc37a80cd062e0bc403082e3017a025c0028399018e) (q (ReplayFast.packedGroup 2 0x1994610804a800700040028013003e000c005805508d21732001c013000a007c0008007001210cc02a800b03da17ec1cd80028013001c00281ed0f3e197c15c86488003001c002861b00021e7c30c8d6700ad00060028013000e007c01480010ba2013c66585270b7204c45e9861918760242003c013000a) (ReplayFast.packedGroup 0 0x3f001600140018001000e004c00f860316da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19606 : (runProg 6 (evenMask 217) (s19606,get4 s19606 0) p19606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h66 h76 h79 h84 h96 h98 h103 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u80 := (R (R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96) u112 112)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19606 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5483,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z7163,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,Z2671,(R Z4809 u76 76)⟩,⟨⟨Z436,Z5660,Z436,Z436⟩,⟨Z1773,(R (R Z7472 u80 80) u116 116),Z1773,Z1773⟩,Z3018,Z4942⟩,⟨⟨(R u7 Z714 7),Z5784,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u103 Z2024 103),(R Z7767 u28 28),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3545,Z5232⟩,⟨⟨Z1046,(R (R Z6846 u28 28) u116 116),Z1046,Z1046⟩,Z2295,Z4409,(R Z5364 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5523 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1424,(R Z7262 u31 31),Z1424,Z1424⟩,Z2761,(R Z4839 u76 76)⟩,⟨⟨(R Z491 u66 66),Z5685,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1837,(R Z7568 u28 28),Z1837,Z1837⟩,Z3079,Z4976⟩,⟨⟨(R u65 Z840 65),(R Z5814 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2099 57),(R (R Z7794 u31 31) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3824,Z5266⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6920,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R Z4603 u107 107),(R Z5387 u107 107)⟩⟩,⟨⟨⟨Z269,(R Z5596 u96 96),Z269,Z269⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z7365 u31 31),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,(R Z2848 u39 39),(R Z4866 u76 76)⟩,⟨⟨Z559,(R Z5717 u107 107),Z559,Z559⟩,⟨(R u103 Z1898 103),Z7639,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),Z5019⟩,⟨⟨Z897,Z5864,Z897,Z897⟩,⟨(R u98 Z2171 98),(R Z7849 u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z4091,Z5301⟩,⟨⟨Z1197,Z6975,Z1197,Z1197⟩,(R u121 Z2542 121),(R Z4745 u76 76),Z5428⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5622 u96 96) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u98 Z1739 98),(R Z7443 u80 80),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u128 Z2924 128),(R Z4895 u76 76)⟩,⟨⟨Z653,(R Z5753 u107 107),Z653,Z653⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R Z7738 u28 28) u31 31),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3388,(R Z5195 u96 96)⟩,⟨⟨(R u84 Z999 84),(R Z6786 u80 80),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u48 Z2248 48),Z4267,(R (R Z5343 u96 96) u107 107)⟩,⟨⟨(R u121 Z1277 121),(R Z7043 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2619,(R Z4781 u76 76),Z5454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5494,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1372,(R (R Z7193 u31 31) u80 80),Z1372,Z1372⟩,Z2678,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨Z453,Z5668,Z453,Z453⟩,⟨(R u103 Z1797 103),(R Z7483 u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u57 Z3022 57),Z4948⟩,⟨⟨Z761,(R Z5792 u107 107),Z761,Z761⟩,⟨(R u48 Z2044 48),(R Z7778 u31 31),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3645,(R Z5241 u96 96)⟩,⟨⟨Z1067,(R Z6853 u31 31),Z1067,Z1067⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4439 u96 96),Z5371⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5557 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1447,(R (R Z7297 u28 28) u80 80),Z1447,Z1447⟩,(R (R Z2769 u118 118) u125 125),(R Z4844 u76 76)⟩,⟨⟨Z515,Z5696,Z515,Z515⟩,⟨(R u98 Z1848 98),(R Z7591 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4986 u96 96)⟩,⟨⟨(R u65 Z849 65),Z5828,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R Z7825 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3983 u76 76),Z5273⟩,⟨⟨Z1108,(R Z6934 u80 80),Z1108,Z1108⟩,(R u48 Z2472 48),Z4683,Z5394⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R Z5604 u96 96),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7390 u116 116),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R u103 Z2863 103),(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z609,(R Z5722 u107 107),Z609,Z609⟩,⟨Z1903,(R (R Z7658 u31 31) u116 116),Z1903,Z1903⟩,Z3325,(R Z5026 u107 107)⟩,⟨⟨(R u84 Z905 84),Z6719,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2196,Z4115,Z5310⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6983 u31 31),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u121 Z2550 121),(R Z4749 u76 76),(R Z5433 u96 96)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5629 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u98 Z1744 98),(R (R Z7449 u28 28) u80 80),(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u57 Z2941 57),(R Z4901 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5758 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1963 98),(R Z7750 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3425,Z5204⟩,⟨⟨(R u84 Z1008 84),(R Z6790 u80 80),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u48 Z2254 48),Z4315,(R Z5348 u96 96)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7072 u28 28) u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2632,(R Z4793 u76 76),Z5461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1386,(R Z7239 u31 31),Z1386,Z1386⟩,(R Z2691 u20 20),(R (R Z4828 u76 76) u96 96)⟩,⟨⟨Z462,(R Z5674 u107 107),Z462,Z462⟩,⟨Z1823,(R Z7491 u28 28),Z1823,Z1823⟩,(R u57 Z3032 57),Z4956⟩,⟨⟨Z772,(R Z5803 u107 107),Z772,Z772⟩,⟨(R u103 Z2059 103),(R Z7784 u31 31),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3666,(R Z5245 u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z6872 u116 116),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R Z2345 u110 110) u125 125),(R Z4463 u96 96),Z5377⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5578,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7333 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2826,(R Z4849 u76 76)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z5702,(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u98 Z1859 98),(R (R Z7595 u28 28) u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u128 Z3116 128),(R Z4993 u107 107)⟩,⟨⟨Z864,Z5833,Z864,Z864⟩,⟨Z2136,Z7831,Z2136,Z2136⟩,(R Z4031 u76 76),(R Z5281 u107 107)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z6952,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z4711,Z5406⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5609 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z7413 u28 28) u80 80),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2885,(R Z4879 u76 76)⟩,⟨⟨Z632,Z5729,Z632,Z632⟩,⟨(R u103 Z1911 103),(R Z7701 u31 31),(R u103 Z1911 103),(R u103 Z1911 103)⟩,Z3353,Z5033⟩,⟨⟨(R Z940 u20 20),(R Z6754 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2210 u171 171),(R Z4219 u107 107),(R Z5318 u107 107)⟩,⟨⟨(R u57 Z1245 57),(R Z7002 u31 31),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2564,(R (R Z4771 u76 76) u96 96),(R Z5438 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5641 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 Z1752 98),(R (R Z7457 u31 31) u80 80),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4927⟩,⟨⟨Z683,Z5766,Z683,Z683⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z7755 u28 28),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,Z3489,Z5212⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6808 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u48 Z2260 48),(R Z4371 u96 96),Z5353⟩,⟨⟨Z1322,(R Z7119 u31 31),Z1322,Z1322⟩,(R Z2661 u116 116),(R Z4797 u76 76),Z5468⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5512 u96 96) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1391,(R Z7254 u28 28),Z1391,Z1391⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z485,(R Z5678 u107 107),Z485,Z485⟩,⟨Z1827,Z7518,Z1827,Z1827⟩,(R u121 Z3048 121),Z4963⟩,⟨⟨Z811,(R Z5808 u107 107),Z811,Z811⟩,⟨Z2083,(R Z7790 u31 31),Z2083,Z2083⟩,Z3799,(R Z5259 u107 107)⟩,⟨⟨Z1079,(R Z6881 u116 116),Z1079,Z1079⟩,(R u63 (R u48 Z2404 48) 63),Z4543,(R Z5382 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5587 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7348,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u63 Z2836 63),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z551,Z5711,Z551,Z551⟩,⟨Z1877,Z7627,Z1877,Z1877⟩,(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),Z5015⟩,⟨⟨(R Z887 u20 20),Z5857,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),(R Z7844 u116 116),(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z4055,Z5288⟩,⟨⟨(R u7 Z1139 7),Z6965,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2518 57),(R (R Z4738 u76 76) u96 96),Z5413⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5617 u96 96) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1700 65),(R (R Z7435 u31 31) u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4890 u76 76)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5745,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1928,(R Z7730 u116 116),Z1928,Z1928⟩,Z3378,Z5049⟩,⟨⟨Z958,(R Z6764 u80 80),Z958,Z958⟩,Z2244,Z4241,Z5337⟩,⟨⟨(R u121 Z1270 121),(R Z7020 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R Z4775 u76 76) u107 107),(R Z5445 u107 107)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5653,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z7468 u80 80),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,(R u121 Z2961 121),Z4937⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5779,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7762 u28 28),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3505,Z5219⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6841 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z4391,Z5359⟩,⟨⟨(R (R Z1339 u94 94) u122 122),(R Z7134 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2665,(R Z4803 u76 76),(R Z5475 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5484,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z7164,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,Z2672,(R Z4810 u76 76)⟩,⟨⟨Z440,Z5661,Z440,Z440⟩,⟨(R Z1787 u39 39),(R Z7479 u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4943 u107 107)⟩,⟨⟨(R u7 Z716 7),Z5786,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2030,(R (R Z7768 u28 28) u116 116),Z2030,Z2030⟩,Z3546,(R Z5235 u96 96)⟩,⟨⟨Z1054,(R Z6849 u31 31),Z1054,Z1054⟩,Z2310,Z4411,Z5365⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5542 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1429 84),(R (R Z7263 u31 31) u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2764,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R (R Z492 u66 66) u76 76),Z5693,(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1838,(R Z7578 u28 28),Z1838,Z1838⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4977⟩,⟨⟨(R u65 Z843 65),Z5823,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2100 57),(R (R Z7796 u31 31) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3854,(R Z5268 u107 107)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6922 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u48 Z2459 48),(R Z4611 u107 107),(R Z5388 u107 107)⟩⟩,⟨⟨⟨Z270,(R Z5598 u96 96),Z270,Z270⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z7366 u31 31),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,Z2852,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z561,(R Z5719 u107 107),Z561,Z561⟩,⟨(R u103 Z1899 103),(R Z7653 u31 31),(R u103 Z1899 103),(R u103 Z1899 103)⟩,Z3317,(R Z5023 u107 107)⟩,⟨⟨Z899,Z5866,Z899,Z899⟩,⟨(R u98 Z2177 98),(R Z7852 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z4103,Z5304⟩,⟨⟨Z1202,Z6976,Z1202,Z1202⟩,(R u121 Z2544 121),(R Z4746 u76 76),Z5429⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5623 u96 96) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u98 Z1740 98),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2927 u116 116) u118 118),(R Z4896 u76 76)⟩,⟨⟨Z654,(R Z5755 u107 107),Z654,Z654⟩,⟨(R u98 Z1951 98),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3413,Z5198⟩,⟨⟨(R u84 Z1001 84),(R Z6787 u80 80),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u48 Z2249 48),Z4291,(R Z5344 u96 96)⟩,⟨⟨(R u121 Z1279 121),Z7049,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2620,(R Z4782 u76 76),(R Z5455 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1374,(R Z7198 u80 80),Z1374,Z1374⟩,Z2680,(R Z4820 u76 76)⟩,⟨⟨Z456,Z5669,Z456,Z456⟩,⟨(R u103 Z1803 103),(R (R Z7484 u80 80) u116 116),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u63 (R u57 Z3029 57) 63),Z4949⟩,⟨⟨(R u48 Z768 48),(R Z5793 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u48 Z2047 48),(R Z7779 u31 31),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3647,(R Z5242 u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6864,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4451 u96 96),(R Z5373 u107 107)⟩⟩,⟨⟨⟨Z163,Z5574,Z163,Z163⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R Z7298 u31 31) u80 80),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R (R Z2770 u118 118) u125 125),(R Z4845 u76 76)⟩,⟨⟨Z519,Z5698,Z519,Z519⟩,⟨Z1853,(R Z7592 u28 28),Z1853,Z1853⟩,(R u128 Z3103 128),(R Z4987 u96 96)⟩,⟨⟨(R u65 Z854 65),Z5829,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2126 121),Z7827,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3995 u76 76),Z5275⟩,⟨⟨Z1114,(R (R Z6936 u28 28) u80 80),Z1114,Z1114⟩,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z4695,Z5395⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z5605 u96 96),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7391,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2873 u87 87) u127 127),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z620,(R Z5723 u107 107),Z620,Z620⟩,⟨Z1905,(R Z7680 u116 116),Z1905,Z1905⟩,Z3326,(R Z5027 u107 107)⟩,⟨⟨Z908,Z6720,Z908,Z908⟩,Z2198,Z4191,(R Z5314 u96 96)⟩,⟨⟨Z1235,Z6985,Z1235,Z1235⟩,(R u121 Z2551 121),(R Z4768 u76 76),(R (R Z5434 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z5630 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u98 Z1746 98),(R (R Z7450 u28 28) u80 80),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R u57 Z2945 57),Z4921⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5759 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7751 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3427,Z5206⟩,⟨⟨(R u84 Z1010 84),(R (R Z6791 u80 80) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u48 Z2255 48),(R Z4319 u96 96),(R Z5349 u96 96)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7073 u31 31) u80 80),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2652,(R Z4794 u76 76),Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1388,(R (R Z7248 u28 28) u31 31),Z1388,Z1388⟩,Z2719,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z472,(R Z5675 u107 107),Z472,Z472⟩,⟨Z1824,Z7505,Z1824,Z1824⟩,(R u57 Z3033 57),(R Z4957 u107 107)⟩,⟨⟨(R u48 Z774 48),(R Z5804 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u103 Z2062 103),(R (R Z7785 u31 31) u116 116),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z3696,Z5247⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6874,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R (R Z2346 u110 110) u125 125),Z4523,Z5378⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z5579,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨Z1487,Z7338,Z1487,Z1487⟩,(R u63 Z2827 63),(R Z4853 u76 76)⟩,⟨⟨Z547,Z5703,Z547,Z547⟩,⟨Z1862,(R Z7596 u28 28),Z1862,Z1862⟩,(R (R Z3121 u116 116) u122 122),Z5000⟩,⟨⟨Z869,Z5853,Z869,Z869⟩,⟨Z2140,Z7834,Z2140,Z2140⟩,(R Z4039 u76 76),(R Z5282 u107 107)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z6955,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2507,(R Z4734 u76 76),Z5409⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R Z5612 u96 96),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z7421 u80 80) u116 116),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2888,(R Z4880 u76 76)⟩,⟨⟨Z635,Z5730,Z635,Z635⟩,⟨Z1914,(R Z7704 u31 31),Z1914,Z1914⟩,Z3355,Z5043⟩,⟨⟨(R u84 Z945 84),(R Z6755 u31 31),(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2212 u171 171),Z4223,Z5321⟩,⟨⟨(R u57 Z1248 57),(R Z7003 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z4772 u76 76),(R Z5439 u96 96)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5645 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 Z1755 98),(R (R Z7458 u31 31) u80 80),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2955 121),Z4933⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5774,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z7759 u28 28),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,Z3498,(R Z5213 u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6818,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u48 Z2261 48),Z4379,(R Z5354 u107 107)⟩,⟨⟨Z1328,(R (R Z7128 u28 28) u31 31),Z1328,Z1328⟩,(R Z2662 u116 116),(R Z4799 u76 76),Z5469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5518 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1392,(R (R Z7255 u28 28) u116 116),Z1392,Z1392⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R (R Z487 u66 66) u76 76),Z5681,(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨Z1828,(R Z7527 u28 28),Z1828,Z1828⟩,(R u121 Z3059 121),Z4964⟩,⟨⟨(R u1 Z814 1),(R Z5809 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R Z7791 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3800,Z5262⟩,⟨⟨Z1082,(R Z6886 u80 80),Z1082,Z1082⟩,(R u63 (R u48 Z2407 48) 63),Z4579,(R Z5384 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5589 u96 96) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7350,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2838,(R Z4860 u76 76)⟩,⟨⟨Z553,Z5712,Z553,Z553⟩,⟨Z1879,(R Z7630 u116 116),Z1879,Z1879⟩,(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),Z5016⟩,⟨⟨(R u84 Z891 84),Z5858,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z7845,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z4067,Z5289⟩,⟨⟨(R u7 Z1141 7),(R Z6969 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2535 121),(R Z4739 u76 76),Z5415⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5619 u96 96) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1701 65),(R Z7439 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4891 u76 76)⟩,⟨⟨(R Z650 u69 69),Z5747,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R Z7735 u28 28) u31 31),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,Z3382,Z5052⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6777 u116 116),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2245,Z4243,(R Z5340 u96 96)⟩,⟨⟨(R u121 Z1271 121),Z7021,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u98 Z2596 98),(R Z4776 u76 76),Z5446⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5654 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R Z7469 u80 80),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,(R u121 Z2962 121),(R Z4939 u96 96)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5780,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z7763 u28 28),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3506,Z5220⟩,⟨⟨Z1023,(R Z6843 u28 28),Z1023,Z1023⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z4399,Z5360⟩,⟨⟨(R (R Z1340 u94 94) u122 122),(R (R Z7135 u28 28) u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2667,(R (R Z4804 u76 76) u107 107),(R Z5476 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5485,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z7167,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2674,(R Z4811 u76 76)⟩,⟨⟨Z446,(R Z5663 u107 107),Z446,Z446⟩,⟨(R Z1788 u39 39),(R (R Z7481 u80 80) u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u57 Z3020 57),Z4946⟩,⟨⟨(R u7 Z720 7),(R Z5790 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u48 Z2041 48),(R Z7776 u31 31),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3613,(R (R Z5238 u96 96) u107 107)⟩,⟨⟨Z1056,(R Z6851 u31 31),Z1056,Z1056⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4427 u96 96),Z5369⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5549,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1435 84),Z7283,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2766 u118 118) u125 125),(R Z4841 u76 76)⟩,⟨⟨Z503,Z5694,Z503,Z503⟩,⟨(R u98 Z1845 98),(R (R Z7588 u28 28) u31 31),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4982 u96 96) u107 107)⟩,⟨⟨(R u65 Z845 65),Z5824,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2115 121),(R Z7821 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3866,Z5271⟩,⟨⟨Z1103,(R Z6923 u31 31),Z1103,Z1103⟩,(R u48 Z2461 48),Z4631,Z5391⟩⟩,⟨⟨⟨Z293,(R (R Z5599 u96 96) u107 107),Z293,Z293⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z7381 u116 116),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,(R u103 Z2854 103),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z564,(R Z5720 u107 107),Z564,Z564⟩,⟨(R u103 Z1900 103),(R Z7656 u31 31),(R u103 Z1900 103),(R u103 Z1900 103)⟩,Z3318,(R Z5024 u107 107)⟩,⟨⟨(R u84 Z901 84),Z5869,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2185 u110 110) u122 122),Z4107,Z5305⟩,⟨⟨(R Z1205 u20 20),Z6978,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2547 121),(R Z4747 u76 76),(R Z5431 u96 96)⟩⟩,⟨⟨⟨Z387,(R Z5627 u96 96),Z387,Z387⟩,⟨(R u98 Z1741 98),(R (R Z7446 u28 28) u80 80),(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R u57 Z2939 57),(R Z4898 u76 76)⟩,⟨⟨Z657,(R Z5756 u107 107),Z657,Z657⟩,⟨Z1954,(R (R Z7740 u28 28) u31 31),Z1954,Z1954⟩,Z3415,(R Z5199 u107 107)⟩,⟨⟨(R u84 Z1004 84),(R Z6788 u80 80),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2252,Z4301,(R Z5346 u96 96)⟩,⟨⟨(R u121 Z1280 121),(R Z7058 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2621,(R Z4787 u76 76),Z5456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5497,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1379,(R (R Z7200 u80 80) u116 116),Z1379,Z1379⟩,Z2683,(R Z4823 u76 76)⟩,⟨⟨Z457,Z5670,Z457,Z457⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7486 u80 80) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u63 (R u57 Z3030 57) 63),Z4950⟩,⟨⟨Z770,(R Z5794 u107 107),Z770,Z770⟩,⟨(R Z2053 u39 39),(R Z7781 u31 31),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z3661,(R Z5243 u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6865,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R (R Z2342 u110 110) u125 125),(R Z4455 u96 96),Z5374⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5575,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z7300 u80 80),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R Z2771 u125 125),(R Z4846 u76 76)⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z5699,(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u98 Z1855 98),(R Z7593 u28 28),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u128 Z3104 128),(R Z4988 u96 96)⟩,⟨⟨(R u65 Z856 65),Z5830,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2128 121),(R Z7828 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3999 u76 76) u96 96),(R Z5277 u107 107)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z6937 u31 31) u80 80),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z4699,Z5403⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5606 u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u1 Z1672 1),(R Z7393 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2878,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z621,Z5727,Z621,Z621⟩,⟨(R u103 Z1908 103),(R Z7693 u28 28),(R u103 Z1908 103),(R u103 Z1908 103)⟩,Z3351,Z5031⟩,⟨⟨(R Z915 u66 66),(R Z6738 u28 28),(R Z915 u66 66),(R Z915 u66 66)⟩,Z2202,Z4199,Z5316⟩,⟨⟨(R u57 Z1239 57),Z6988,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2556,(R Z4769 u76 76),(R Z5435 u96 96)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5638 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u98 Z1749 98),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u57 Z2946 57),Z4922⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5763,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u103 (R u71 Z2007 71) 103),(R (R Z7752 u28 28) u116 116),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,Z3445,(R Z5209 u96 96)⟩,⟨⟨(R u84 Z1013 84),Z6794,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2258,(R Z4335 u107 107),(R Z5350 u96 96)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7078 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2657,(R Z4795 u76 76),(R Z5464 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z5503,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1389,(R Z7252 u28 28),Z1389,Z1389⟩,Z2735,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z473,(R Z5676 u107 107),Z473,Z473⟩,⟨Z1825,Z7508,Z1825,Z1825⟩,(R u57 Z3034 57),Z4960⟩,⟨⟨(R u48 Z777 48),(R Z5805 u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z2068,(R Z7787 u31 31),Z2068,Z2068⟩,Z3756,(R Z5249 u107 107)⟩,⟨⟨Z1076,(R Z6876 u116 116),Z1076,Z1076⟩,Z2401,Z4535,Z5379⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1490,Z7339,Z1490,Z1490⟩,(R u63 Z2830 63),(R Z4856 u76 76)⟩,⟨⟨Z548,Z5705,Z548,Z548⟩,⟨(R Z1869 u116 116),(R Z7601 u31 31),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u63 Z3228 63),Z5010⟩,⟨⟨Z873,Z5854,Z873,Z873⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z7838 u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,(R Z4041 u76 76),(R Z5283 u107 107)⟩,⟨⟨(R u7 Z1132 7),(R Z6961 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2509 57),(R Z4735 u76 76),Z5410⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5614 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z7425 u31 31) u80 80),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2897,(R Z4881 u76 76)⟩,⟨⟨Z644,Z5741,Z644,Z644⟩,⟨(R Z1922 u69 69),Z7723,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3359,Z5045⟩,⟨⟨(R u84 Z947 84),Z6760,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2242,Z4231,Z5323⟩,⟨⟨(R u121 Z1265 121),(R Z7008 u31 31),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4773 u76 76),(R Z5440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5648 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z7459 u31 31) u80 80) u116 116),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,(R u121 Z2956 121),Z4934⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5775,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7760 u28 28),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3500,Z5214⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6830 u31 31),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2262,Z4383,Z5355⟩,⟨⟨(R (R Z1336 u94 94) u122 122),(R Z7132 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2663 u116 116),(R (R Z4800 u76 76) u96 96),Z5470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5519 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1393,(R Z7258 u31 31),Z1393,Z1393⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R (R Z488 u66 66) u76 76),Z5683,(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1835,(R Z7535 u31 31),Z1835,Z1835⟩,(R (R Z3069 u107 107) u127 127),(R Z4970 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5811 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2089 57),(R (R Z7792 u31 31) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3821,Z5263⟩,⟨⟨Z1088,(R Z6891 u28 28),Z1088,Z1088⟩,(R u63 (R u48 Z2411 48) 63),(R Z4591 u107 107),(R Z5385 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5590 u96 96),Z247,Z247⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7356 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u63 Z2840 63),(R Z4862 u76 76)⟩,⟨⟨Z555,Z5713,Z555,Z555⟩,⟨(R Z1893 u39 39),Z7631,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z5017⟩,⟨⟨(R u84 Z892 84),Z5860,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7846 u116 116),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,(R Z4071 u96 96),Z5290⟩,⟨⟨(R u7 Z1145 7),Z6970,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2538 121),(R (R Z4742 u76 76) u107 107),(R Z5418 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5620 u96 96) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),(R Z7440 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4892 u76 76)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5748,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7736 u28 28) u31 31),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3385,Z5054⟩,⟨⟨(R u84 Z997 84),(R (R Z6783 u28 28) u80 80),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2246,(R Z4263 u96 96),(R Z5341 u96 96)⟩,⟨⟨(R u121 Z1274 121),(R Z7025 u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4778 u76 76),Z5450⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5655,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R Z7470 u80 80),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,(R u121 Z2963 121),Z4940⟩,⟨⟨(R u7 Z707 7),Z5781,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R (R Z7764 u28 28) u116 116),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3519,(R Z5222 u96 96)⟩,⟨⟨Z1032,(R Z6844 u28 28),Z1032,Z1032⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z4403,Z5361⟩,⟨⟨Z1341,(R Z7141 u31 31),Z1341,Z1341⟩,Z2668,(R Z4807 u76 76),(R Z5478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5486,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z7192 u28 28) u80 80),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,Z2677,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨Z452,Z5664,Z452,Z452⟩,⟨Z1794,(R Z7482 u80 80),Z1794,Z1794⟩,(R u57 Z3021 57),Z4947⟩,⟨⟨(R u7 Z723 7),(R Z5791 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2042,(R Z7777 u31 31),Z2042,Z2042⟩,Z3642,(R Z5239 u96 96)⟩,⟨⟨Z1058,(R Z6852 u31 31),Z1058,Z1058⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4435 u96 96) u107 107),Z5370⟩⟩,⟨⟨⟨Z141,(R Z5553 u107 107),Z141,Z141⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z7288 u116 116),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R (R Z2767 u118 118) u125 125),(R Z4843 u76 76)⟩,⟨⟨Z514,Z5695,Z514,Z514⟩,⟨(R u98 Z1846 98),(R Z7590 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4985 u96 96)⟩,⟨⟨(R u65 Z847 65),Z5826,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2117 121),Z7823,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3868,Z5272⟩,⟨⟨Z1105,Z6926,Z1105,Z1105⟩,(R u48 Z2463 48),Z4639,Z5393⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z5603 u96 96),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z7389,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R u103 Z2857 103),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z599,(R Z5721 u107 107),Z599,Z599⟩,⟨Z1902,(R Z7657 u31 31),Z1902,Z1902⟩,Z3322,(R Z5025 u107 107)⟩,⟨⟨(R u84 Z903 84),Z6717,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2194,Z4111,Z5308⟩,⟨⟨(R u84 Z1221 84),Z6979,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2548 121),(R Z4748 u76 76),(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5628 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 Z1743 98),(R (R Z7448 u28 28) u80 80),(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u57 Z2940 57),(R Z4899 u76 76)⟩,⟨⟨Z663,(R Z5757 u107 107),Z663,Z663⟩,⟨(R u98 Z1957 98),(R Z7749 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3422,Z5200⟩,⟨⟨(R u84 Z1007 84),(R Z6789 u80 80),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u48 Z2253 48),Z4303,(R Z5347 u96 96)⟩,⟨⟨Z1288,(R Z7059 u31 31),Z1288,Z1288⟩,Z2623,(R (R Z4790 u76 76) u107 107),Z5459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5499,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1385,(R Z7217 u28 28),Z1385,Z1385⟩,(R Z2689 u20 20),(R Z4824 u76 76)⟩,⟨⟨Z459,(R Z5672 u107 107),Z459,Z459⟩,⟨Z1818,(R (R Z7488 u80 80) u116 116),Z1818,Z1818⟩,(R u63 (R u57 Z3031 57) 63),(R Z4953 u96 96)⟩,⟨⟨(R u48 Z771 48),(R Z5802 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u103 Z2057 103),(R Z7783 u31 31),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3663,(R Z5244 u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6867 u116 116),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R (R Z2344 u110 110) u125 125),(R Z4459 u96 96),Z5376⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5577,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z7322 u28 28),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,Z2825,(R Z4847 u76 76)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5700,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u98 Z1857 98),(R Z7594 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3107,(R Z4989 u96 96)⟩,⟨⟨Z859,Z5832,Z859,Z859⟩,⟨(R Z2131 u107 107),(R Z7830 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z4027 u76 76),(R Z5280 u107 107)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6943 u80 80),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z4703,Z5404⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5608 u96 96) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7396,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2884,(R Z4877 u76 76)⟩,⟨⟨Z631,Z5728,Z631,Z631⟩,⟨(R u103 Z1909 103),(R Z7699 u31 31),(R u103 Z1909 103),(R u103 Z1909 103)⟩,Z3352,Z5032⟩,⟨⟨Z917,Z6744,Z917,Z917⟩,Z2207,Z4211,Z5317⟩,⟨⟨(R u57 Z1242 57),(R Z6998 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2560,(R Z4770 u76 76),(R Z5437 u96 96)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5639 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 Z1750 98),(R (R Z7456 u31 31) u80 80),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u57 Z2947 57),(R Z4924 u96 96)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5764,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z7753 u28 28),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,Z3446,Z5211⟩,⟨⟨(R u84 Z1017 84),Z6795,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u48 Z2259 48),Z4359,Z5352⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7097 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2660 u116 116),(R Z4796 u76 76),Z5467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1390,(R Z7253 u28 28),Z1390,Z1390⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨Z476,(R Z5677 u107 107),Z476,Z476⟩,⟨Z1826,Z7515,Z1826,Z1826⟩,(R u121 Z3046 121),Z4962⟩,⟨⟨(R u48 Z778 48),(R Z5807 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7788 u31 31),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z3794,Z5258⟩,⟨⟨Z1077,(R Z6879 u116 116),Z1077,Z1077⟩,(R u48 Z2402 48),Z4539,Z5380⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7340,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2832,(R Z4857 u76 76)⟩,⟨⟨Z550,Z5709,Z550,Z550⟩,⟨Z1871,Z7615,Z1871,Z1871⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z5012 u107 107)⟩,⟨⟨Z882,Z5855,Z882,Z882⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7843,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R Z4043 u76 76),Z5287⟩,⟨⟨(R u7 Z1135 7),Z6964,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2512 57),(R Z4736 u76 76),Z5412⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5615 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1698 65),(R Z7431 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4889 u76 76)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5744,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1924,Z7724,Z1924,Z1924⟩,Z3375,Z5047⟩,⟨⟨(R u84 Z952 84),(R Z6762 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u48 Z2243 48),Z4235,Z5324⟩,⟨⟨(R u121 Z1268 121),Z7016,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z4774 u76 76),(R Z5441 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5650 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z7460 u31 31) u80 80),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,(R u121 Z2957 121),Z4935⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5777,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z7761 u28 28) u116 116),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3501,Z5218⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z6839 u28 28) u31 31),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2282,(R Z4387 u107 107),Z5358⟩,⟨⟨(R (R Z1337 u94 94) u122 122),(R Z7133 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2664 u116 116),(R Z4801 u76 76),Z5471⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5522,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1422 84),(R Z7261 u31 31),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2758,(R Z4838 u76 76)⟩,⟨⟨(R (R Z490 u66 66) u76 76),Z5684,(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1836,(R Z7536 u31 31),Z1836,Z1836⟩,Z3071,Z4971⟩,⟨⟨(R u1 Z823 1),(R Z5812 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),(R Z7793 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3823,Z5265⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6892 u31 31),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u63 Z2413 63),(R Z4599 u107 107),(R Z5386 u107 107)⟩⟩,⟨⟨⟨Z267,(R Z5593 u96 96),Z267,Z267⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7358 u28 28),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u63 Z2843 63),(R Z4865 u76 76)⟩,⟨⟨Z557,Z5715,Z557,Z557⟩,⟨(R Z1897 u39 39),Z7636,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u128 (R u126 Z3301 126) 128),Z5018⟩,⟨⟨(R u84 Z894 84),Z5863,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 Z2164 98),Z7847,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z4079,Z5300⟩,⟨⟨Z1182,(R Z6972 u28 28),Z1182,Z1182⟩,(R u121 Z2541 121),(R Z4743 u76 76),(R Z5422 u107 107)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5621 u96 96) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1704 65),(R (R Z7442 u80 80) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u128 Z2912 128),(R Z4894 u76 76)⟩,⟨⟨Z652,Z5750,Z652,Z652⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R Z7737 u28 28) u31 31),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,Z3386,Z5193⟩,⟨⟨(R u84 Z998 84),(R (R Z6784 u31 31) u80 80),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u48 Z2247 48),Z4265,(R Z5342 u96 96)⟩,⟨⟨(R u121 Z1276 121),(R Z7036 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,(R Z4779 u76 76),Z5452⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5659,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1765,(R Z7471 u80 80),Z1765,Z1765⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4941⟩,⟨⟨(R u7 Z710 7),Z5783,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z7766 u28 28) u116 116),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3524,(R Z5226 u107 107)⟩,⟨⟨Z1044,(R Z6845 u28 28),Z1044,Z1044⟩,(R (R Z2294 u76 76) u112 112),Z4407,Z5363⟩,⟨⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R Z7143 u31 31) u116 116),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,Z2669,(R Z4808 u76 76),(R Z5479 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19606 ok19606)
