import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348770959367) (lf 90169885802516) (lf 57349)) (node (lf 57727649128457) (lf 125354795368476) (lf 999917876880851032) (lf 57727649128457)) (node (lf 119860593516682) (lf 14227783764) (lf 119860593516682) (lf 119860593516682)) (node (lf 811059) (lf 1130522264866586662) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 116553870114827) (lf 7305766419586253045782) (lf 106507)) (node (lf 3691421747) (lf 15301640232) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 138002266234954) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 1130534361642156102) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1026930675532202056) (lf 107764488110112) (lf 1220629)) (node (lf 12953559213) (lf 125351037157428) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 137998105182220) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 999889286357303304) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651824268) (lf 15436177510) (lf 855775195645329446) (lf 990895282651824268)) (node (lf 125908377182341) (lf 900822187169611834) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 138001997414426) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 7305577262904345001996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597573) (lf 1116978477548142603) (lf 882786895388737556) (lf 1597573)) (node (lf 837764100167843978) (lf 109955995041832) (lf 7969885260326791331908) (lf 837764100167843978)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 138000118644778) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 425995) (lf 93461307195418) (lf 774698310208405636)) (node (lf 34638307581975) (lf 109962706092076) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1103475376321282056) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 138003205652568) (lf 3178761) (lf 3178761))) (node (node (lf 10256632915856606773254) (lf 116557561544788) (lf 118754235842592) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 15435874356) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738332016672) (lf 1130496974890811412) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 828759097586614280) (lf 3375413) (lf 3375413))) (node (node (lf 122058542669974) (lf 1008892084880736284) (lf 101166479114282) (lf 122058542669974)) (node (lf 98531217821735768159698950) (lf 136351925076026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273269289) (lf 134703462531104) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 891789696731136012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 125351036780555) (lf 972858889278717972) (lf 1409392645)) (node (lf 103915728511117) (lf 100062672109608) (lf 972886378143219782) (lf 103915728511117)) (node (lf 16040845519) (lf 15435874390) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 138002266783818) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 999890383049900058) (lf 1302667)) (node (lf 105015642841255) (lf 9150611975841031946284) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930377) (lf 1103503963624030216) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 7305577260705321746440) (lf 3293455) (lf 3293455))) (node (node (lf 12416360585) (lf 136348770959446) (lf 909823892758544432) (lf 12416360585)) (node (lf 106115624304824) (lf 8412616117599299239990) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789635) (lf 137998775877654) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 8191210127429340741640) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 819740901202378780) (lf 855780693203468336) (lf 12013854883)) (node (lf 44535120453641) (lf 125357211287616) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 16443179172) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506539) (lf 765702106002046988) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 981879282806915083) (lf 765702106673135638) (lf 319495)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 1035951066711900256) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 1103490773510832196) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 1116994971498381370) (lf 93469494558752) (lf 5436219409)) (node (lf 34638576115739) (lf 105560230330420) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820241098) (lf 137998104789004) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326235) (lf 909801896485797896) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 7453250308979743342630) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1103503964563554326) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 972852292208951304) (lf 3342667) (lf 3342667))) (node (node (lf 56628540153895) (lf 981870486714236956) (lf 909834889216999492) (lf 56628540153895)) (node (lf 119310502125765) (lf 119860189937736) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 11006861416) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 855760900383555596) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548869) (lf 85771235524636) (lf 855765297221812244) (lf 548869)) (node (lf 1400875) (lf 136349911810076) (lf 891817185193279550) (lf 1400875)) (node (lf 7315529803) (lf 8412724220483030745172) (lf 7315529803) (lf 7315529803)) (node (lf 2056437) (lf 1130534359494672422) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 119852807651339) (lf 891795194960723990) (lf 1155211)) (node (lf 12282388643) (lf 94565113954348) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1103463281693196296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 1130522267282505802) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122309) (lf 13422878792) (lf 104458973855776) (lf 46732801122309)) (node (lf 35738356244535) (lf 1026940568519524404) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373598) (lf 1130525561656688652) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260715) (lf 7010510420318724866056) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 868363) (lf 8191246172719034187814) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 954865382698156090) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 138003608223770) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 8191020978444014092300) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 10470121500) (lf 972858889278324756) (lf 1597575)) (node (lf 59926672416781) (lf 125351036878888) (lf 107759119499332) (lf 59926672416781)) (node (lf 7449747535) (lf 1117012562409111638) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 1130514568956166192) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 900819990092513334) (lf 108856349032474) (lf 647185)) (node (lf 11437512784544503578662) (lf 954857686116761644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 138001058430984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 5534653800828964536328) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 14228185172) (lf 101166211170342) (lf 84023517546408279781031942)) (node (lf 105565935550622) (lf 7379535399074901999670) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095064) (lf 1130507970007253012) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506485) (lf 855785093397463048) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293649) (lf 10469310492) (lf 909820588586516522) (lf 53330676293649)) (node (lf 927851487757353094) (lf 109964048269376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500509225) (lf 16844980256) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457381) (lf 76972793479180) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 327687) (lf 82465519779862) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 12482723880) (lf 999910174259544138) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 1008926170412744794) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 134705074077790) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 12214919222) (lf 96762392346650) (lf 1695903)) (node (lf 7010591510958326464662) (lf 11543593004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554312) (lf 1103512759717183496) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227925) (lf 828744803935240200) (lf 3227925) (lf 3227925))) (node (node (lf 101165137297544) (lf 1008926172627337306) (lf 12349374544) (lf 101165137297544)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 7969876220142187741192) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 837755299711893532) (lf 972874282441506864) (lf 125905692565667)) (node (lf 48933703852101) (lf 136352327729216) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 138001461313598) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 972867688861466636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 8191102048734865047574) (lf 1368199)) (node (lf 35737416622125) (lf 14227767336) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623812) (lf 15033253984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007725) (lf 134703328395332) (lf 1007725) (lf 1007725))) (node (node (lf 96766755176584) (lf 954868679756480523) (lf 11006705696) (lf 96766755176584)) (node (lf 11585104751532957909018) (lf 1008916274136809524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853149) (lf 1130494775330652172) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 891787497707929608) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 125351439925259) (lf 855785095410728998) (lf 15944730714125)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 972852293282758664) (lf 3211601) (lf 3211601))) (node (node (lf 88859811084653856798556166) (lf 1116978477548617756) (lf 107764488405060) (lf 88859811084653856798556166)) (node (lf 118760746303684) (lf 123158724870216) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973843120) (lf 1130496976098770982) (lf 15973843120) (lf 15973843120)) (node (lf 3187075) (lf 909804095912099852) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 900805696709787676) (lf 81369229377556) (lf 286739)) (node (lf 90067113590792198824411146) (lf 954857684640038952) (lf 972881979022901310) (lf 90067113590792198824411146)) (node (lf 7315480589) (lf 8486529211176512684116) (lf 7315480589) (lf 7315480589)) (node (lf 2056439) (lf 1130507971483648042) (lf 2056439) (lf 2056439))) (node (node (lf 24740957921293) (lf 125351036878859) (lf 909809595080851478) (lf 24740957921293)) (node (lf 837769598262853778) (lf 8412535047308448284716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232641372183) (lf 137997836304392) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 134704670638160) (lf 3293443) (lf 3293443))) (node (node (lf 14295408787) (lf 116557561380948) (lf 108857020432416) (lf 14295408787)) (node (lf 34638576148511) (lf 1026943867054456884) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1103464382010146836) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8191102041038283653128) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 16643981323) (lf 91266445082662) (lf 4228112411)) (node (lf 47833655337027) (lf 12482953274) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108012517094375590) (lf 16845668384) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539291) (lf 675616915288408076) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 100064618266664) (lf 101165002719252) (lf 1335443)) (node (lf 1351139265060642828) (lf 426024) (lf 7969903275824812474438) (lf 1351139265060642828)) (node (lf 6375989319) (lf 123152416637014) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 138000521297968) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 100064618528822) (lf 93469494558746) (lf 385055)) (node (lf 101717107957927) (lf 94565114232876) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 891787500862357512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244301) (lf 7010393326728413020168) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 123154362794070) (lf 91270471811110) (lf 100615985488019)) (node (lf 1441187619047604256) (lf 8412553067204515938358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 1103500665894404116) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 101164197216264) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 819740897712701468) (lf 972870984980430890) (lf 1335331)) (node (lf 1035941177349128326) (lf 116561118134336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930565173291) (lf 16442523680) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408231) (lf 101164465258508) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 94561490010123) (lf 82468741005334) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 954873077803057192) (lf 999910174930747466) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 126458467762266) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267224) (lf 1130512370872401982) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731789) (lf 102263910219834) (lf 12348882970) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 1008906378532012084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 666609718919331852) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 7453160220494521352200) (lf 3277079) (lf 3277079))) (node (node (lf 118759605059720) (lf 1117012563684425818) (lf 999907979934023750) (lf 118759605059720)) (node (lf 6644342851) (lf 116560447045686) (lf 6644342851) (lf 6644342851)) (node (lf 107598678076773038304280644) (lf 138001058545686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 891787498379329544) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284114751620) (lf 864776897476165660) (lf 882809992917844030) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 134703731736650) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 828755799320117260) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205138888510980100) (lf 94567328989228) (lf 765694405394120726) (lf 9740205138888510980100)) (node (lf 11215841098488869093392) (lf 136347495612456) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 15301689444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056381) (lf 1130514570432561222) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 12886007872) (lf 101166478606368) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 116554004594740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008927827197329564) (lf 138001058463756) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277089) (lf 747687707224096776) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 15301640199) (lf 101166210482214) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 126456051843126) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 16845668378) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 666609712812425228) (lf 3375445) (lf 3375445))) (node (node (lf 127005875298467) (lf 9150566931048665137180) (lf 999907981276201030) (lf 127005875298467)) (node (lf 118760746287240) (lf 126457259802696) (lf 118760746287240) (lf 118760746287240)) (node (lf 1007735) (lf 101166210834470) (lf 1007735) (lf 1007735)) (node (lf 3416479) (lf 76972793921548) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 1008892084880637963) (lf 747678904554356756) (lf 1106053)) (node (lf 102815948431523) (lf 94565113888808) (lf 972881980096708670) (lf 102815948431523)) (node (lf 1495254455284219972) (lf 9150621005030519259220) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2056419) (lf 138000118448170) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 9329000500) (lf 972859989864153110) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 137999716253704) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 16845176912) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 1026937272601968724) (lf 999910174259494944) (lf 14295408773)) (node (lf 11732412989545260630046) (lf 1035953265466703924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 134701181468692) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 7231889363602151653384) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 819740897712603164) (lf 8781650069469870669862) (lf 6375858207)) (node (lf 56630687948871) (lf 123157785346106) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 16443179040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 765688905285713932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 9060401192) (lf 8191246162823429537812) (lf 1089541)) (node (lf 95119232770189) (lf 100061329932328) (lf 972886377069412422) (lf 95119232770189)) (node (lf 14966972619) (lf 125351439925334) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 107764488560708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 1008906381149601846) (lf 101166210138138) (lf 1187979)) (node (lf 135802505339063) (lf 8486511174787770613804) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272277) (lf 134699301863432) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 630578721601978376) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 126453166162006) (lf 909820594223661098) (lf 14563860629)) (node (lf 106115691421873) (lf 7379562420672666271798) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 137998642249748) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7231979435594699227144) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 7379517370382741323804) (lf 101166881570864) (lf 11476967587)) (node (lf 57729259987013) (lf 8412724209487914467392) (lf 57729259987013) (lf 57729259987013)) (node (lf 58830516477995) (lf 137999850700838) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309929) (lf 909804095509102604) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 855766396733489174) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 1117002666804314152) (lf 999917871512141912) (lf 7449485359)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 1130522266477199422) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 1026922978950807610) (lf 118753162035226) (lf 3288473609)) (node (lf 16711622839) (lf 12214255668) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 134699569856524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 74768938385416) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 1026943867054456843) (lf 999917875538673752) (lf 50031738707987)) (node (lf 13356277955) (lf 12214517814) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418583777348) (lf 1130514567211335702) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342663) (lf 8781541966586139164680) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 999903583229689918) (lf 1368103)) (node (lf 57729796874249) (lf 1117002666804428872) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833871) (lf 134704671260760) (lf 61030076833871) (lf 61030076833871)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004101) (lf 102263909990452) (lf 855785094336987158) (lf 13490004101)) (node (lf 11879686289) (lf 1026943867054456872) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 16643981418) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 1103503967784779846) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 109960223178824) (lf 891809487940616224) (lf 14161191059)) (node (lf 1126004372998078634) (lf 1117009263874179124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690001999) (lf 1130512367516958732) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 882795696045457416) (lf 3260711) (lf 3260711))) (node (node (lf 103364630315148) (lf 126453166194790) (lf 1071957877524906022) (lf 103364630315148)) (node (lf 125908377182403) (lf 7379562422871689527354) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798918) (lf 138000520839194) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 6493920523659648335884) (lf 3490133) (lf 3490133))) (node (node (lf 126456052375686) (lf 123155772080156) (lf 972888582535184458) (lf 126456052375686)) (node (lf 58829979639883) (lf 1026937269984608340) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007715) (lf 1130512369261789222) (lf 1007715) (lf 1007715)) (node (lf 3539325) (lf 675621309711040532) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 90117) (lf 1105931) (lf 747678904554307604) (lf 90117)) (node (lf 1333122667527872550) (lf 126454307012636) (lf 118759604682840) (lf 1333122667527872550)) (node (lf 119860392116362) (lf 981901274113589332) (lf 119860392116362) (lf 119860392116362)) (node (lf 679987) (lf 1103503965637296166) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 116557561364532) (lf 855766397941694486) (lf 221195)) (node (lf 3959857203) (lf 15435874344) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 138004682154094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 134703731048522) (lf 3187075) (lf 3187075))) (node (node (lf 46732801122323) (lf 1035937874518523976) (lf 12348686368) (lf 46732801122323)) (node (lf 12953559197) (lf 7114244148) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 1103500665357533196) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 90169081135112) (lf 3522857) (lf 3522857))) (node (node (lf 990895282651824268) (lf 136347495776267) (lf 7453376409769309945894) (lf 990895282651824268)) (node (lf 1026937276696404162) (lf 109963645616186) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 127008828350631) (lf 138002265882650) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227993) (lf 7453151215494289850380) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 891794094777696276) (lf 1138823)) (node (lf 102266058326154) (lf 116553870114856) (lf 891820485338775620) (lf 102266058326154)) (node (lf 5436465227) (lf 1008926169741606998) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 1138740) (lf 12348293146) (lf 774704907479523466)) (node (lf 65425170161703) (lf 954857684774584364) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1130496974085505032) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 138003608305758) (lf 3211529) (lf 3211529))) (node (node (lf 10256777031044682629126) (lf 1117009263874179083) (lf 122052770775072) (lf 10256777031044682629126)) (node (lf 864796144299327646) (lf 136347495776308) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401054597152) (lf 1130500273425743892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 7010555456314998652936) (lf 3391797) (lf 3391797))) (node (node (lf 53328528793629) (lf 1026906483658653724) (lf 7453340383171314171946) (lf 53328528793629)) (node (lf 127007083520195) (lf 7822320312737077985344) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 138001997414432) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 909804095509053452) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 126452897726504) (lf 81370840432660) (lf 4630683653)) (node (lf 130304007577741) (lf 12214255656) (lf 999907975907491910) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 868438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 16443179088) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 101166478606362) (lf 1695883)) (node (lf 100617327796375) (lf 125355869110316) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 1130525561388253192) (lf 15101272265) (lf 15101272265)) (node (lf 3326223) (lf 666607517010395144) (lf 3326223) (lf 3326223))) (node (node (lf 14563844233) (lf 1106006) (lf 96768029950000) (lf 14563844233)) (node (lf 106115624304816) (lf 900819988146356278) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789603) (lf 134701181485078) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 855758702970912776) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 9150404801462079504412) (lf 891809488611885104) (lf 15235080355)) (node (lf 57730333745223) (lf 1035933474525855808) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 12349374587) (lf 1941613) (lf 1941613)) (node (lf 3539307) (lf 101166076755980) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 981879286095626284) (lf 828753600967917590) (lf 581639)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9150621011627589025888) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 1130512371275055172) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 12483354682) (lf 108862657576992) (lf 9731940489)) (node (lf 34638576050203) (lf 12885426228) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 134701181403148) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375389) (lf 74772159610888) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 15033491552) (lf 8191120071929467584550) (lf 1286173)) (node (lf 14161600707) (lf 1008906379203444790) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1130525562327777302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 999873890375827464) (lf 3457357) (lf 3457357))) (node (node (lf 30239724199971) (lf 1008892084881113116) (lf 107764488208452) (lf 30239724199971)) (node (lf 110514274869385) (lf 8486511190180933402696) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902862) (lf 16845668456) (lf 16040902862) (lf 16040902862)) (node (lf 3473785) (lf 855760901994168332) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 819740903416971292) (lf 882786895388688404) (lf 155659)) (node (lf 58827831877675) (lf 94561490010152) (lf 7969885257028256448574) (lf 58827831877675)) (node (lf 5436432397) (lf 8486511196778003169364) (lf 5436432397) (lf 5436432397)) (node (lf 2007267) (lf 1130500274902138922) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 119856096297012) (lf 8191246163922941165590) (lf 1400971)) (node (lf 12282388627) (lf 1116987273641361452) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1103464381204840456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 1130525565817438282) (lf 3252619) (lf 3252619))) (node (node (lf 10182836931262867980292) (lf 13422362635) (lf 972881979022753824) (lf 10182836931262867980292)) (node (lf 35738356244527) (lf 119853881704500) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 134699570495500) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7305658325498614562824) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 1138794) (lf 891803992664358950) (lf 4228128799)) (node (lf 1026937276495052932) (lf 9150539925943575281722) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846534) (lf 16845176858) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440987) (lf 666609717644263436) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 94560953106443) (lf 828753600833699860) (lf 1204363)) (node (lf 1351106279510458380) (lf 126450682724392) (lf 972885278631592004) (lf 1351106279510458380)) (node (lf 5302214727) (lf 14630469718) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 138000521101360) (lf 958549) (lf 958549))) (node (node (lf 253963) (lf 954863185621057590) (lf 111055640723482) (lf 253963)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 1130507969201946632) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 630578716367486984) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 14227767307) (lf 909818395200405542) (lf 10671546515)) (node (lf 105015844192414) (lf 837769592020877366) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101313244) (lf 1103489670777962516) (lf 15101313244) (lf 15101313244)) (node (lf 3522869) (lf 882806691161735176) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 774704904928591900) (lf 8191264189316566958122) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 8265096213702441074752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 134704670638112) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506533) (lf 90169348980748) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 1105960) (lf 747680004065935382) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 105558888153128) (lf 111057654382666) (lf 8707655931444491223180)) (node (lf 6510223433) (lf 123159932829786) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164312) (lf 138003608961118) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 927828394321723526) (lf 12214951990) (lf 104465953177626) (lf 927828394321723526)) (node (lf 9076653869361651925158) (lf 136350985551916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130534357481406472) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7010438362724686807048) (lf 3162391) (lf 3162391))) (node (node (lf 118757323341960) (lf 1026940571136852058) (lf 118759605174360) (lf 118757323341960)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 59930430972003) (lf 1130496975025029142) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522881) (lf 8191237149027105013768) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565637) (lf 9150422815860589019164) (lf 96764003221552) (lf 125905692565637)) (node (lf 57729796874309) (lf 954873077937373256) (lf 57729796874309) (lf 57729796874309)) (node (lf 893029) (lf 134703329083460) (lf 893029) (lf 893029)) (node (lf 3309935) (lf 828753600296828940) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 1026915282369413164) (lf 747680008495218710) (lf 1630343)) (node (lf 35737416622121) (lf 119852807929896) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 136354475212896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 1103500669115629636) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1204243) (lf 105562176667712) (lf 101166210138144) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1026930672914726964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 74772159660040) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 125353654567012) (lf 882806693175001126) (lf 18143888187405)) (node (lf 1613893) (lf 1026920777712959542) (lf 1613893) (lf 1613893)) (node (lf 57731273482311) (lf 16441933850) (lf 57731273482311) (lf 57731273482311)) (node (lf 3244369) (lf 999873891047030792) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120682653817520134) (lf 10469687324) (lf 909835988728627270) (lf 88859811120682653817520134)) (node (lf 110514207752328) (lf 1026930673317609544) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973843120) (lf 1130500274633703462) (lf 15973843120) (lf 15973843120)) (node (lf 3219847) (lf 8191264172823892541452) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 954848892238331932) (lf 972858889278275604) (lf 548883)) (node (lf 90068884478223274941366282) (lf 94563771711528) (lf 999903577189777470) (lf 90068884478223274941366282)) (node (lf 7315529797) (lf 1026937270387376212) (lf 7315529797) (lf 7315529797)) (node (lf 2023651) (lf 1130511270018580522) (lf 2023651) (lf 2023651))) (node (node (lf 1946296333) (lf 125353654517812) (lf 972859988790345750) (lf 1946296333)) (node (lf 169332575739954) (lf 100067101294636) (lf 169332575739954) (lf 169332575739954)) (node (lf 65427317907479) (lf 134699301470216) (lf 65427317907479) (lf 65427317907479)) (node (lf 3318163) (lf 134705073340496) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 981901276328181844) (lf 108858631045152) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 123152416636980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018385) (lf 137998641610772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 747672311913824264) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 16644137080) (lf 8191327237512327004198) (lf 6375596059)) (node (lf 47834058006599) (lf 8265123232001670463546) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 137999849668640) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211615) (lf 675616916899020812) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 7305793440084505690132) (lf 1597587)) (node (lf 97318390292645) (lf 837769590141796392) (lf 8191264204709729747014) (lf 97318390292645)) (node (lf 7449731143) (lf 1117015860944044118) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 1130534360165761072) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 100064886964278) (lf 96768029491226) (lf 647199)) (node (lf 101717107957911) (lf 11543429164) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 1103490769484300296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260685) (lf 7305541231908302716936) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 123151745466379) (lf 792727003911815210) (lf 819742003734659206)) (node (lf 175926223028272) (lf 837769593363054646) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1103503964429336596) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 972878683709308936) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 85769020932124) (lf 855785096081817648) (lf 2886000675)) (node (lf 1646665) (lf 105560230510656) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 16845176864) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457383) (lf 855760899175350284) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074183301) (lf 94567328546860) (lf 999881586956779542) (lf 11074183301)) (node (lf 3288719403) (lf 1008916274136809512) (lf 1071967769371410506) (lf 3288719403)) (node (lf 6107603027) (lf 1117012562409242714) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 1130514569895690302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 999903577189629978) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1026920777309929524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 1130484879725854732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 675614716265152520) (lf 3293463) (lf 3293463))) (node (node (lf 118759605043336) (lf 14630838362) (lf 999910178957279306) (lf 118759605043336)) (node (lf 5033746499) (lf 981884780365398070) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418583777378) (lf 1130507970141470742) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227975) (lf 7969885227341442498568) (lf 3227975) (lf 3227975))) (node (node (lf 125355399856260) (lf 105563585773596) (lf 891817192172601406) (lf 125355399856260)) (node (lf 57729259970569) (lf 116561655005256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 138002266619978) (lf 1941677) (lf 1941677)) (node (lf 3391859) (lf 7453250294686092181516) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987273641295883) (lf 765694407004733462) (lf 79791760605864921497911300)) (node (lf 11215908654132681342992) (lf 704552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 136354743648356) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 134703462613062) (lf 2007277) (lf 2007277))) (node (node (lf 5570224147) (lf 12885426187) (lf 909820588183601184) (lf 5570224147)) (node (lf 1126004373065261234) (lf 1026937269984591924) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 765702105733611528) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305586188) (lf 15301927012) (lf 972878685722574886) (lf 1279039888305586188)) (node (lf 6778691653) (lf 1116992771199942710) (lf 6778691653) (lf 6778691653)) (node (lf 56631493189671) (lf 137999849668634) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 738671712144621580) (lf 3391829) (lf 3391829))) (node (node (lf 100066766635142) (lf 119857237147676) (lf 108864000032838) (lf 100066766635142)) (node (lf 1663051) (lf 13422641224) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 138001058676774) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 8191327223218675843084) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 765693303332274196) (lf 1138821)) (node (lf 837764100167843978) (lf 1116987273641295912) (lf 999903577860980798) (lf 837764100167843978)) (node (lf 1495254455284219916) (lf 126458065109076) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 2056403) (lf 1130522265135022122) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 136347495333899) (lf 999881587628425238) (lf 95118293082253)) (node (lf 34638307680295) (lf 8412616112101741101100) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 747672312786239496) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 1103503968992739416) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 111057654333472) (lf 117108525670533)) (node (lf 106115691405495) (lf 125351439925300) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 137999716352020) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244337) (lf 7305676339897124077576) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 837755296490520604) (lf 7010555475006696325162) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 125356808634426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 16845832224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408225) (lf 101164465209356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 119856096297000) (lf 891794097059708948) (lf 872488965)) (node (lf 103915728511141) (lf 1008906378532012072) (lf 999907975236288582) (lf 103915728511141)) (node (lf 16040714443) (lf 1117018059967332438) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 134703463465030) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 1008906378532012043) (lf 855775192826560538) (lf 1187975)) (node (lf 101717107859607) (lf 1008900881645305900) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026697) (lf 137997836746760) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 666607513386516488) (lf 3211535) (lf 3211535))) (node (node (lf 12416376969) (lf 7114244107) (lf 93469494870058) (lf 12416376969)) (node (lf 106115691389105) (lf 8265006136212335362102) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 1130534358286712852) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 7305766411889671651336) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 7822239228152575868956) (lf 999900284157935664) (lf 12013838499)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 134701584252970) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 76971182915596) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 891795194289324054) (lf 1105927)) (node (lf 3154468903) (lf 13422362664) (lf 1071975465952804952) (lf 3154468903)) (node (lf 14295916691) (lf 1026943867457142880) (lf 14295916691) (lf 14295916691)) (node (lf 136905573990584) (lf 1130525565012131902) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5435957257) (lf 1035930178205564986) (lf 999917870841004058) (lf 5435957257)) (node (lf 16711688377) (lf 102261695397940) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 137998104739852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 855758700152045576) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1035951068658057312) (lf 122056797388894) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 981884781439172662) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 134700241387542) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 909801896888844296) (lf 3457353) (lf 3457353))) (node (node (lf 30239321546787) (lf 8412670146501176623132) (lf 104465953521726) (lf 30239321546787)) (node (lf 57730333745161) (lf 13422477384) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 134705073913950) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 101164465651724) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490069641) (lf 105557411659787) (lf 101165136740374) (lf 13490069641)) (node (lf 12953460881) (lf 1117015860944044072) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 137998776573974) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 1130525565549002822) (lf 1941693) (lf 1941693))) (node (node (lf 12013723795) (lf 981894679258415176) (lf 96762392346656) (lf 12013723795)) (node (lf 12953559227) (lf 14227767348) (lf 12953559227) (lf 12953559227)) (node (lf 105784551419033653416149022) (lf 1103492968776024076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 891802895300214792) (lf 3309863) (lf 3309863))) (node (node (lf 120956816359564) (lf 1117019160754192486) (lf 7305766428382346068006) (lf 120956816359564)) (node (lf 125908377215173) (lf 864793390150582330) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798886) (lf 16845832218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 828743704692031500) (lf 3539285) (lf 3539285))) (node (node (lf 26940786663433) (lf 8486529180390187106332) (lf 111063023288394) (lf 26940786663433)) (node (lf 58829979607107) (lf 1035944469373567060) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007699) (lf 1130514568285077542) (lf 1007699) (lf 1007699)) (node (lf 3383707) (lf 675621310113693716) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 85771235426332) (lf 765693303332225044) (lf 155653)) (node (lf 1333122667058085896) (lf 1116978477548781596) (lf 122058139566174) (lf 1333122667058085896)) (node (lf 981897982089117834) (lf 9150566961834990714964) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 1130525563401519142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 352267) (lf 9060401204) (lf 7969849206241004863510) (lf 352267)) (node (lf 3959873587) (lf 868392) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1103458883646619656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 138002265931850) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509573) (lf 109958276907019) (lf 122058139484192) (lf 46731190509573)) (node (lf 12684992669) (lf 136347495612468) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373646) (lf 1130522263121756172) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162411) (lf 6272640657369000624136) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 136348770959466) (lf 891803991053746214) (lf 1302559)) (node (lf 954873085387358340) (lf 954865381355978810) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941383) (lf 16844980250) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277145) (lf 666609716033650700) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204359) (lf 10470088732) (lf 909808493555613716) (lf 1204359)) (node (lf 1417261) (lf 5771788328) (lf 972885277557784644) (lf 1417261)) (node (lf 5436465223) (lf 1035947767908483158) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 1130507971886301232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 837769595577647158) (lf 104457765650458) (lf 774704907278172292)) (node (lf 65425170161687) (lf 8265096202707324796972) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769431) (lf 1130500272620437512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 1130534363252768862) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044238822162438) (lf 1117009265149542484) (lf 765703207124287526) (lf 10256777044238822162438)) (node (lf 105565935583414) (lf 868404) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025212121) (lf 134702523645972) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424565) (lf 792708306576998408) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293663) (lf 85769020833820) (lf 891806190077001770) (lf 53330676293663)) (node (lf 127007486189767) (lf 8265042170506912530496) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738601) (lf 138002265882656) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391845) (lf 76971182866444) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 9329000488) (lf 972858890352525332) (lf 9463472261)) (node (lf 130303739076749) (lf 900822184887795752) (lf 8781650087062056714310) (lf 130303739076749)) (node (lf 5436465225) (lf 16643981398) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 16845832272) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 100064887128118) (lf 882798990016725018) (lf 1302663)) (node (lf 105015642742935) (lf 126455380754476) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 134699302060040) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 666607518621007880) (lf 3178773) (lf 3178773))) (node (node (lf 14564139157) (lf 704523) (lf 104465954013246) (lf 14564139157)) (node (lf 106115624272048) (lf 9150485880549023481910) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 137999716368406) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7305793433487435923464) (lf 3375425) (lf 3375425))) (node (node (lf 12013887651) (lf 100066027552796) (lf 909823887121399856) (lf 12013887651)) (node (lf 48933166964745) (lf 126456722931776) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 16845832356) (lf 7315742821) (lf 7315742821)) (node (lf 3162479) (lf 882795696313892876) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 1008900880973791243) (lf 7010510428015306260502) (lf 1122439)) (node (lf 7449600047) (lf 116555346772008) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 126458870415456) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 1103492972534120516) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 12482723851) (lf 111061680865312) (lf 11879456909)) (node (lf 32439015923739) (lf 954873077803057204) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 137999716286476) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 90169080545288) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 15033171979) (lf 828759099599880230) (lf 18143888236565)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 134700241584150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 74773770665992) (lf 3490125) (lf 3490125))) (node (node (lf 56628540203047) (lf 1026906483659030556) (lf 972885284000301124) (lf 56628540203047)) (node (lf 119310502125705) (lf 1008916274808094792) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960177) (lf 134706147655790) (lf 16040960177) (lf 16040960177)) (node (lf 3506553) (lf 891789697402585100) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 837755301926486044) (lf 891794094777647124) (lf 286731)) (node (lf 58827831894059) (lf 819749693805658152) (lf 8191246185913173721150) (lf 58827831894059)) (node (lf 7315480645) (lf 9150593983432754987092) (lf 7315480645) (lf 7315480645)) (node (lf 2007251) (lf 134702523826218) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 123151745187851) (lf 891795196571336726) (lf 1663115)) (node (lf 12550824099) (lf 11543150636) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 1130485978969063432) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260675) (lf 138002266128458) (lf 3260675) (lf 3260675))) (node (node (lf 10182981046450943836164) (lf 13422911560) (lf 999903577189629984) (lf 10182981046450943836164)) (node (lf 35738356211759) (lf 1117012562409111604) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160269275294) (lf 137998105378828) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 7453232278088559411208) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 16643981319) (lf 909818391173873702) (lf 6375612447)) (node (lf 1026937276696404100) (lf 116560715481146) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846502) (lf 138004682096666) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 8781316788803793485836) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 747678908983590932) (lf 1335435)) (node (lf 1351139265060642858) (lf 7113965608) (lf 999906876395864132) (lf 1351139265060642858)) (node (lf 6375989323) (lf 1026943867054456918) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 1130522265537675312) (lf 958517) (lf 958517))) (node (node (lf 385035) (lf 954863182198259723) (lf 5368971290) (lf 385035)) (node (lf 11437512780695877238806) (lf 116559775957036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 1103489669972656136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 630578716770140168) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 14228217940) (lf 91270471614502) (lf 12282159251)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 15101313240) (lf 1103490770289606676) (lf 15101313240) (lf 15101313240)) (node (lf 3359031) (lf 891813890416492552) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884652048) (lf 9150359765465805717532) (lf 909820590197129258) (lf 10625756950164884652048)) (node (lf 1035937878814244998) (lf 954868681233039424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757367775272) (lf 134705073340448) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539301) (lf 747674506507845644) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 327691) (lf 101165136298006) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 105560230330408) (lf 8191327257303536304202) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 125358956118106) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 16443179112) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 900822189384204346) (lf 107764488110106) (lf 1187857)) (node (lf 9076653869361651925142) (lf 954863182198259764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 666609718516678668) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7231799291609604079624) (lf 3211543) (lf 3211543))) (node (node (lf 118759605059732) (lf 119853881704459) (lf 12349374568) (lf 118759605059732)) (node (lf 5033730115) (lf 954863183674900534) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264581) (lf 1130500273559961622) (lf 57731139264581) (lf 57731139264581)) (node (lf 3547567) (lf 882780300735184904) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 102265050841116) (lf 1071953475720052784) (lf 94569074278532)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 134703463301190) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 8191102043237306908684) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122313) (lf 1035922481624170540) (lf 828755799991205910) (lf 1122313)) (node (lf 35737416605737) (lf 123151745466408) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974708232082422267924) (lf 126459138850916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056429) (lf 1130525565414785092) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 981890281211904064) (lf 891803990382395424) (lf 1543675923)) (node (lf 105016045559979) (lf 1117002666804314164) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101304989) (lf 1130500272888872972) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 999873890375434248) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 1117018059967332363) (lf 891813892429758502) (lf 1279039888305635348)) (node (lf 5704851525) (lf 125356540198966) (lf 5704851525) (lf 5704851525)) (node (lf 61029942616135) (lf 16844587034) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260753) (lf 5534689831825006821388) (lf 3260753) (lf 3260753))) (node (node (lf 88859811120685952419553286) (lf 8265123215508996046876) (lf 108863999836230) (lf 88859811120685952419553286)) (node (lf 972888033719779464) (lf 9150611991234194735176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 101166210785318) (lf 1949872) (lf 1949872)) (node (lf 3375485) (lf 909804097522712588) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 85771235803164) (lf 81370839990292) (lf 548899)) (node (lf 90068884532267570048622602) (lf 981879282806915112) (lf 104460584615998) (lf 90068884532267570048622602)) (node (lf 5436383245) (lf 9150611997831264501844) (lf 5436383245) (lf 5436383245)) (node (lf 2023635) (lf 1130512369530224682) (lf 2023635) (lf 2023635))) (node (node (lf 1946263557) (lf 126452897726516) (lf 82470352060438) (lf 1946263557)) (node (lf 1387172460461703188) (lf 837764095804915756) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 103367511432038939215151174) (lf 137997836353544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 138003608223824) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 1008922871206674443) (lf 111056043720736) (lf 10537312389)) (node (lf 11732417495893935505438) (lf 1117015860944044084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018337) (lf 134700106776596) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506477) (lf 8781397851398063046664) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 774704900767809564) (lf 972868785957175334) (lf 4228112407)) (node (lf 56630151028807) (lf 981886980462428218) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 138000118136864) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 90169348931596) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 882786897804951572) (lf 1597603)) (node (lf 97318390292621) (lf 900819985864507432) (lf 909835983359918150) (lf 97318390292621)) (node (lf 7449862223) (lf 15033172054) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 138001461477438) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 981884783653765174) (lf 118758262374426) (lf 647215)) (node (lf 105015777091751) (lf 119858310889516) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 1130512367248523272) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293453) (lf 630578719991365640) (lf 3293453) (lf 3293453))) (node (node (lf 10134659209) (lf 123154631229526) (lf 101166479605802) (lf 10134659209)) (node (lf 175926223028256) (lf 9150422830154240180278) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 999900281473581064) (lf 3359035) (lf 3359035))) (node (node (lf 6644097059) (lf 1116978477548339228) (lf 882806693846089776) (lf 6644097059)) (node (lf 44535120453701) (lf 12885606464) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801067) (lf 138004682096672) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539303) (lf 882782497342226444) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 819749693805658123) (lf 82470351618070) (lf 13221666949)) (node (lf 3288719399) (lf 1026930672914726952) (lf 118754235842640) (lf 3288719399)) (node (lf 6107619411) (lf 14630600794) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 138001460625470) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 1008908577555300359) (lf 108857020432410) (lf 5435957261)) (node (lf 12953526455) (lf 100062672109620) (lf 12953526455) (lf 12953526455)) (node (lf 12765696389844702937114) (lf 1103464381473275916) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 8191029983444245594120) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 14630469643) (lf 122056797306960) (lf 50029725442067)) (node (lf 5570650179) (lf 1008906378532274230) (lf 5570650179) (lf 5570650179)) (node (lf 13134604255219359170628) (lf 1103490770423824406) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260743) (lf 8191246156226359771144) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 9150485866255372320796) (lf 909831590682116158) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1008916274136924232) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 16443015248) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 855785093665898508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205152083120300038) (lf 1116987274916986924) (lf 792716003158392854) (lf 9740205152083120300038)) (node (lf 11215908654132681310224) (lf 119853881704488) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 15435907174) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 138001997496390) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 12886040640) (lf 93463857414176) (lf 10134659219)) (node (lf 1126004373065261226) (lf 1035944469373550644) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332690034775) (lf 1103489670241091596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 792723703497883656) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 15301640203) (lf 999900283486847014) (lf 103914386137229)) (node (lf 117111478853827) (lf 12214681654) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 93466340442138) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 6124985642184786214924) (lf 3424597) (lf 3424597))) (node (node (lf 126455045701766) (lf 8412724189696705167388) (lf 1071965575314260038) (lf 126455045701766)) (node (lf 6107553867) (lf 136352864600136) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 1130507971215212582) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 972854492306014220) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204357) (lf 1035913685531148316) (lf 101165002129428) (lf 1204357)) (node (lf 94569476931722) (lf 11543085096) (lf 7453376426261984362564) (lf 94569476931722)) (node (lf 1495254454881517580) (lf 1117009263874359380) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2056371) (lf 1130525563669954602) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 136348770959412) (lf 11006115866) (lf 6346382602072256233604)) (node (lf 34638307680279) (lf 8486403088396713525292) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348821) (lf 1103473177297993736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 134704670769240) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 1035944471856726100) (lf 118753162035232) (lf 954848892909928580)) (node (lf 106115691405471) (lf 1117018059967332404) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315872) (lf 1103473178103300116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260721) (lf 7453250292487068925960) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 85767678656540) (lf 855785095679164458) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 126456320278586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 138001460477984) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 855760899175301132) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 909808493958610964) (lf 1409359877)) (node (lf 97318390243469) (lf 1026920777309929512) (lf 108858631127110) (lf 97318390243469)) (node (lf 14966972615) (lf 15301640278) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 138001998348358) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 891803990382395418) (lf 1302673)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1103500665089097736) (lf 14564368585) (lf 14564368585)) (node (lf 3244303) (lf 666607513789169672) (lf 3244303) (lf 3244303))) (node (node (lf 14563860617) (lf 9329000534) (lf 999892586771234858) (lf 14563860617)) (node (lf 106115557171377) (lf 900819986804178998) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 137998775828502) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 7453340364479616499720) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 819740899860201500) (lf 101166881767472) (lf 15235063971)) (node (lf 48933703852103) (lf 9150593972437638709312) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 138000119136298) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 972854491231813644) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 82468741054486) (lf 73735)) (node (lf 4228243499) (lf 116554004594728) (lf 1071978764487688286) (lf 4228243499)) (node (lf 14698569923) (lf 9150612004428334268512) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 138001460822078) (lf 2056315) (lf 2056315))) (node (node (lf 3288604689) (lf 102263910383674) (lf 118754235842586) (lf 3288604689)) (node (lf 136352328261814) (lf 1116994970222805044) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967399051474) (lf 134699569905676) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277083) (lf 882780298318921736) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 123152416636939) (lf 828755801064947750) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 119858981978166) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 137998776270870) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490121) (lf 8191264170624869285896) (lf 3490121) (lf 3490121))) (node (node (lf 30239724216359) (lf 9150539909450900865052) (lf 1071961177267748926) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 8265123239698251857992) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648378493627121710) (lf 138003608797278) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3408249) (lf 972878683977744396) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900799099506311300) (lf 109960223064116) (lf 999900282413105174) (lf 900799099506311300)) (node (lf 105564995944592) (lf 15033172008) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406084) (lf 16442679328) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1810621) (lf 134703462809670) (lf 1810621) (lf 1810621))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 96764002959392) (lf 14161207443)) (node (lf 12685107373) (lf 119852807929908) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 1130514566540247052) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 909817293809729544) (lf 3326247) (lf 3326247))) (node (node (lf 120958896808084) (lf 15436144742) (lf 7453340380972290916390) (lf 120958896808084)) (node (lf 117111478853765) (lf 105565599039546) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214755541699262988326) (lf 138001460477978) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 7010429357724455305228) (lf 3359063) (lf 3359063))) (node (node (lf 57727649128487) (lf 1026906484061798428) (lf 118759604551760) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 116555346788436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 137999850012710) (lf 1007667) (lf 1007667)) (node (lf 102263909990407) (lf 675621313334919188) (lf 102263909990407) (lf 102263909990407)))))) (node (node (node (node (node (lf 286725) (lf 774704907143184412) (lf 101165002080276) (lf 286725)) (node (lf 1333122667527872520) (lf 10469851164) (lf 7453367415764194721854) (lf 1333122667527872520)) (node (lf 5436432453) (lf 119860995244116) (lf 5436432453) (lf 5436432453)) (node (lf 2023669) (lf 137999850209318) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 5771788299) (lf 8191210135125922136086) (lf 614411)) (node (lf 12550856883) (lf 16643981352) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 1130480481410842632) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 1103500669518282826) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 1117002668079775816) (lf 12348882976) (lf 46732801187861)) (node (lf 1564735) (lf 704564) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1103503963892465676) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195179) (lf 828753600028393480) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 1106026) (lf 7969885243834116915238) (lf 2214846491)) (node (lf 1026930679425286276) (lf 8265096210403906191418) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 138003205521434) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7969660049559096819724) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 10469212171) (lf 81369229426708) (lf 1335431)) (node (lf 26941055131661) (lf 123151745187880) (lf 999906875724660804) (lf 26941055131661)) (node (lf 6376005711) (lf 119853881704534) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 1130512369932877872) (lf 991349) (lf 991349))) (node (node (lf 139275) (lf 864791188308672523) (lf 107756703186970) (lf 139275)) (node (lf 65424633159703) (lf 8412670155297269645356) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 134702523547656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 5460866824533992112136) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965446) (lf 14227767303) (lf 792724804888559654) (lf 10256777044239291965446)) (node (lf 105565935583390) (lf 16643981364) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709958095064) (lf 138001058529300) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473717) (lf 8191147077034557440008) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 1116978477548240924) (lf 891806191687614506) (lf 53330676293661)) (node (lf 127007486173379) (lf 9150485886046581620800) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139051561) (lf 16442327072) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424613) (lf 972854491231764492) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 999880488116797460) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 102261695397928) (lf 972888576092667978) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 8412724223781565628506) (lf 6510223439) (lf 6510223439)) (node (lf 16577781943) (lf 134704671424600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 909820588183601178) (lf 1695879)) (node (lf 135801968320663) (lf 1116987273641803820) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 137997836943368) (lf 16711885001) (lf 16711885001)) (node (lf 3195157) (lf 6272568599774962565128) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 1138774) (lf 107764488896580) (lf 14564139145)) (node (lf 106115490054320) (lf 109963377180726) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007331) (lf 1103473178237517846) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 882780299124572168) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 8043618171436002656284) (lf 909823888732012592) (lf 15235113123)) (node (lf 57729259986953) (lf 12885770304) (lf 57729259986953) (lf 57729259986953)) (node (lf 893035) (lf 134702926430270) (lf 893035) (lf 893035)) (node (lf 3244399) (lf 909817294078165004) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 1008900883859898412) (lf 7969741119849947774998) (lf 1237127)) (node (lf 1450033) (lf 1117009263874179112) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1117015860944126048) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 1130514570298343492) (lf 2056379) (lf 2056379))) (node (node (lf 11879456905) (lf 12483387450) (lf 122056797306912) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 109956934729780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853205) (lf 1103473177566429196) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 101164196823048) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 15033524320) (lf 8191147093527231856678) (lf 18143888236557)) (node (lf 14161633475) (lf 123157516910646) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 137998776467478) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 8191327221019652587528) (lf 3178833) (lf 3178833))) (node (node (lf 88858040197222780681601030) (lf 85769021210652) (lf 999906881764573252) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 9150593976835685220424) (lf 119310502109321) (lf 119310502109321)) (node (lf 1949932) (lf 138004682539118) (lf 1949932) (lf 1949932)) (node (lf 3539321) (lf 891789699013197836) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 909808493555564564) (lf 548875)) (node (lf 58827831861283) (lf 900814488306286632) (lf 891817186803892286) (lf 58827831861283)) (node (lf 5033730061) (lf 123159530176596) (lf 5033730061) (lf 5033730061)) (node (lf 2007219) (lf 138001058709546) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 123154631229492) (lf 909809593470238742) (lf 1155085)) (node (lf 12550824083) (lf 7379517379178834346028) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 134699301421064) (lf 47834326425623) (lf 47834326425623)) (node (lf 3285391) (lf 1130534361910591562) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 116554004594699) (lf 891820483057057824) (lf 10537312403)) (node (lf 34638576148527) (lf 14630469684) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610177917086) (lf 1130534357749841932) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391789) (lf 747672310303211528) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 16644104312) (lf 8781559997477323096102) (lf 2080595991)) (node (lf 1630279) (lf 102261695627322) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 16443015200) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 675616911664529420) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 9328558120) (lf 101165002522644) (lf 1597579)) (node (lf 1351139264859291660) (lf 136347495333928) (lf 909835981749305414) (lf 1351139264859291660)) (node (lf 7449731147) (lf 1035951066443415638) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 1130525564072607792) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 954863185889493046) (lf 118753161642010) (lf 647179)) (node (lf 105015777091763) (lf 1008900880974135340) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 1130511267736879112) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 6272523563778688778248) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 119856096297046) (lf 999890387747979302) (lf 12282224791)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101296856) (lf 134700107169812) (lf 15101296856) (lf 15101296856)) (node (lf 3408183) (lf 909828288926007304) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 94568469331996) (lf 972870983906623530) (lf 10625756967207516225552)) (node (lf 1035941177416278150) (lf 9150539929242110165056) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030211084331) (lf 138003608223776) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359079) (lf 765688905285763084) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 855766396733440022) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 12885426216) (lf 972888577166475338) (lf 8707709974640019669132)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 1130511271360757822) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 954865384912748602) (lf 122058139484186) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 100061329932340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7305586267904576503816) (lf 3227927) (lf 3227927))) (node (node (lf 972878684649324680) (lf 119856096428122) (lf 972885282658123844) (lf 972878684649324680)) (node (lf 5570601027) (lf 9150539923744552026166) (lf 5570601027) (lf 5570601027)) (node (lf 59930430971973) (lf 134702523662358) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162439) (lf 7453376393276635529224) (lf 3162439) (lf 3162439))) (node (node (lf 125355869642914) (lf 8043645193033766928412) (lf 8191327243009885143088) (lf 125355869642914)) (node (lf 57730333745221) (lf 8486457146985404858440) (lf 57730333745221) (lf 57730333745221)) (node (lf 892973) (lf 138001998184518) (lf 892973) (lf 892973)) (node (lf 3482023) (lf 747674510937079820) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 94565113888779) (lf 7453250300183650320406) (lf 9740061023700435124228)) (node (lf 91880723694654925561987088) (lf 125351037157416) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 1117018059967381604) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056413) (lf 134703328591940) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 1116998270033264704) (lf 91266444738592) (lf 1812111379)) (node (lf 105015911276715) (lf 13422362676) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 134702523580428) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 74773770272776) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635340) (lf 1117018061242564708) (lf 909828290939273254) (lf 1279039888305635340)) (node (lf 6778593349) (lf 9150620988537844842550) (lf 6778593349) (lf 6778593349)) (node (lf 61029942616103) (lf 16443015194) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 666609712409772044) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120685952352403462) (lf 981870487788011548) (lf 972886383511928902) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 125357748158536) (lf 118760746303624) (lf 118760746303624)) (node (lf 1933488) (lf 134702523793446) (lf 1933488) (lf 1933488)) (node (lf 3391869) (lf 972854491232206860) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870490002604060) (lf 90169885851668) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1026915279751708712) (lf 8191327250706466537534) (lf 90068884532267569981440010)) (node (lf 7315529741) (lf 125358553464916) (lf 7315529741) (lf 7315529741)) (node (lf 2023603) (lf 1130514568553513002) (lf 2023603) (lf 2023603))) (node (node (lf 3020136461) (lf 7113965579) (lf 8191327228716233981974) (lf 3020136461)) (node (lf 169332575739924) (lf 102266124582956) (lf 169332575739924) (lf 169332575739924)) (node (lf 103367511432038939215151126) (lf 134701181370376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3416479) (lf 16442523728) (lf 3416479) (lf 3416479))) (node (node (lf 14295474325) (lf 1008922874092453972) (lf 972888576092618784) (lf 14295474325)) (node (lf 11732417495893667069982) (lf 15033172020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 137998641659924) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7010528434717234380808) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 85765396955164) (lf 999890383721447462) (lf 6375596055)) (node (lf 56630687899719) (lf 119859250413626) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 138000520839200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 747674506507796492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364520) (lf 891794095449096212) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 954863182198259752) (lf 8781560015069509140550) (lf 103915460059301)) (node (lf 13893198023) (lf 1035953265466703958) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 134703329247300) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1008906378532012039) (lf 765703198936973338) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 8412724198492798189612) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1130514566271811592) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 8190984947447971807240) (lf 3326221) (lf 3326221))) (node (node (lf 12416376981) (lf 126452897726550) (lf 855777398695116842) (lf 12416376981)) (node (lf 175926222913568) (lf 102266795671606) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806307) (lf 134700107366420) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 101164197412872) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 10469408796) (lf 891813893100847152) (lf 11208532131)) (node (lf 48933166964805) (lf 119859653066816) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 134701315817510) (lf 61030076604459) (lf 61030076604459)) (node (lf 3228009) (lf 891789696731185164) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 747680004065984534) (lf 13221798021)) (node (lf 4228259887) (lf 1035937872303685672) (lf 122052770775120) (lf 4228259887)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437688) (lf 1103500668712976446) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731785) (lf 1008908580441292858) (lf 108858631045146) (lf 2214731785)) (node (lf 136902151184567) (lf 1116992771199516724) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696388194831515674) (lf 1130485979237498892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 675614717875765256) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 14630871130) (lf 11006705744) (lf 50031738724379)) (node (lf 6644392003) (lf 1116992771199778870) (lf 6644392003) (lf 6644392003)) (node (lf 13134604257418382426180) (lf 1130512368188047382) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293511) (lf 891787499989942280) (lf 3293511) (lf 3293511))) (node (node (lf 125355869642884) (lf 109961632350236) (lf 104465953325118) (lf 125355869642884)) (node (lf 48933703852041) (lf 109958277021768) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 16845668432) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 882806691430170636) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9731907717) (lf 11543863340) (lf 792716004769005590) (lf 9731907717)) (node (lf 12953460909) (lf 14630469672) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237829) (lf 136354877866086) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 1103500669249847366) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 954873081225707592) (lf 101166881308704) (lf 12013707411)) (node (lf 1126003273486450858) (lf 116555346772020) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332690034767) (lf 1103490769752735756) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 101166076723208) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 15301959780) (lf 101166210678822) (lf 121506572181645)) (node (lf 125907571876035) (lf 136351656640566) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 138000118136858) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 6272559594774731063308) (lf 3473749) (lf 3473749))) (node (node (lf 1035927981061849222) (lf 9150593952646429409308) (lf 111063023091786) (lf 1035927981061849222)) (node (lf 7181393995) (lf 1008922871206690900) (lf 7181393995) (lf 7181393995)) (node (lf 974899) (lf 1130511269750145062) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 999876090070286348) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 85771235967004) (lf 855765297221861396) (lf 1335429)) (node (lf 102266125508746) (lf 100059182432296) (lf 891820483728162884) (lf 102266125508746)) (node (lf 1495254455284170764) (lf 14227947604) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1859795) (lf 134701583761450) (lf 1859795) (lf 1859795))) (node (node (lf 702640716170477700) (lf 1105972) (lf 91262015504410) (lf 702640716170477700)) (node (lf 30239992635415) (lf 900814490588217388) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 1130494775062216712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 118755511042136) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 116555346771979) (lf 6979977248) (lf 1237015)) (node (lf 106115691372703) (lf 15301640244) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457250336) (lf 1130494775867523092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 8191120055436793167880) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 981870486713860124) (lf 909828291207708714) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 12483117114) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500754985) (lf 134703328296992) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490145) (lf 882782497342177292) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 125353386082344) (lf 909808495569223700) (lf 4630585349)) (node (lf 130304007577765) (lf 1035927976698888232) (lf 8191327255104513048646) (lf 130304007577765)) (node (lf 16040714439) (lf 1117019159478976598) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 134703731900490) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1026920779927552054) (lf 909818389160312858) (lf 1695889)) (node (lf 135802102669463) (lf 1026915280154820652) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885013) (lf 1130522262853320712) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 7231790284410349322248) (lf 3260687) (lf 3260687))) (node (node (lf 14564139159) (lf 136348502523990) (lf 101166882258992) (lf 14564139159)) (node (lf 869299194305118384) (lf 8265042165009354391606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 134700240994326) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 855758701360300040) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 8412535038512355262492) (lf 855780691592855600) (lf 11476983971)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 138000521789488) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 76972793528332) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 94563771711499) (lf 82470351667222) (lf 188423)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 1130534361105285182) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 1116994970222805003) (lf 91270471270432) (lf 5436088337)) (node (lf 1531963) (lf 12482723892) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 76974068596748) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293467) (lf 891787497707880456) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 123154631311456) (lf 7010528451209908797478) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1103500666028621846) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3195211) (lf 909801898499457032) (lf 3195211) (lf 3195211))) (node (node (lf 56628003282983) (lf 116558702215196) (lf 891820490707484740) (lf 56628003282983)) (node (lf 99135754527523827993837576) (lf 9150566955237920948296) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1648378493358686254) (lf 16443015272) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3424633) (lf 101164465848332) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138699) (lf 109955995041803) (lf 101165136936982) (lf 1138699)) (node (lf 1466419) (lf 125351439925288) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 138001460928574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1126034063100707004) (lf 138001997692998) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 945853788350218387) (lf 1008916274136809483) (lf 104465953177632) (lf 945853788350218387)) (node (lf 12685107357) (lf 123151745466420) (lf 12685107357) (lf 12685107357)) (node (lf 12913148743045081579550) (lf 134699570298892) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408169) (lf 90169080938504) (lf 3408169) (lf 3408169))) (node (node (lf 120958896808076) (lf 15435874315) (lf 8191210143922015158310) (lf 120958896808076)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 138001863180314) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7231790286609372577804) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241161) (lf 9150611967044938924060) (lf 12348883024) (lf 57727112241161)) (node (lf 113263322349706) (lf 1117009263874195540) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 1103500667102363686) (lf 811091) (lf 811091)) (node (lf 9060401163) (lf 675621314945531924) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p37316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a461847898fe21e2239ac285164a18b432e82e90e6a1fec390829316491f7e3f087dea7871b0405b53c185aa0d023b9c7f10ee54efe316828305294ef62028e52a777088c70853b7865a4edc9424b7b8cce4edc5bd53b980c2199c98481e726c635da9dbcb7506122f1a3a2c3330e8a1cd29dac28305254ece729842f1cbd1a5e34b866a8d8f1b1c3f586a2a76335dc2db8d828a13142464853af84ce4eb633685eea757094c12a8de8a72310c42169390a753199c0cd82b706554e9e0719370a74b08046c55303817a03049814d179a2e4e94669816519b54e960b581671a25345e68b8d6d02d233829d0c66727411a7e316869ea747199c16d82d906494e8619582d5064d1a7e141869ea73f4dfc69e81871a814e7609080f101da344a9c9c0b7264e1c1a345c6651c2e4aac70a468380c2096405b86bd0d161bdc35c86830e324e4a137c08b0cce087c1118225036209ba9c9c66727264c229cdc7d90ded4e6637793978fb21a929cac665196e4aac65a537d80c207ec9be539385320c941968274a72337ec9558df8a71f10a46fe538d80be02dc9a68128a71703c46b953898ff61cd29c3c665270b023420053838c5a0a4c974864ca7030224050537f8312063c6b6537d807a01ba357c7eb0d5d4c1e9838270a62719946b98d830aea4aac6c0527b8c0a19ac93d87d08f47154c30293130f454dee027809ca6f31fac383534ba6961bda9bbc06126c14dd621e935aa6e7014405053718112011404e536f826a05f29a3c42f086639c234ac759016e1a5436146938dea1bec34186930d421d5c9a3536d8d7a02da9a3d34700e54dae05b839d0d7a4da63ec8752a6cf1bec3cb8756a6cb01840318df8a6c706c41115361836607a29afc66508014d761a9849107414d6e332850ea6b3199421784331c524aac7135357a55639ea9aacd812556360a9a9c0f10d1d4d46037800502411a3e34780b6a69f1f64367534d8d9e4d2e3ec86bc8d1f1a3c35f471f8d261c7a9a4c18f0326358a9a3c00907394d162db8d58a687020c0428d76a683013c0e6533f8fd21b2a99ec06f260b02dc98286a0a67701a415a81f28dbb1f2436e53398cce0cec15a8324a66f1be4347c68f0da20482137c25500c2199c05b826f0d7a0cb434583250dee0a640f353358112027a98cd3190de94cce0c78120a6631fa437a532f8fd61b62996c08b0372088a995c7e90e9d4ca636c93278fd61aea992c6eb03591a1e078805f0d0d4c8e338866f0cce02240bf881f0416203269dc667064e032c1968421035602dc98286ea9a1f34ec0b380891a1d4bf630e861100ce01a416792fca64302f413e46878d721aec35e86830d0e1a2c37586d90d9e06b40ae84f502454c7e3e486f8a63b0484037931b8d964c663f486a0a62f1bb498ac7eb0d8d4c4e3fd87d0a623199c987c08b043d4c3634986faa617133c2008e8e83af1bec05b86930d81073e0e7801f03ad4c260d981e684df09bc983c0b70e324c163f486b89a77058c0b281671a76343c981c04d01394c063328431085a4bfe74092ab1d1d4bf633380c506554bee05e832aa5f306dc0f952f78cda179a97ac06b06b20eb2979c02125a300d40e647ed8fda19aa399c4a715651a7634e87328d3f0ba439a869f0e420a4a0e1d2d10e6907060e081c30c494bc631782db0cad419e0f09066a5df12fc976c62f05b6196232ac62f0976195234dc69b0fc94bae31b859d0c954ba63ee87238fe21c8a973c64525cb18bc16c8656a5c718f41cb8494a5c3191496fc62f05b2196296bc66b0a3e4b5c3f752dd837a00da3a2c69f0e891cb63fd872ca5b7131c96252d98cf2179a96bc7f10f354b560d38334a5a7045c0be52d18ff61c82947c2950e4b19ac94787248c9f189c32752cf8896146a966c28103c20aa23eac7d50c094b2e37287758fc21dd23c3c7870ff61b8a964c771258f1fec3c352c58c5e1952961c6050f161f843ea477d8ff61df2960c66705e60bd4146821ca57f1f8439252bd84f6032a95dc1c704394ae6325851b256f1f7c3f0879ca56b18c42af867908f94ace315849f08a211a2958c01d00660e12957c1bb03724a8a956d2a3046f022c0dc821c843706e411b821aa557023421b836108094aa69548f61077e3d4a954d29d1eca0f0c7a852a784e24a9637a87e90e310bde33382fd05ed4a8e33382f6a54310f40ce8506a53f0c0433f529d87aa0ef47ab529b80d60ea2000c009000a000421283bd09160e6c09192998eaa4a5e3e486d0a52b030c0638036a52718a42ac92918cd61e9c947c7e10fe506f60dd81bd0c494a36035843707514a2e2f392898882032a943c0330239196e317865aa50b199c5cf528380ca039c03e52818fd21d9a933c66f0a5d142665b84cf1985141628480c90a091a6633583330fde1fc43a346978fe61a6439287ef0d2e1f74933527f8cc20fdc2e3927d89a219ac3c3927b8ff61fb293cc6610b8e0fdc2df52778c4e19342a987dd0f4b1fc43d252758cc2173c939c22d24e319ac38987cf0fe949be33083f709ad49b630f861503e61642935c6270b5212bc328445b8c4e18ec327445988b2116c01b52698c4e499e32785f705254996331828506120b9a931c66109ea115426852618946112c1ee4b3da4c22cf42578b54a4c312942538b3ea4bf0784101464b8c4e192a1eec39707b9) (ReplayFast.packedGroup 6 0x4f463338299064a0a8406b818502c64f440d686ef0fb21a949ff943b9caa0ecc06480c507820f3472893d91c9d4f463338299064a047c0d0866527a14ffe338866f02fe058c3338299064a0a846be811f034213cc06b805d00ea07ec9ff9402a873199436c87eb0dda50de9e881aca8670cb433393ab05320c9406b818500ba19c43378d731bea020c07883091be650cc0b1817d02b6045c0a286db0db22e3470087d90fd61b3c3768123093a06b2a19cd73017a030433389cd02ca059c68f8ce927e7013404f53ab865a035c08f818500ba4fcc9ac8d7301064f9c36586d10fd21f2435686a10d7e4e3c05b8db901ae02f4060805d286601bc01c803b19d24dec04e8deb04724eaaa19cd7301060cb406b80bd04d637ac9bd827d19d20894a17c03b28654e3e06486650c3a1864308938f2722382470285e3033e0b4c6fa9411276e0fe46fd92ab0b214d6606b8185281a4d646bc8d7127de35dc12d931d03fe362a9acc185281a035c02e808327ce1b443e486bf0df24d64719540d81ae07ec12a931ca6b301740c293e70da21f2437c86cb0fd21a8406b80c926b2503498e806f04c6001ca1781eb286b15a42f1540d83fe5032a19c167013150be71193ef1bcd4d6602e818527ce1b443e487090df21afc04180d7019202f40d9825b016e07bc2b4827d0bc60894109821128021764171819f1cbd38ce0c280c91b7e06cc12d80b703de4d642b485e31c654fce19686710cde05fca179435010619c4337817f00ba0614a1a93e70d961fa435086d10f921be4a1b81fb0d9e1f6436d80f102c650cc0ae815b099e4ffc6df8e2f0412067c9f953ffa7f22eb46ee8dbd033e4ffc6e4543781ae0614064805d263a01bc12a825b04c6001c6df81eb27f215a42f18e22a86b035c0c29435263a095412d8d7927f235daa1ac1fb26fd50ce0b180d7030a017433294330f921b4437893e7024e06b46c18511255614146c084911b1150ce06b86a7286650d29bfd37f1af150ce37c86710cde05fc06480c10cca10040038dd3286e07eca195437819201740f585690bc64bdaa1ac6710cde05fc02e806f03f650c46e99433975a38a2a18c0c901824d7aa17c16301ae047c0c280c9018201743328d73010603c49f386d10d9e1f243ec86bf0db6056c0ae942f080237eaa17c083030a187430884cf1c0a067c1698df5276e0c2c1fc80b6a85b0324215842f1cf63a94a15c5890bc550a66f48223037236e2a13c05d007e0f4c03853918cca4e42a12c2651c45508e06b942181b636a2a0fc32f04e950761dd839ca83715a40fa54198a2e11329b1c0c10cce4c240f393631a95505e06086672612079c9a8d3631b294c7602e93510f2e1bec0f38011000e4c72a0ad3631c394d4602e86a90da64d42a09c43526014d2e9a581eca82319945ae540f9b4a4aac6d1540d9bc64fbc710540b9b2a4fbc6c8540983fe3972a03c0b70d721fa438c8274a80b199421684311ab24aac6ab54039c4a0a846a6540184b606cc04286bf0df202dc0f785690bb2178c9808ea4a7ff03c40c7808505c60a840ad93e7264f4d3c36d4e0b802e02dc99386848e171e5c3854dbf8cce36fc9968e0aa7fb0adc9e353ef83724fba9fdc4051c511d663a18758a7f302243338235043d4fde0dc81cca7eb1aec05b532985c602dc994815aa50302dc22692810d711b1e01e805d01ae059403886c702154fce70582e31c494f4e04593d2a7e3058c0b3937b19e14fbe333808b046608829f6d39903554cee0db933aa7d70b8c0ad53e980ba033c9f44d1b807600f468d8cd326f6348a9f4c09900e24e5c35853e781e204829f2c2e304214f8e22a84f509a54f8603492f8a7bf021410853dd84da0cda9e9c66727a51cde3f88736a78b017406b8189035604849d2d34f0ddd1c1624d85288c1318246898705278a3242382ca850e0a4e946bc53c5828235ea382c6091a261c140a181351b0e35b469e93c51b1219bc33293db8a5e14129e2c66f27891c163828c9095c31d4c1ce47058e0a182468981451af51c166c38ae10e094f661ac83a88e0b1c146c553d78e161e5c35a537f9ae22eb6072823d04f91c1602e86091a261cd414c8a8503fe35ec6b88d7300a606dc15d82b5039a34f46be8225047a08cc9bf8d6d19b635dc9a180d70076097403886a10fd21b2c38281210022084a570c3db1b1518263048d790ce219bc080817d140e345c9bd8d70936704ec64846098ce219bc080817d1ada1cd46bd82d50cba199c30489b313a22724197869e8c1335b4338866f020205f439a8d7b05aa182430d8d1701124f5c23f8ae1065e35f415b814b008a038c04f4ae1975a2b829ebc1011a2e35b406e87351af60a64542813f028e34f49cf8c9100be4e740fd86cb1ae235cc3f4804f056a06dc38c8d7d039a095c197822504e52eb60838baca6f702249bd53d58ce219bc0be8985140a345c9bdc0e5047a4dea9e9c1bf04451cd6338866f0e6a05f4503866518aa344c304861b164a041c60f847f097231a42828c4309ea36229e8c5110a094f3e11e80a0a79b19349e5c66b0fba1fc43f753c98e4e1c063e78700a56f041c60f47358e6a0c1c9db8b7b256e34f44c38b750e6a0a846b992f91ae14ade338813706811a6e34d8778a50b4adc28e47358e6a4a129e3c66706760c9239ac73516e94f1628a848909e6)) (q (ReplayFast.packedGroup 6 0xfe49c38d588627098433381e706122922153c26f033a352418b8d3d0106067c6a982611a82035c30e861105a60614064805d0cca0a9c0f485690662178c6a68d690aea355c9558d59085e02dc35c86bb0fd21fac35687070626352c17185b7042d0cc618b8d3d0106350406b8d53030a0174338826706862dec1988d690bb20d5218bc0c10cce06c40d982231a950a9e02e826f033a067c6a98d3d1a92350406b82a704c21bd43f48719062e09d4a014317833a09bc69e8d49033e354c13081850df61e5c37b87d90e7e1ad41898d4b05c60c52189c19d1a7a020c6a080d70182199c10f93f9044a50bc66b42a7810609840c280c90182199433393630df61bdc3cb87d90d821cfc05b831305c6352c1118035080a35642118d5c84df061402e861d0c22047c1d4871d054e09bc183826105420b4c341831718fe033c348941719c21bdc9fc87d91b2a1cfc6944c7f830a0a84130868326391be6332842f0866503a348c2a10d060c5c183867106861be218bc261030a03049dc86f70fb21cfc18b468383fe362c0fd82a10cce365ca0582e3166d09be13783a91b390d56131805d01b2501a198c2550192178c2b481e9254a09d2137c3a906aa36bc153871d1ada0cc46e2826f04aa096c6cb8d95074309dc988426f9ada020c0c280c9018201743338d9b0676365c06c826f1b6a178c2b482750e361f6437b81e926c24d421abc2231b2909be6cb843504de1a0c6ca42a78752361c1aa82a71ad90d560cf8d9c854f1c741d482a7066307fc6d942a7823e0ea46c38daf065a1c7406480c10cca199c6e28df7054e095412d8e0128050a9e6fb82a7053e4eec078805d06aa07a437d87970eae0d5c729842d099e0cc21abc0c90182199495584051ca20d24248843107410d5606485690bc6397c2b78e5c866331fc041818500ba197436086910dbe02dc0ae80d902c64fcc19880170e8e0d541ab87d38fe21f4c3024df7a776061402e8e2d1bee079a716c0c901821994333825504b63894700ce1104464fe401a8cf3080a39542058e529b8b03c438e83a900ba199c19282991b8a3694700825504b6365c6ca93f91c4f33842058da89c0301740c294171bef1bec3cb86d327cd37160c280c90182199433392ab080a368c01a8491044604a46ca86d104b64c7c9844d87865a1c741d486f91ad9348e0ff8ea28df3020c1508261030a02f402e93e70da21f2437c8709282e07ec6cb940b04fa347e0d982e3044a0842689c0b70d7233b63f485050ece2df6288844c8e3b0ea46c946a58cca199ca088309172d1a1e3328bb687530ea45be86870d4a1c7414c93c71be51c761d48b7d0d0e067c7028d7301ae061402e93e70d961fa437581af0a2e37f2352cb7d033e0ea43438e052716035c0c280c900ba18643088deb25ee178c703859104021a9403a806f284e0ecc1ed8039007a37dc7008d1f06b211e41c246a58d421a943f487d90d961bbc0918dc5035d1a1e0cf80d7030a0324060805d0cca38cc3438ced0dde1bc43ec87c90d121a9436786f70d7e1c74689806f03f607740ed8d791c5e020c07880b7002e10b41a493fa9a27035c0c280c900ba000c00281231a2607ec0ee8e2f016e10b49c38e289a27035c06480c500ba01d41d98d131b7e38bc12d9361092215a41d78e269a27035c6c34ced8d0e035c0c2805d0356058c68986cb0fd21a8438c8d2300de00e401d8ced1b0f095413a4ced817a030404f8cec9a4707ec0ff8e309a27061406b81ab035e199c7198299064a19c43438347033e344c0fd8d791c5e059428a8d23028a38b2689c18501ae06ac0b181af0cce38cc14c83250ce21a1c1a3819f017a030402e8d1301e2059c0918dc51a123774027809e9a27362428a8dc51b0e048c07681451a25371633284f514ed1a1e7198299033e4f1c7258dc51af6020c06b81850192030402e93ef27e2383c343825b016e10b49af8e409c670614a068e331af235ec19d93589c670614a0680d700ba020c07893e7278a1b440b181670f924d6435f86f91c660cec678937b1b892df61d4818516fa4f3ca0693ff1afa389407893c502c6059c679937b1b914ffe0c28b7d279e0ea406b80c100ba19c43338261263a07fc9ff821f1b1603c49f393c50d9e058c0b387d926b21cfc1a1831305c633aca14d37b1b794ffe9e78b7d0ce24d649e8c27706854f3e5be811f03420ea40c2805d1ae637d407893e7279e4f143678ce902c605943ec8d1f0e7e4c0c9ff8de904ba34a6171831296fb047c0d083a91a5235cc6fa93cf19d24f440b181651a3e4c0c9ff8b7d26f636e25becd731bea37a417186710686199c5be53ff847236e29e8cd7301ae0614060866727560b8ca1453cf9ae6020c1d480d7030a0304333816703564eac37882e30f9237a4359821f044a00ec04c53ab81e2020ca1c815a9a5319c433782a11a5205f40bf93d1009a0d0c05e80c1279e3722694c2a11a510ea6333832d27560a64192943305424f44694434d9afa03c4041811f0342035c06480c501820174337866500e21a843f48681002e0d2420285051ca614bc1a683531c9e39441f083a89a5350ec08f81a10cca4fcc28285111a514fce05e80c1007200ec04f8cf29a5335f406b818500ba01c435287d90dde34a40d653bb8182199c0d881b3277534a605e80c102ca059c69493f319e5) (q (ReplayFast.packedGroup 6 0x59c6728e1d1a4706746a593e7275633b618481aa99cb199426789f298ff0974a124435853207ca1a6c0c9018219941a6842b084a1004742434d8192178c2b4826f27a64d0c0c280c100ba19941a684351c423a6412e83c1016e1af43ec875308020e741a98e8c886b0d3406485e30ad209bc9e980c100ba19941e3843518fe0e741a48353080a369263fd343030a1d4c3ec86bd016e2e5612e8d94886b017406080c9030a09bc9e993430bc615a41a683c716f619945ca8c7f089a144421a87530fb21af405b825d0a0a387221ac05d0cca0e741a98505086931fe5ca834d275a09bc9e981851d2a38646c2819d05c635749d58dd702c6059c9bd8d00972b017406080c9030a09bc9e993430bc615a41a683c716f60c1c06284f3034250646eb8e4505764be25bdc6650ed61dbc3ec87430ea61b0c1ce80b706920d4c12e84051c2d1cfe9a18d771b0a097438ec51725010d369d6826f069a35f499c8d7a869b03242f18569030a0d3472e8e990336067c1e08d670e3a3a8a1a6c34d1b3a4eb413793391b350d361e380c90bc615a402e86650e7e13cc0cf83571caa0d341ce8ced0e9d0d36004801506991cfe9d6826f0e7e396c99c8e4a8e7f0f1c06485e30ad2061402e8b7b03361cfc38ec0f10e392dee06480c10cca395428b844d0ed61f643a9839d06920d4c9de473fa75a09bc0d093391aa11c7602e849102464a641cf43fb84ba0b8c009801502c20fec10b46fba70e39c221ac0c9018201743328e8b2556101473d834906b610d2152c2a5053a49ea35ad2ab1d1513369a38e8108563a3a1abce5b033a354a153c6b9016d09be1378d9301ae35cc04184cd030a01741538e05272202dc35c87e90ece381c6fe829b8a2e0f64226426f899a032414d85e30ad20a9c02e826f1b1236bc04180d70d6a0d5c06485e30cca186430885911d2a4aac2118e8a8d6b09bc1538d2286af061405b86bd0fb21bdc060866707524d84a0a426f899a032414d85e30ad20614060805d0cca199c13783571ada035c35a86f5044600d40d884050752021c6c146f5a68635dc0d983a88d6b1994216843126a90d5e13784cd01920a6c2f18569030a017433280830d6a0d5ca1083a9085a10c4a0743578182199c0d881b306ad1ad6041826f099a032414d85e30ad20614060805d0cca1864308866701ae16441c792ab0d6a06c400381b304461a2c216933c8d6b0ea42138691885a3a12137c26f05360a9c0fd81ff1b66362c71880c90bc619bc33286190c22199c2c88de30a563a6495593ef0a2e3a3471084cf05c62e4a137c4cd01920a6c2f1856904de066c153818500ba35f46ce93bb1cb6020c06b869128120ea2348c665085a10c472992ab1ca11336137819b054e19c4337869104c2095412d8d7d1b3a396c7088e2527f239740bf8cf30a5639540ff84cc8d2309bc0cd8df504ba095c6f48deb27de36e2266c1670a2e268214dc26f03360a6c1aac35504c609946fa43559c12098472f429ba84609bc0cd82a70182199c14d8e091b6a397c75283551c46088c0dc8de686ab3634041818500ba4c0405b86bb0fd61c1c36c80c9017a030433282e3036608441128d0f2616057a14dd42304de066c15386650536381472d8d8906aa387417184cd085e10cc341d3571d1513361aa8e1d0366362404181850192030402e8665016e1aec35e87eb0fb21c1c3a982170b6e3a2c95584051cf60d241ad8575086b5074736435581820c6633382a3844606e46ee429ba84609bc0cd818500ba19c4332843506320d0c14d84cd010602dc35e87d90ea60a8c1aa8d931bea37ec3418dea86ab1a441aa81fb1b7d1a46338819b06860304332866703624eec1118dbf1b2a385c341c32f099e2eda1aac435030a017404180b70d7a1f6437b867103360d0c1d481e70aea0a64348868306aa369426786a48d2315a406480c50182199c7288e11044600d41d8468386aa0cbc34186a486ab020c21a8665176e0d54341c4cf1c511336338826f03360d0c21a81851ae635f46b68d7903f60cbc4798354853709bc0cd8319086a0614042829b1ae635f46b68d7903f60cbc1aa4319886a508c0c280c90182017433283190c120cc49a18d77276202dc2db92ab080a1af49898d8106920d6c3ec8d7f0ea65072198d3ef1ae10c6614d940b086a508c0c2805d010602dc35e87d90ea60a6c15186bf0f921e5435c87e90d5a03043338319099e385c10f93f9044a50bc67e4319830a13f428b8e190ce219bc33293f927de05fc4f9816719c90a8e06480c100ba199433383f3080a00d41a4835b0446384c6f482a30d150a6e21a9423030a017404180b70d7e1f243a0826f03360324060866508020a6a151c57528390a6e0c2866505360cc4729429b8cca197433382e3172e0c645cf84cf099a16d42d78dfb19020a8c14d927a8627199433383131b390fe62db8b948627369417185b7099e2e52137c26f0182199c1898d4b044606e46a243a983ae07a2189c26f054e358ca028d49062e34f404181850192017412d83a91ad2178c2b4831303d21bec3cb86c1016e036c6ae43a984de0a9c6b18d3d0cca50c46ac8331899e16dc62a42a784de06746a482a7062707fc6b342a784de06746a4819f1aa6350430e861105a60a9c9db86a5062e34f4041826101ae0614064805d06261bec3cb86c1016e) (ReplayFast.packedGroup 6 0xa64745842301b6020c02e87530eaa1f643e486bd0da202dc12d8e05058a4f9c1894c83814602fc061842301b60564041805d03220c6470e825d0b6b02dc35d87eb0e0e0fdc203840b042a39b4684822526e50c5618a80b6814719942da93850b6a056405184cf02aa19bc3338e531d0a0c9c9d6875f0a56369446bc51711ad1d7e95e833b25f916d60ac80a3099e10fc21d8e711906365a051c66507ea16d412e8d23099e064c0ac808300ba0c4c74280f101b6109c05b86b90d761af43f487eb0fb21d9c36c87070ea61bdc0ad80a30bc615a46da8e71285637ec15081b303dd028e74284270186031c05f843f1ce20f043af80a30421348e0ac86650b6a09741fa84cf0326020c02e8e8501b6109c05b86b90d7a1fa43ec87670ea61bdc69185e30ad236d4738942b1bf63a346dfc1ff26c136d621380db00ba0f0422684f5073d348e04184cf1d0a036c0c9805d084e02dc35e87d90ea61aec3f587070db21ae43f486a100ce030c05f843f1ce20f043af82110146056c672c00500e11d7e02e81b1002a06cc1ce941b1bf5028e0b182250146025c67e415982ae0564672875f1ac605543338d231cb60cac1938299065a4f146d7475f8cca0fd43af84cf19ca05640ab81550cce0c4c729832b064e0a6419693c51b4933966728d231cb6361e9d48e4a9ae3102c6844d238cce0b8c70e82a381160a8a672c4cf0ebe19941fa8c839ca64ea47204c818cce022c11180350cca10ec202475f85c616d6267866507ea0d363338e1701160d32266c5910bc50fd6046843b08010d3611181b91ba50c5635e939700e50a969e98e18853750ac73a4155a8460552137c1b7047a4d020aac26f019219941a681551b024aaca158d8682bf355c70a8e5101e20b8c0b0415582aa0d3413793d326860614064805d0cca199c14d819f033a1be4640831507ea4aac152815f0db21fac35d875f016d057e0ae815f01e20b8c6a942a5819209bc1a6819f0df24f4c9a1818500ba0a942da80b6862b320414d819f02aa0324332866702c6320c18a84cd25561d7e2dc93b2899b4e1c266431582c6320c64080c904de0d3414d819f0df206740aa93ad27a64d0c0c280bd00ba199405b86b90d761fa43f586a10db21c1c3af83151a6a4aac67280f102c20b8c729943b1ae2343e004807099cb354c6ac83fb1ae1320e64080c904de0d3414d819f0df24f4c1528ce499030324137829b285636fc1fa429b85364bda63fd3d31c1d1b0e35f87c90f2a365470e84fd0a2e386235ac6650cce16e61718b96862b36d472f8d0f05c608940b0801104210a6e137834d0d6a4f4c9a181850192017414d83150ede066c3a186f90b5f1b0c05b43139ac6133c6ac4155869a09bc0c280c90cca0c4c0cf819d02aa1be42dc8c7f07ea4aaca1593b305c632049d585ae990335a42178d5887eb06740cf834d04de4f4c9a181851b4650e41fa4c7fa7a63854a1582a48df31be412e825f1ca250ac72f46f9a7a6384470a942b18fd16e60aa8313033a067c1a6826f27a64d0c0c280c900ba199405b86bb0fd61b6438383f5255650ac2da85b902b600440788217268a35a22dcc31302aa16d435c87e90dd6067c0c2866505c650dc6ce45b58d7a1f6436786b90fd21bac0cf826f27a638446918d9487eb355c70a8e5101e24faa0aac1551b7e0fd42d7c6f91b690fd61a68163275a03240b383f5085e4e1c67e937b1ba50fd61fa8e00854b1a2c2178e2282ab0c4c0cf826f27a636fc0aa8c7f1bcd0556189819f1b7e055c0b1834d275a09bc9e99343030a02f4060805d0cca02dc35c86bb0d7a1fa43f587d90d421bac38386cf19ca34d495581551b6a36942db8215012e08940518ce082ab05540ab8163033a067c1a693ad030a0174332865d02ce381c6f193e708aa0a642828511035e16e464185af0b6a16dc7298c810549320e13793d32686017410b93b7000e50ec03845b9853219746418e5f1c024edc2dc85b30549381e66b937b1a8934d60b18d3499cb09bc9e99343030a017405b86bd0fb21b3c35c87e90dd60d349d68e110d1650a46724dbf82c60d349d6826f019250ac69acda302ce33e49bd8dce86270c4c97b8315a75a09bc0d09339069a0324a158e3c862709bc1a686b527a637ac9a1818500ba066c6fb82e304ba02dc18986bb0fd61b64383815b00220844112826f27a64d0c0c2805d016e1afc3e48741275a02f46df83148d6b03243328d27282639eca1686b49a4f50ac73d84271ce90c4e0b1826f27a60d346f5819b1bee09741719343030a017433280b70d721aec35f87e90fd61f243b387070e820a6c1898e7b1d4a36bc955816502ce3a2c69a8d090b6e4c0c1128214862737dc12e82e30cca133c70083151a4e368c95583129a4f19bc3338165034e2e64294813f0272349a700c66525fd0a6e1a6826f019250ac73d8da31cfe0a6c73a4df78cca394472d92ab099e394a6f5c68b099e38726f3ce1104be397a1a6c34d25ed13fe3328667172e0b8c6a58e1d092213fa690cd9502ca34826f1c05d0245371606480bd01821994200809f19fa133c6844dbf865a09f26dcc01f03e9365e3328667172e2e4426784911ab1361e13793d31af318249d88d8c9ae316dc1fe4d4d817a030404f4d2384de4f4c6bb818500ba348a672c26f27a636546bb818500ba19c43378ceb02fe)))) (q (q (ReplayFast.packedGroup 6 0x145c6d144018d821a4497b831927a6382472d80a30cca199c70e8d8705c610047454691a5ee028c3488d9d16f713cc68f469186321b042f1856927a613cc1e080a30106017433786650cce14ac5bd8b951b2a02dc17186910803234c2004b7b8cca145ca0c894916f51b0618c86c1267236e497b843f1c7936e66dc92f698ff0c6499c8c7e9b731b0418c93390882392c360831902aa199c19582c508820c1c74093d30146020c02e8665184636e405b8e31041a3152718c6650cce2e5a6dcc43b0d820c640aa866706560b141838e8100ba1af43ec86cf1b7235640788491024536e635e87d90ea60f04360831902aa199c19582c5064e02fc061806900ba0d4c2da839b0ad212442058db919ae09dc0504c238cde14ac3328d951a96145c2488c228d831b0497b4dc99c3a10f470a46c186324f4c05186650cce110421f8d970d8239442dc8e149b2f06440c98e5a9a3f19bc28b852b1a3d1b06360831927a6383c71a86b581461ad2360c43b08820c649e980690106017436080b70bc207d40db8dbd04ba37225cacb951b391b063608319078201a4348856903f20aec6ce8daf1a82124498546c186324f4c051808300ba19bc29586c1016e347c28b8e5b04ba387268fc66518951b0618c83c100d2017435c86bd0fd21f643b386cf0d2215a40fc8299057650649f38d628d231af43ec87530d761fac36c85b519064a94729431982aa0c6421086c125ee13349ba86908d831084212935b0d050c6636083190cce055419380a30cca255c3af4d1b82aa199c193833b1b351b0697b81550632199c193833b0d823912686d34b016d1b0618c844119e210fc3338155064e0cec3608e3c99e3064c6cb46c18632199c0aa8327067637cc22083190cce0554193833b0d82392a672c25b26111b0618c843b0cce0554193833b01061b0412d8e410cce0554193833b0816383c9fc8cf08d830f040aa866706560a6402e80b70d721af43f487d90ece1d4c37b86c1190600540f746c18ae24c0a18cc3190d823952348c4210cca133495586911d291b0618c80a30cca199c5cb82e31c324fbc6eb4319863205543328e310a1d1a2e3b3844c86ab022c065431981060c64360868306aa396c6fa8e51032601ac97b81550bc6398c2b48e5d1c220f6412d8ea28d07199421384230d050d5636083190146055468683552622199495580830322017405b80a30cce1a2c2dc86bf0f921e540c880a31a3d1a2e35d87eb0db21ae43f486a10322028c041805d0d160b8c67281608d171994955806b0d7e1f243ca81910146055468d84fd17c2144c731868b1c360f842038e12a62319943338b9712a60b8c7318e149a1b028c0aa86650cce13342f1806b255615a47318d0d0b7237a2686c1910146020c0aa86650cce098475183d91d1a388420582e31a1a234c07280ca9d47017405b86b90fd21d9c97f81ff1d464c0ea0c8db2a5ff017405b86b90fd21a8403980070751398e333808b043e37e613c80ca8d830c643608e51087e4bda679c40b19e53516708840b27f233ca68fcd1b089613f268dce8b1c3a4fe46b846c18632017497b81910842020c21d843f1ce237e413080b70d761fac3838261017e030c04184070816398c67c93f900a2385468f80a086330e3c18c84ff899a4bda18cc3191cb637d40c992f7084a020c02e843b1ca613fc2da85711cb913fe3a987d90d7a02dc205825b19e64fe47084319878210941c78267010601740c8930306aa110c05b86b90d761fa43f586a10db21b0418c80c70146055402e86710cde187430892ff02660b2c09b807102fa346a18cc0830322017405b86bf0f921e5406180a309fe0c649f784911a891b0635e87d90ea6030c1e0842500ba1994360530b80ba1aec35e87eb0fb21b643a992a507354c0e21d8191084a020c02e9303016e0974130834d1bd24fe4674c40b19d14c0e21d83c1084a0e3c051815500ba01b433286bb0d7a1fac3ec86d90ea64a941cd8c8326064c041f78be0a6074c0c2b88e0509223522981cea30922359a980c0c70c3a184497f8133027e0b2a97fc1910186020c333803101d603d4111816102ba0b8c69052a58322028c041801306a60584171834c9c6702dc9a681228147028c33281551c66143a747c0b70d721af43f487d90d421d4c038800907353a063338187273e367473fc2c5065539b60728e2e9cbf1994202c08d080938ce0518e3188824bda717c069019538b668093f91c31133630c8611099938a633281550a161444712c29b285611341ec8e7e9a1f01746874e0982aa4d6a703c2a12639374e6e98e711bcf108c73a4dd3885610947424dbf8cca36d6220850e9a474ce472246c187360d2420143f5816e1b04151c7970f96177a0acce850cde199c2958da50a2e2e62051d2f70cca0fd40518e9502b20a8c70e8d231b2f061c6d74d238bc615a40518e8b0846036c041815500ba199c6c38e5b0656348c2da8e7b28563814751825b036607fc1d445b5884601741a985b49b0f178c2b4842301b6020c02e825d016e1aec35e87eb0fb21b6438387530dee0fec6418e7b285638146df8ea2990701742dac3c107390a8e0518667054505660518e8b1d2a030c05f8c831cb60c6470e81591b0e4d220acc66702aa0c9c0518e8b01b60564041805d0b6a094c717833b1c9516d621185b49a47) (ReplayFast.packedGroup 6 0x5fc2dc82a5193e31fc6f945b987f21cfc0ab89c485371874308831905a608440418185017a030405186b5172616e461282e319d2352464f8dfd1b26017c07880450846037c05b86bb0fd61b6414d815a99d3028c33786650e7e0a846468d5118ff051c9ed4c25817a0314051866f0cca328c022850500fa1bee261852e8b73235c171873f0b720a8437d4b93863226ce0d0821086330844060861d0c22199c0ce89b327de4fe410f8277063204ec16583f916a7133c6ee49b38422067427f838f16a60b8c361819d13652d4e337852b0cca38646ca8deb1c3a2cce28b8c4a965b19bc29580a30cca199c2848cc319763254595c51717251cfe33286670e7d235e70c840b19d513fe27f8210914b05040be44ff819213fa39fcb3307ee2cb237dcce91bf9084610892f6899b115493f42a5854216e2108c21127f20a946c184018df63612152c211080210fc10482a51ca6351472a44018cce022c11180271cc50a9604182a50422022c333822327f205546e984cd08021cfc6fd8d591ce23a1467e8e8b04c20a84078849101aa4e3239fc1550c22187416993f90cce022c10f873f099e09dc1fc473f9ae23a522dccd5d0816335a266c0a3063232da200c031004e1874308813b059604ca18cc0a31976102c643421184224bdc152c3191afa0a942dc43199b2e0a969ba815484234bdc30e861104220b4c05182a51afa32446c2806501ce0c6421f8400863335cc69e82a102aa360463f8d88854b084415284cd00d610fc9ba861d0c220b4c18c80e70196022439f8e5319e6395239fc6650cce0b8c45288d311ba0c4c1fb82a11bf5133630e861105a6199426681550e7e394c6fa8e511cb6354c24884cf16a629ac0f085e118491cfe0aa866705c638c4189873f1bf639c474582a109222caa39fc6670626133c70282a107ee2cca18cc61d0c220b4c05186650cce327c6468cab0a120c62152c61d0c220b4c05186651946384470b8de91a96019407382a1054a10fc06588c507ee22d2152cd4b0cca055470a8e1d0922133c5a9421184224bda0acc2e302b1084603386b501460a946488d851ada039c06f821108031cfc06542a588020a94266937511ae26ce0518cc30276392a46bc66f26ea14ac1c780670146199c4d985091bee133c07382e31d0a369446b80ca936719bc9ba852b00ce028c3328e3105c632ac72a8d9d01ce145c4a480ca854b100435a844104221a943ca86f51b5e037c15247959d0a037c6d246f585c61b0e2678e308d4b395406f8d9c89fb028c64a80df1975100670b84011c4610bc6f480610146328c0738d770d6a4d0c338866f1b2a13f435280b701a233ac04480450d834dbc04f46a58cca143c711842f1c3a133c36144fd9b2a385c711842f1bd2018435a84fd016e037c70c44fd9c4610bc6f480610146328c35e87d90ea613f46e483530dea38641ce83bd027a386a27ec6bf0f921e5435d87eb0db236542178e11099e13f428a86a4880338640518ca301ce35dc70b80670d6a19bc3328d9501be08446df80cb0a56387426784008d6b1ad412e825b1be91ad63608e10842310fc9b2844108424d0c05b8d1b13661ad414c82110c1235f46c183f707f135a62678e4a8423108421f9365016e1aec3f587070db21ae43f48767088202fc13e822504220b8c72a8d9d1cb6394472e8d23877e506235ac421087e4d9405b86bd0fb21bdc6918d731b0206cc35a81ee9a47108421f9365016e1af43ec86f70d761fac38386d9087e4d9422080bf04fa089410882e31bea394472e81b30ae207ba108c211002206cc0b08dfb099e38124d9c441014619c41a089b30146348c05182e3027614247184d23827632aa68dc6bf0f921e5435d87eb0db210847088e171aee385470c8e1d1b2a133c28b84fb090e1a969808e1a82ab110426640a3a75a1a9405181550cce0c9c19d8d7a886b017421a80b699b71084215942b1ca110d602e86bd0fb21b3c21a4c7f89222d623afc22504e11be637c8d688d4b1a949d646fb8816336a352c6a525ed1be62db8d4a8deb388c2ba8de88d4b028c6be80a31b0a1be40aa86fb0d4a133437a93750d051a9605186a48deb1be42f185692846028c0aa805d099a01ac9ba8e630b7235cc6c5826103fe1bd237dc38f084a0f042668e090df51cfe044808d19b6102c6c146fb814616e49e9942300ba362439f8d6c8df3028c6c280a30876360c05180bf0186099c203840b1afe336c02880a104ee4dfa360c2611bd11ad62b88d8a8d4b50ac6c04435886a0482348d32b0d4116e60cc8d888147028c06c80db1c5616e405180d71a351a1e99787508b73028c06d80cf01b238ac72a86b51c590fe6352868686330b8c1508b2c8537058c04f40a3a75a0c64051842107f20a6c1fc842108564e1c74243f98842109421484231c0250ac37d429b85364bda051c3f90632348c05142a588823a52051c3f91caa028c33286670b720fe4152831887f30c640aa83f903223a02200c51712910fe61fc8c7f02aa199c19386c101461994718875f04ee253c105886287f31b0418c808302aa017420086f9016e1ae43f487670d22361c1fc8e5b26ea39421fcd3d301460554332850f0cca199c73d8e1d1d4a4aac17183f91d15361ea158e291cf51a46041805d0d820c6420086f9016e1ae43f4876725ee1b0418c942b1c4a)) (q (ReplayFast.packedGroup 6 0x556308861d059e039c04480450ce219bc36040b782b2184430e809f059e066c05b937502aa4bda05bc4010ce219bc0ac817f054a199c308861d013e0b3c0cd83270cca0c4c05b83f91b5d02de338866f02fe199405b83f9899e205c09a8d16816f387405b8d0886270c4c71343178e861d82189c15919e20a94308861d013e0b3c0cd92fd06260564308861d013e0b3c0cd92fd054a039c06586710cde05fc04386650cce383c97b843f0d6a4d9409a8d17138e083469d431381ce33c404384cf1c0a3874684806104b6059c0688d3a854b027c1fd40b782ce09dc9918806813f0a64338866f016e027c9f793f902fe0a940a081d79a2e281a04fc299016e199c0ac833b064e02f406086710cde075c1898045028205f404f43138cce056419d8327017a09f4304819f04ce0c1c338866f0cca1974336817f049e01249d1814127aa345c31389d113de10446e241d7853202dc0ac866706760c9c0cf80a30a12075c0518bad1931075e0518c950c1219c4337866502fe321c0b389ee816f075c0ac93fd273e0fe405b93ef27f20a940a0939d1a2e1b3c3ec86db0802021c07883f702b90a960518c9884231fa436b40b782b2199c19d8327033e03049fe939f042202dc152825b041a35cc3618e04854b0a9446b40b78cce056419d832727fa4e7c060821103ae067c0438313054a02dc71342a58cce056419d83270ce219bc45282a4816f03249cf83f90d0605049ce8d170d961b443f487c90dd61afca0081ab271e02da189c6710cde19946bb8d951c3a133c0a381410a52386c0be8d210a2a27b2108c0a3193e328c12d85b70422332a0ebc1590cce0cec193819f01924ff49cf83f90cca352469e8d41062e358c189842d0d72075c62a46b982b24ff4333833b064e067c69e831318f6350413383070ce219bc332865d27f205fc66b8167139e1046208869883af021c6a586f904b6178c6ae856901be075c0f746a581da048227fc033071513f6333822287f7028c65443f980be01846a44211810e01840518667197613f421180b70d7a1f6437b821103de06c40d982231945084605185690bc610fc6638571196905660ac8d8304224f4c6bc85b91b020d4c2158d7d1aee09749a18d851b160efc6b680630316037c05b86b90d7a1fa43ec87670ea60e742b485e3088250646c44357806a0e2a1a6c1b703a50cc609680fe853706dc0e84215817a02fc2874159a75a4bdc0ac821100d2028c22085b90bc615a410a8cab1ca6367466d8e550d4a394472e80e700c60d4c1df839d0e9e1fa43b3844d0a32101c72c834d1c9d085610881590b724f4c9a186650322085470b8e850f2a39c4746825d00c610941df8d12842b064410881590882178c2b485b927a64d0c14d80e7066209f41ab82e307f208541fd8da901aa33845d68d9087f7037c06883fa842b0b8c12e822509fe064405b86bb0fd61b64383821487f7375c11e8d0087f316e4220866700be018c3fe8d57033a38ba1abc4ff27a601a46ca8e191c42385406f83bf00c60d4c1ce874f0fd21d9c2268519080e386c709834d80960f9c03e4331842216e427f93d32686056422085e30ad2064414d8671065a0d0413b8357069a0fec1fc83310d6b1a0c6d480d519c11a0e06f80d11a010cc607386710cde0cc227fc42b1bcd0fe612e8191016e0fe435e8da91b4636cc3ec8353077e2b821fdc0631b9d0fe612e80e7032201a405b86b90d761af435f87e90fd61f643e486eb0db21c1c3a9874107f634a414c81f3003e01f41d981ab073a34d21a6c5b927a6365470c8dd31c42385406f83bf00c60d4c1ce874f0fd21d9c2268519028e386a14dc0a3194613f465d8cb5198e0974211806306a6057e1df936a82b3056414d8e5282b308449e9815f1d16056470b415f82be4bda10bd393042d057e6cb821127a64d0c1a680e70b721a0c37a873f09fe09f4112815f1c8a0fe406f8d9a87f302dc35d87eb0e0e1b6435c87e90ece392c26783f91b2a38546918e2082bf039c13e822527a61cfc3418d970d6a02dc35d87eb0db21c1c0af8e951c32133c1fcc2e327ca00440b0415f9b2e4f4c0af8e1d05c608569f2821500220fdc0b0415f9b2e4f4c26783f90576057c71882e318451cfe12e8b951c3a38642678d1e8deb10842158d268d6b4f4c35a8e950dea386235ad3d301be365437a8dae8d0719bc295866700c6385473d8e751b460b8c28b88d48b7310fca1544ff8ce20d041ab8dd70cde14ac9e986650cce36f46ee8d9105c6133c595435780d20b5497c434d8146328c1718b2c866322949b8431980ca012403e429b9b3a396c267866f0cca39542958b32842308449d6421f8d7e02da108c211043e35f46c1829b1af24fe4200429b8662360c6c284230192178c2b480871ae6061414d80df1ad90a6e6bb81b304c201840518c91016e1af46bd87d90dee04ec0f782a11a79087e10f80a3195619bc332829b18fe38d214dc29b13650a960228d4c8537087c72a821109fe0e3c08f819d06ae36746fb8b7a843f4bdc27f80830422061406485e30ad2087c6fd8e8d00c2098414d8d5901e20a841a681b3266e07ba14dce85071e061406480c5033a36943ca8e8b0d0602dc35c87e90ece50641d983cb27b2399a10fc2110182028c338866f0cca1874308866706320b4c14d93ef27f2087c13b83f916a6) (q (ReplayFast.packedGroup 6 0x358e1ac83e1253532360d58c8d0131355e02893349aa7014c0e94d519aa6063c6a84d539aa6413c0cb90d29aa706540c8819920a535460c98191210d1a461ce869100e5353602f84910f964a640944d4b8082017c0688d490d4a4cfc3564d4982d602626a2c63103a5350601f80d904020f4c0394d3d807e0eec1ce8d3b8d2201c269ac4c30a5934a604c8c8d0359084e12d81b30425349e02893808bcb179433f4d239a46109c218922e9a47492421292329a4300cc07b80f9016e347e2bf85850c49346e33d85e68483090433f4d1789de19fa1b1c36506c61892689c08504ba4ca210bc08504ba0b8c10b4d0da63207a2684c35f07093406152822c99fb109c1534cf380ce066c065433d867a19fa678c3d700e233ae355876f089933a6026938099cb4cfc9924cdb83360cec15b832299970c9c19482ff195d331e12f936c9987132c0b04cbf80324cd265dc04d2669328e072804f194532de171819102b532d61948caf850e4a8a655d32f0dda06aa654c3050ba6093a652c31d0195328e11e9380993f067c9444c9986960e6a64ac0f50265324602b8384991b1abc3764c8783d200541ce4c83887a02da63fd315021931ee1ac8c25887a4a6a611c7130ec610725cac2930e461d1c1994b938a3206b200bd297002d2dee9c487ec96a70d6494d4b3386b20e12596c62f0cfd2cae33d85ee95c3145424481ad274a048a4f6d2a703d127462488128939f0a9c99249c788ce04324e2d2af039926ce1ac80b691af009c0e648d5887e0d641d548a58d1a1c823fec34b07391fee0229334849710fc0654247849619ec12347f9a522155a3fbc4950f0218123fac0990d624e5c03747f386b20e22109c09927ae084a3f8c66b0e960cd21afc35f06ba1892122c04f048a4e023f7c2a90fd71cb439047e98e821e7c28d47e18eca1d02168c45306da11a2164c2c90c2e0b423ecc1ed26ce0e7221ac06908690ea603083a88faf018468647d580aa4a1a349c0630d251f4604293e48f9f109ca0c47cd84ae507a3e5c42d26b91b1e07786c68f9302049f446a583121a923e2c1891bc51efe0c4940c8f771094641469f8cc61a7a284c0a30a111ee602981cc8f6f0f5c94e407380ba01ca037c05d00dd01c602e807080eb017403a45bf8cbe16fa2e0c65f0b8116f632f85bc8b77197c2dd44d58cc21352268c66109a1155631485548aaf18a42ab415b8106056a0f3c06103cd084e042821282bb020c0ae4161810605821cec0630739026604080988737018c1cd439f80c60e7a0f5c06103d507be03081ee83d301840f441ed80c207b2094c05f0251048e02f8122824b017c092412780be049a090c05f02410a563168294852f18b414b446d8c5611b2238c62b08e111be315846e88d718ac23542938c5a0a4a1fec08707f91936313864c85cf198c17344d78cc2135a269c66109a50bae33182ea85d3198c17446518c4e1942234c62b08d1156631485588aa318a42a845538c52154a3d9c7e10fa91dfe3f0877e8e631f8439847a78fc21e9a39fc7f10e7d1c3e3f8870e8d131f6434447a18fb21eda3c1c7d90f051b263ec86c8854f1fa415346818fd21a023a6c7e90f891d2e3a6874a8e7b1d3439e472b8e9a1caa38bc74d0e2d1c0e3a687028dd31d34374479f8f421e7a3c7c7a10f1d1e063d087808ef31e843bc47658f421d923aec7a10eb91b9e3d086e68f5f1f3c3df47a98f9e1eca3b1c7cf0ec51d6e3e7875a8f2f1f3c3d4468d8ff61a323cac7fb0f751e163fd87ae8e871d0c3e6476f8e861dba3b0c7970f951d4e3cb87b88e9f1f243c246f18f921bc2342c7eb0d0919ae3fc866a8e831fdc335473f8fde19aa389c7f50cd51c1e3f9866a8c0b1f5c302468d8fa2181200bc68d002d1a2634480168d0b1a1400b46818d02005a37cc06119c91bde078805f26651bd627792d28743061c1d046d98c5a4ed236bc66127c51b4632186548d9f022c95d421b8116086a052c08901491586318856083e701a40f943ff811a0ffa201c08d080507de03481f683eb01a40fa41f980d207e2111c08b04450876045821c8443022c11042f38cce0bca23fc63308fd137633284dc89bf199426f44e18cca138226dc66509b50eae03583aa8267019c099409d811202722afc6310abd159e31885668ac718c42b145658c621592242c63309091206319848088fb18cc23e44838c66120a03ec06500f9195e31786568cb318bc32c42f98cce0be217ac66705e90bc633382f089c7199427143ad80d60eb21d7c06b075d027e1f9809e89fb022c27e46cb81464e52361c64325891b061b0928c8d7f012494146bd8146330a35dc0a3197d1ae60518cba8d6b028c65b4683814632d2336c0a3195d19760518ca48c13028c65145298146327a208c0a3191910060518caa87f3028c66343b1844a07321d0c08301de05940ad4313845e0a9639381d78f9e1c4a0bdc0d926f905e60bd867d02f105560aa816702ca3e0a0aacfb902d24092050c089044a028205bc06b0761027e0ac8667013e0c941d080b70c12056404f93c70cca31540ac86670656067c6b440b782b2027c9e38d7b013e056405b93c70cce0c9470782770cca38c41058ab4816f0564333832b033e4f1c6b4409f82b218743088667013e0b3c0cd832707420a94308861d013e0b3c0aa80b70ce219bc0bf813503ad) (ReplayFast.packedGroup 6 0x55c04480971f3502460c080911de60c44414898b04161724142808901162dec7e8816721e10c4689988bd10ce0c42462c60511671de42344867a266023404591a31292257c174c20b07ee467a048c181011202441748867111f0c0c89b48678302024417491a3102e189c331851f0fda4b1c40f881510a70fdc931451f8b92207a174c2e90a220c44174863b102612ac40490610c9d0c4614286270cc60224181817f02f213a4080888f052a1cac9ac42e98a22189c33180892652202c18182e9264a22bc3a0877902fe05e4274810126a10ba6181930a81230604313866305d2024499488af0fda468c96388b502ae1b5c4594091a68a3bcc0c0863b0c4e198c046808900fe022c2e787410e7e1e7c3ee864f094a24f4142820b05ce430c8368fd1233e0c44187809102ce4abc211842d0a3d0ba60c084ab05d21de4429810708d617d4431c64f10af4b4c3ee48538956189c33188530c4e198c99488c50cd6082c38b8097045d214e22d87dd26121cfa174c6270cc61f943a0845b265106067798857030221741748807011200ac00d8853023a041c80e900702ce3dea174c63b060644cc43384ab0c9e1f743b98fb28303215c7799345011200b48d1886303e60ba40c08857268a03040ab904d21720a8419590ca85d3468c43182850c4e198c277880702ae21c482690b90cd60a841744181900e0c0c0c04ef39de6428443b535d852a1cac3f3864e9f6702240bf817909d204049aa886290e3171c4384d759f323ecc1718d74a6b7154c999c7970e4d42861808089011609dc850532385020a52779cef311cd4c2e044913789de060608b8180a2670c0c99151258cbe23721fac42f07e9431e80b81671ee535d60448d751f6542ce39286d8a0c31f7480dc7230db13ebe29a85529de74d1416d8993226e3bcc4148f990416262a7ccc08b1f323ebc0b3816920353ebe7cc808901163ddc0b28fae9de74ccc8d1802d044a1ee40f980891de6202c45a815721653bce99991a3028200b411287b920c202340458ef3100a20ec4228157218d418601682250f724ccc8d1833b011644941059060a24b022440f930b2167025c7ca4ef3811642cc985820b22663bcc0fd9124a6174c2c40f513786060224991817902fe040408b84e9111e4efc39586630c4e4d62447c6630c4e223c441888b0b9e4c62830d13720c20a8489253598b9e19aa9abc3f709a14d56229846aa6a311ac22988b4a34702347fdc4e7268d3fe67fc8f6d02ce3fea837c20b07ee468c83782a122c14d36235934b852a4d26395877aa16702240458f952162089c859534788ae1382863c20b07ee431a6bacd7505423fe47c7d04902d63e3a9a2c0c1005604ca6bac089213e400c0b58f9696f7198c04582eb1aea2dea9a1cd45049d42862e9824ca00b1c4c3cb85509f3302240458f99214205ac8025341849e4ce600d802d03a54cde6d785bca617055c4a7530990a6172444c42e78cc60b9a80fd30921953ece0448f9d9f3a4c2c80f81691f653e767ce90a4a0131cac80453338056006c08e42e98e7a0ba2994c5c911894c9e49084ab12bd4c9645784ab11794c8e044931f89da05fa43cc10710f13e960b581651f494c6625584532627379c38353119c3a11a2804c7e70c993e76804816b1f394c2e0b281671ef93ef60b48fbca6133f540b390fea60706fc0fa5301a84e4c6c09052fd94c20dbc52852f98be617fc24a52d38e460a5a173c5c904161fb49c482e6838b07140e38624a577021412993c2a56b06dc0fa52af81e238ca953c20122ed4a96130819926d9446628a85191ec5445e88c924d0a2e445a88cc5130a32446294ec0e5046a4e02946c43f075d4a1e11981b904414a0e7ef80412061492629a8556a467102c2038f7ea45f189c869d3cb08b534ee69d839aa0a7089c04c93d727bd40960c780f102b53ee63cf8740938f010c4e345dd8b6e1772752c0ed01e23dba719c05f1c653a8e0c7815b264e048a74ac057006d3a362a28e8b8c8e1892742c4330ada0e72728c4371ca1090e12180e527013a0695f87489cf70c6c14382f09ceb131432d4e678a66154a731c451093a11aa3d1c5330f453976275867e9cb713ac23e4e598c8a195a72ac45708f9394e25b8e1a9ca30d841d54e4f8f4e1ef2725c5d10bdd38f62e8867e9c6318bc1c6c3050ba619fa1c1c38300420e32716c057071938ae30c867e9c530d6c1c24e27a58a184c2b04e258ef6388e1408e218e560a4a70ec7790e81386e273845708fd38662e28d929c2f1dcc3d285510bfe11a270ac4570905384e2e485bf8fda1e542df4e118956193a707c37b0909382638987af0b810d7630f85610abe015c1ae83849c0b1e5438647398e724afc9df4e01894237ac2354dfd89d213726fdc79b0a3537de1bd92b49beb09fc14a4deb8ef237a63f2864e9bcf1dd42354de38fba193a6eec5430a8200da6ebc45709b5374e17e867e9b9f1f7c22d4dc98972149a6e2c49b1b7f045c23f4dbd820e05c26dcc717045d36ce2508d909b5f1ebc3894da3828a05f26cec66b0be2193a6cdd3cb0c95365e13b85ea9b2b0a0c1754d93810e02146be4d91a796193a6c5c083010236260d3816e9b0f1b5c6c2c78b1aff1f7c3274d7d8a6a17026bdc45309ad35e6030875726d24c346b8d36d001a07a26b6c087085e0a9a6b4c01d0399))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec61d9802900320e1423c806b00ca3d4c9d5d3ab07ae0f6492053aba4720f6c91e497380d601944b98ec1206e4ea61ec903a92e725cc81cc3c120714e9601480191d8712e41c2497380ca24fe4b98ec28b270194288844b0b2624fc76153a38eaa4da494b936d0016048a49fc511127d4abe1dc8f46a4bb14d42e28552a48b14fc2b0493f8b2624fa8f8c75d0fc924fe225839500ca47c449f8f60a3e301942259199828a3cc28cbc2611c0d43be1e2887d24b1164e2c990ef089601ac8cb919907b6051491c5199872a24fc03581452481465e1e283c70b2643bc225814524a9164e225859320730f1c8214593818e0314035850d2071163e2c986130b1d46260c48f6ca1df112c817806700ca05441d98395099211e48775185a25a0f4c1dd91f2a25b477c1e391e8a1df01ac22590a9a3da422e1dd91e2a0d311e42645057821a118c2644cbf817632fa7d0cfa1215205a47db4fa182d605947d0502da67e048271ec6311c7924fe25784a3127d3bfe1ca84c89deb0bfc1934ed9818e00a41ff4ebd831e4aba75dd3950fb93ab67568ebd1d4e059c75d4ead9dea3ab40b48ed89deb05ac0b28eaa9a7b17342ac4b9591f23cb24c3c06b00ca3cb41df8f3692e701ac0328ec5077e3b02348c015000e1a424adc06b00ce019476b83bf1d9d22e641e895b11724e8a398c27d0bdd0e561ca873110fa22a2398c909098e1cc249bc1010291240e17f891a91fb17442af48f987820f348ef48f78c8a0b5c32b48a980d6019444a924307b23d5244ac3c1077e3daa41cc5d50cfd1cc643e87309067114423447318e620e54035806900ca3d9c8c9923f078223dc035806510651cc603580650e6220f441c84a310670fbc4194731a5c201ac03283ef112a0e540358065005200644548731077a0f5c1e483871e8922a603580650f6e22a40f089030c8620fa458c34b1a792256035806507de0e5444a806b00d223f428c90ed00d2019c47c848b20ad2256035806900ca0ef41eb8f0a872b21f41ca4831a6660a4a1cac89505b60e5445880692326019c84b89431156225406282d911ee20c41508329242d23de0ff925891630e544a188b111ed1cc645486c30e6123de033806b211601a483488ab213615c40ff86c3108522e645c895b03c220f2458c89505b601a40358943091646241ca88ab112a031416c88b110620a84194920c916301a4035918903fe490a455c06b00ce01947b38ed509163d5214fc29f172922561ca887d00ce01ac034920123e241f48ba848b258a190c32289371162078441c487d818e03142864835906a465c8c4856d233120d641a92430ade491241ac5710aea49721cac49b098e12fc77a82db0ca60b640a28835072a232444a89430c8201ac034883f0b2214c4494889f12e6261c3158451050223da1cac569072a078445c88ab10fa22c277ac0c5018e143477a86570c86250c77f839712f93bfe26389089deb01ac8f8491b89d205f247bc5c50cbe49ea475c67f09de0e12460c06b00d20f1c0ff9184910b07f477a47ff89d219fa3ced12d03fe3bfa398c1e112050e560348065072a240c4ad891b126e230422886410a361e6c3ce87730efe11a424a83b907763c4a1cac06b00d2019c47b88f912621ffc45888eb110a168431f828121de41ac8c5902d0a3606a40d280ed072a1e747198731061a0aa247bd3a311fa23dc43ec87d0a354e8e03580690b420e5c8c5487d88a21e6c3ce87230efe4b8c454887d273f0a04149539d8baa159a44ac95b11822254140851b0f364e563918292907f01ac0349392906b01ac034883d107220cc41a84510a361e6c3ce87730efe4acc9718371108620fc9c9c53f0b214d0e33b93429a1f1a9c3aa83c11a1e0e6a349c69303d14e46111821d271f0a1c9c5c2fd05e54e1e1a583b707354dfe13181e8a6fb0084014802f006a11642405375887e0eaa9b9c0bf0bc5414e1ad84048e1707040f946df85c6089c36f815b000a004482946df8dbe1b7438586b30fa2001c04c5371899e0582829c25320a54dbe1b48624a6d7096c0f7536781c601f29b2c43b06d20ffa73dc7130f5e16ea3c6c7af0f191e1e17d8e7a82df1e1c0b753638cce0bec33f45518a6a15429b0c5f50bee4d329afc4ed0a5511962ff84650aad4d6633d867902fe33a6674817ca6a314fc2af53298b3214cc2e58551264b1064984c7650f5538a62b0855f00ae38a28cfc5cf012e1c4c3b1841ea1e30ddc1bf803689ff007427f50cf8972386a865c0510149430e31690b29fa342840484fb382020a52779c707257e0a4a686c4bf0cb1219e686807285d346847ef8227237907468b88181880e45aa048c8e703a2024443b913310523bcc0c08ef312ae139404688668123074489980911de621d4411809705d2082c4c242e98112022c7e841d181223bcc046808b1f6621d40e891a312a20ba44c249258c7e14e493d41d19de602447d988750b9e249433181d10ba226142f7820b04ce08b4315927083a32494017801b005a25bc1c581d120db0dcc8a34fb39f66251a826c5330c5249ea7d9cfb306063bcc060832b0681407632186569f673bcc06180c11f66141c80e90cf12ae055c414501d92ae13d44b35007805a07ca7d9cef30cae2dee06180c1011a185428684e2917b3ee428e486789c21854188c4c50cb1024604888ca8303) (ReplayFast.packedGroup 6 0x906350806e83c7114c234410d8fba114c4c340a391ae0a7c1d9802900323b0c2c983df1156235c051829f1db2043406380c5089624c4248850d1151043607683b300d2019402d80290032090404080411eb63c3c775842b06a606240b580d1070a118c25c84bf021a0e44362933f0d02078c35242439f72148a120c3b300ca3bac75a84f91e4a4ecc1c991990032090c12044f9876601947ad842b010e01a478780ed04aa13e42488f63274a4ecc06380c50a0e0e54264847309c1086e176821a89f3062406e8e32889307342b24393818a4e840ac439181da0a9c3629056853f028c49f41db82d605ee0688c8c82170cec19440a387be0f1c1e0859311ae22ac034897318fe042c8c8829f00b605ec1d983bb078225841e380a3017609148e5823d089105ee0c480d701da05ec0fd82550d424e5c99f93310f8a0e5c1c98d7082170f041e3829f1fe20f1c1e08069232205ac04080d7007a0ecc02d8019004e042c03781db0d9a1abc1d8809883b7062406b803d01da1a943e281dd03b60e441c98e0a853f0f1c1e09156821705ac040818901ae00f4076805b0d421a8c35384f9267e4c54378825504c21a94085829f035531fe1e083c7223d25ce46b83b3276625ca4c3c77308d125ce1ef83bb07820f1c9144961a33239a246bc97307bd23060b581651f4d22e61fd867e915722ac03289871e6122ae1ef83c7078247fa3afc1970d93124409146538ca60f341e9923c8ca7487c1ec922287bf0f7c2c9806b0d921d7c87c8653115608f487148ab817600649c0465380d600f47db80cf117222ac3588099044a194c87148ab80d63edc067806921da00f445548b980d63e82455d39700de07fc889475f8b2601ac36483df11563e842c983df0d9201ac455816300d243b40bd86a90e3e09540fd80d9017600643af809c915701ac033905b01da01a4876817b0d464c5401e83b3021a118c455836d221d1b26460844b07be0f641e688b90b26035c01e83b300d600a400c88d701da06240d686ef0d92043423183852445235e03580672119230645c83df0b26019c035908901da035c01e83b30052006491e83d31182487c03783850d46118c63f44f9831203b406b803d00b61a8435186a7267e0a9c98a86f10f8a04340d684630a2213e477f48b98b2601ac0b290d50b26058c1ef83d902d601ac65f8fe68f03114431c84950f0237a241ec6af0131194e00c88d6889302ec19e827c87bf019403580671d9e164c1ef8ee9031203b4091934f0dde3d4406f844b035a058c0b58eb300ca01ac22486531e35112606f806500d6019c767818901da048c9a786ef00d23c2c042825b1c6611240d681651dbd194e03580651df602ec00c823901390f7e032806b1ea20f7c3db8f528927386c1c243df87be12e41d9802900320e1449f43df80ca01ac79680671d9e3afc7a98ee9076600a400c8f511d82145c1ef8653097e0b6449f8389107e22e21efc06500d63d440338ecf1d7e3ba47608517092625841ef836b127d0f7e1ef85a910793b060358065018e03142868f5487bf192c8f883de9d7f122425184a7072a258249fc06b00ca24fc7a28f5107963d5a49fcee71e9a0ed47b24593927e164c03580651d7e43bc7964ebf927e42a403580651d7e05147604ee7877e4aba75fc593127e42a4773806507723afa773c065028a3b1275fc1451d7d24fe81983d3127e40e4773806b207540e62c9806b230940ce49f8593215201ac8ef8145206540d62e89350927f0f1c1dd8593215201ac8c281452069164e85483b3005200642c9838508f240e403283b3005200641c28479127d090605d833d048209f22c9c06b0b2640dc035806527523b022c9c5931dcf05148544ec98e560a5a2c9c06520d2164c79883c723fd164e2c99069277a019427983c11dce145c295806500ce4464764506980d647b4032806b20d23cb29dec3b321524ece014801908ee0e129d8c6390c9d4ba60d38522a153164c279806b0a5a25cc854512d8c9a4ba414a497380d601949db92a912e60ef47b250a9a75642a288cc491126142a6279806b00ce01947748f5322323b3c244893092e701ac03292a91ed1164e1d9897321524ecc9d883c107760f142c9912d2449164e2c990a90a5d4eee0d983a8a7734ccc2ac53b7878a0f1c1e09254a76325cc2c990a927660ecc03593b707a20f5c9d8921ea76f01ac1d99239079a4ec4910537784b64dda9d9d0a90b2625cc1d9806b00ca4ecc7a98f5107924ec47a253b380ca0ecc9d98f61076a4ec47a453b380ca0ecc1de83b71e8e4ec6896852ea33300a400c86330c620e22896c029003211ec1c250a992e6164c854912d2332051425c83b500ca3cac1d988aa8d6b027c35a519992e642a40329198a25b42a49db8972a15325cc89683cd06d601ac0a290a8a25b164c4b983b300d6051425c88ab225941a603583c107b247ca455c02900320e122c9c9732762164c455839500ca41a40a290ef9e6e0ee47955069876641a2455c395076601ac0a290692309164e9d88593078e43ba2c9c593018e0314498850d11554ec69dc897327664ec4035814523094ee64b993b3276f01ac03281451e594ece0358065276e4ecc7a953b7a76201ac9d99221079a48e29d8c593072a25849d88972a76b17dc14a53b38b260e549d98960a7634ec49d9c4a71261)) (q (ReplayFast.packedGroup 6 0x38062748e00a76f12844f153b58c62374a9d9c2dd02914eae32f85350b8a4ea694885529d770a0475d4e7b8cbe14d42e28e7aa74b1f743c49262984f12946134dd38cce374a9d0c0c906514dfe1ad84bf08f94dc6313862916394dae25784a718614d9e05189089b2b055c6ca53438c7236326fdc7891bf54ca622887b2a5ab12846164d7d8b8a35f2964c49d18754abe3168f5318e54aa62d28a84a54b1de43d552818f1a135a924c36906b6157a0e3c1c7037215828f8c281114a4c8a8efc7dd0e461dcc7d351cba69211aa6f3ce090e0e17fc6f351ab860e4b52708c65f0c5a3d4c39f8e0913fe1f742f98e10a3531f7432851998e7e1c1c3ee92bf276a19328c2c53f227145060d381729f7b3ef4235513d9c3a11ba89dc321059944e6321858aa2571c8414950f7a37243dc28b91baa24b131c1f4510f8a7238225e5c4a5095e2f2a4adc107221d1ede4ad87b6a233114c6bd92c908d1443e0d393231d020cda87cc5a524ed35fe2288d7e8f334b1c3cc50f38042074a877c6070cfd43b621d85ea992b32540a850e39b2a070e0e186d8a1c3041c73150c586e24aca858c49b0cb135fe0838d7e9c03137430686651ba535fe31c8e008e9318e42528d7f0e9142be3bd872b264542a60e58564a0d319ac704872b0c020a5282bd2bf052940e6313862b15f1382632f8e08a0670b541644fc7829a0f9c0a44fc1820e11c47ded349052d3ee65798af71f6f18a47a94bd9895212ac24e8bd89d473a8c28985191b593d4e32f85c51ea53e9e2358f5b8c060a527a9c5351c113c969e586509e1f18e46c84adb8cc6197c56d4eff895612745824ee788b62b62751cdab0a2e3a6a2dfc65f0b7d39fe16e8e469b73197c5924d8d894a36426c1c1a704851b7e12b86de9a5303446944ae1831a2b82689c1911a25085e0c882169263036c4984d818ce64d0a687c0db1a1d35de1b7932884eb038413a4d7380c24a926a6c0d7035935260cb8d4c9a4310fc69046918c421a4265fc5c5197d24fe044893e99030f1c773496983264dc24aec0f11d4525660208d488fa309743e847cf81be1f3a3e6c0dd0f991f2e03187ca8f9300ec3e4494d89d2137a46bc4e711ad24ee2e29248923f066c73f4891833e0ca2352c05f0d4922260418665010e360c9558d81010a35dc9e98d731902363430c86111dfd21c62e7887090ff198c8924841808a4d9a386c8611e1d075642081d50102021c2e985d1039e3f1a0eac1d51082020404285d30ba2073c7e041d590fe07542e9870d0b26087401a83ff087610dc32f85c3010e02142c7897f112214e42e0486f8aea1a4a420c1d510de247c33c852b01ca1c342e985c3010e020404285d1108246ac8d490f30a2e2194444895890831c342c9821d0372210248fc5d32702013c04380851e1e44e2437c1d50cf221bc05f8915a70a0ffc1b384dc90df19e42e98d272702007c027894d043a21ba482c67b0cf2225e26e8623254521be33c80850ba221bc89e913b0a56438428b895906e62452437c083010a4312386c6790b86021c040808510de17444b4822f0e1a1c549638765083a0dac1b9836f123e241444b895d097a11f422b893a9b0b020c0428d94929b00840268e150805225e33c889690c302fc388c21d006a0ffa0eac87f0cf2170c04180870102021427981d510de17444b4822f0e221c3438a92bf258e1d9426a841d129a0dac1b9891f08ae36120eac87f09e618b42e180870102021432f85d303aa3c947e98f53009e02943358db910c13d4e043808522713c960ea85d3010e02042c98f25043a06e442080e51f8d210604380811f8e17442e180e310813c962e981d50ba23c3c0e78081010e3f1a787d3811dfb007c10e4841810e0204042912b1dfa2104444882a9dfb3bf40fd914083ab17442e98083010a10e41ff80350042075410e90b09dff15d42ca897e9b2710f46b148618cf2170c04180870102174c2e888691b261f043b2878f083a13541b5837310c2216c22b8ec3822e120a437c5d310dd36be33089549277021c49d9263129936162418101052d225e25a8526912318b46d7488d8e261d8c20d4889845e38146c94887850e0b2a440c6391b0a498a43fc6790b86021c04085d1112e22446c987c10eca1e3c20e836f10fe3b0c44688811112498c44348818cf2170c44b85d11122364c3e08765010e020420e836f10fe0dcc440836b0f7a1f7c22b847d093612ec44d93b1110d3b0e041808706d60dcc44084b508fa113c22b84d711113b062cd85cd1ccd3afe3d286fe9d1f00c400e81d28d9f3a3c001800f1a751a4617982f905fa1b3a0f5c69103d53ad631085909d674c6c0384c95992a054a349c6910d2502863b5825926da11340d280a104e5142e220819f0a1537a60d9936a9ae3014c08e4cbf86e64922460c8c11f7a42ba646c4eb08fd31fe31e863918ed261e1e0865292e7191c29f858a92b7256c9544961a54608cc95647b792b63d943db8f6892b74edc9d545078076141a49fc06501c64a22498c3d70a3211323fdc0e30ff5235e22b84dc915718941af88a98a8e00da3fac32b06521b1617d92a28b2706fc10e4507819e1fd227cc5d304f90e36276838c87bf095c07092808727020c078818f1c150e46140927a853f15d49bf40a380ce019405183df053e3b4c051895a853f019c1e083c72129) (q (ReplayFast.packedGroup 6 0xa0431693a58b8e197c77952c98ba6365a948c5bf270a02fc21d85e7227313e42f64dcf88aa2ffa459c8b30f5535fe2288c289aef174c2f34c23a74a192a2a8d2910aa1241648286790a5624142df9385080617441ad83690876170c95583f3184644e46bf8c5518e235dc330845306e60fa424d8e229aff16fc48285d1280e18aca078c5e984716fc48285d10ba650742df89050b86174c2e88c228b2b07cc2ca4c23880600d410e8c230cbe4b243c394070c56373c6394c239afe308ca094d7798e231a463a8d7717e515362a6927a8d2f18ac62a8b25159231e463486610b9a12ac34b54058e565012a0ecabf18aa31c463c8c690cc2114c2559418a837172ca0cc3731c45505e10492a2a82b18dc4fe4de388a6388a3e9c2810fa6378a70bc7dd06e6385a6e7cc5f1b9e2db2a02c5f705254b269c28403006a0874064808d280a504c96482ff19964b02a09d40718e550462508c34a81f3134229927f281b13d461e52c98cbe27e42e384ab25914c6604b81729847041c32f862b184617247644cb5a57e0a5a611c65f0c562b0c55a8abd0b8a4c62482c5bf26264e1244bccb505e916fe44b8c1f0b7e174c48288971846277a9fcc5d70bd9379e3168ef29847308c44b85bf0cbe18b42e885c307e6305c6f38e7b812e1c4c73d81d727f1379e2e98aac9847225c57d4aa7841235f244bc5bf0ba60fcc4828897140e17442e985c318e22a9c56481071bcd2a9e6dc8c22912f197c5538896a817131c32d5409a69611c244bc5bf0ba2174c4828a01281216fc33d86790b86025c32f862b0e26075c44b8209045d50262df94090b862c7216bc2870f0e0c6c32282d70b260b2aa04c5d10ba62b0aa03c65f154d241633c870d1209501632f8aa7163d500e05f827d0bd94f66140863f0d194c462d28a68a55b188495650afa15e398a96ac4512397472c9914ebb894212b45ea4e238c564c4222dcebb08b5384e2c988869b9f1c1c2558dce9bcf025c96a470589824b122dfc5bf1c26379c4ef8de7183e1c147118de70e0a4f629fec04f01494f661f993d90c5a4ff29eccaf30c524f629fec65f0b8e19ac38b8aad182e025c73d93f984624f962eb82670bd9379e2df8e131bce281c3828e230b7e384c6f3865f154e28029edc831197d4dbe233893a954f171c5534e1389d20bfc44b4de78e0a388c3828de71c262afc08383f31592025c63892d58c560dcc61b841d052a1d8c2fe87129f730d9c9b74ec99d9219aa709c3f31b72388c6114df5a48a163c4b993e09bcf379c2df87050b8e041c32f862b0cd61cac709867d1bea4a8a709c89709ba0bec1b38e1307fd3bf625084ab1859379e3828de71c474f54224c03500421122709c0bf21d9379e1f9862b27b22c7a6bfcb1f163b197c553c62b27c91c3638682ff02fd16fe2df870527f23bf458e8c1f0c5a164c10493e307e62a9a58ec3f30e0a08249fc8efd0b7e3ee2553c65f1f6e2a9c6f38e131822175c2c747119c4619aa2dfc7111afe16fc38293f91dfa2c74503506984ce17ba6bfc4e925a92c7610483f325aa13a47db8a008b7f1c4438293f91dfa08246bf85bf280608241f9865f020e18ac2e390688b7f0fcc6dc8c230c564f8c1f985bf27b63d4c2eb8531163244e458e4d7f8b2608249f183f327fa35fca01cabf020e18ac6388373186e4c8c5ba940185f64ffe143831b05e54b569b1860d09b92afe2e585cf157d35fe08382090cbe18ac7a985c70e8238243bc85ff08d6126c2558d7f25a94ff66dc8c230c5616fc7a985d70b1e2c62388c70510c21c44876c27d21d94fee04b9271045d308e3158c22a7f300c410e4c2395122c6c2e78373012e308a77ecefd27f200d4224c36906b611229fcc3ff038e4a52700c4ab221d1c1617e8e010e0a0bd49518621051a0a1c9fc93ef06514fe605e80c907fe00841ad9335049e157c0e953f3834e1fc29f8c4ab1eb54fbe13b85eea7d719ac0838ec8a7cb1c4c1b9879712754f6673d93d78bae179a964c62b0d2d1c169648704a7ab0ffc989c43b0bcd4b262f782330ac24d942f3510f820e3d6e9b088629e1f14fc2b0855f039638761ad929507fd35de2258d769c230b5419f4c378e521cac3bc866b0bf611ba58ccb1b1bce2c62382c20907e61c1460b8fb7183d27f63168d908e0b4f9431682091c020bf433383f30e0a2cb427289fd09361b0c61b8fb7188612746344c37986e379c61c849d18b5379e2e3910e986f316424e8c3693fb08244fe8fb7140e18b408383730b9611c43bb87790f2e1d042fc855693fb31c41048a010cbe18b408385c71bcd1c169f2862d041238041f987051f6e27f463c849b27b235fe272852693fb3edc503810713fa31e262ece1d08e127f69b0864f0fba1c8c7ad93d48e0b4f9470083f318ba139438289fd0cbe18b46bf810713fe27942e38f0e9aff197c31693eb1876171c228931298bb27f431682091c224f649648c5c93fb31bc61c8d7f13f938461048e11020e4f5c9f5c65f0c5a4faa708c9f50b8e38429f5d3610b8e36429f4c37310654f9e33382871d194f961f9820927ca3ee2516cb1b0b4a28b29f2c62b164a3d4c58f45bf8b8e16fa9f1c36127bf10dc1ff53db8b8e38229ecc4ab094230c47a98c2ca7af4abc63c53d58ee618b42358469020e4f3c1b989fca79f197c9e2c5c70e7d4ef61f4804b07dd) (ReplayFast.packedGroup 6 0x511c4e28853189a31c461e8b1f08aa13d4316927e90a72714a2394b329460bfca588629179e1fb496394b71592214c55954b78c522f3c38987970fda4b1c335872b0e2e52dc592939f16ea0a1c9518a85041252e6136822ca96f0fdca03926318022c1c9cf893b16b20dbc322865517b552d632192e4a96318a4a5854b3938a528ca238629179e3154587866b0e261cac3cb939f197e24ec5ae8c0706de191432a8be0a9632ed45db945d178d52be1b58556a95b045c25f847e8b7b14d42de544789d20bfca55862328764a8c00f870d288e143405f938102fd1c36274870d09bd52ae27482ff1bfa1384a23946a8aa3197c2a854a98e2e1eb27d7d39f26663eba75fcebf040d15ee0f0857aa94f1e342dd424b80d6092aa52c44b0fd12a9e1fb837303c61ddc3d78aa725452f661b98bd8a8bb1154a2e54a38b8e2afaa50c363016d527e31493aaa93b157c430c05703990c76274831d26c64d6405f88610a1a25326c3c6391b0d526e21c9384a62b4c543a85499a58e134a4e2c2ff1389525e30b92f0a92b03443578958a927131c9575491a1e2157aa20c5610abe4b4602b92d107094ab6a20846a97570ca417949c597561744956856100ae27126c6caf7159a2bc432f8d8ca91f02fc28652c186524b02a46c65f18f1522e21c83fea5670db4959548986d623f2a43c281251d521631c8db2a9074e7c5b35481a86e2d9aa3fc5d124894dfe316937e8ec74afc9cf441988a60fdc254836d089611a420c87630eed51f62e88566a8f737ac0f154798b9e171c55454778b8e173c5445475954216745625473803e00d41c24c498cc2197c624544386da2fc2745c6310a7e3a2a5e7c65f28852aee6ce872b052617f42fb8d9094c7171c2e78aba94a3298c2ce859f14a1298e5e785a914c551c62a181cc975718842a1943a97472eac2578ba2a88f0304a234bd988a2388a5e6c02328c52f2e5e68bd9179651c275dd2552242145c92c4c0da8c20bc25e6cbcd1d7651ca5e6cbf7181a129c5e6547397ce127c619547197fe128c5e8546f8c7618dc5b84ae7894a2b9aa36c44b1bf51e6628d879909a951ae21c850ca8d32c3c27a8b06a8cf0bfc0be54658c4e3c92a31c2f305ea022ca30521381160bd2886d4632426146488654638a2a144c884510ba216484428b9216a8c30a341478036a51f18b4947545f8cc2197c629545d89ea49faa2dc3f71bf536763f38d9ca4df1fb4963926ea8b30d6c1ff54578b8e173c5645455894a12bc5ed4dfb89ea37ec931535380be4d4aa29c5c70b9e2b1aa28c4ef022e12f4242544f84fe0a4aa26c5d116594a4618d9290a55b157c9568566a89716442c69449887e4a6aa23c19f2581225e18388969b1b18ec6c65445837a073244bc645050e0bfc44b54438cc23152a20c10102f950de31d89fc9bc719846f154318e8e0cda0b9c1a71cf605ca2b1c53f0ac5225e1788593112d384e3c3831b1c2550a6225919ea6270d6c20150ed8c762dd282bd31320ad2c6e93b87dd0c024e52589c5f710610276026809c960716fc6e49431270a10ec6bb90ed0b2a50c42018449157e2c4c1f98b1b0c522c2c3308b02a1db50c49c2843b1aee43b242bc8570ca143b62ca94310806112455f8035043a0fcc87687872852315431686610fda4b1c9318c42a8532afc3168c4916c64dfe3308710a62717c44314b038fda4b1c9318b02a59312fc957c2db0cb5487e08084bf1c353c3e2e98dd29cf718b437286e9257e19ac2fe829497af12942578bd696331734482459596324e142ca86792625365e22a84d08b2b2c642df859508060d9c9bf4b198b7e115c273859527c64dfc1ff843b28262c6425f9428963312ec70d865b02820fba44bc2d9110d16562ca8b2728624e1421d8b1925920bf4064859507e6225c10492af28624e1421d8b192592032420182fd112e174c1ad836928812c66a1885bf1632100c1b3835b287d2c66a188595080611242e383f318e618b45658e7b14112c2632385470c491656a18943716124e14201803508764b2410e87871b2e0bec1b492ab0b2a2c7c590859728592c262df8dc9286243b458485350b8a0bf49c280c90c4e0fcc90f4b09a86250dc9c290ed05fa032444b85c70ba6100c1ad8369006600d49c2843b0cbe0fcc58c8f0f16112c66104862707e62c642e994418aca08cc2f550eda86243b2a1fc4ef1d8550f62c982f08b2b50ec30b8594a87708749514b098c4e1fb49638b091622498c5805437a86216fca1d9436a0af189c82b543ba70a10ec9648403006a08741ad836705f64a8c13f843b25b2171c32f84830202189c94754398c4e3642a1bd431270a10ec6bb90eca86718dc31c8c40a43f225c1048e089b37189c6cd4dc989d63722876c403006a4e1410e80c9017e225c33d90ec87870f541e783c3243d4a16942864ea863235c2df542f89ce1372a16c627275550ae2d289a89cf7197c73d542989ce115c23e8e1b284f0d6c02a83869b13025c6c4505793fa1c1c2fb905695332a642538aaea84b129c616542389ce115c23e836b1275508625e8bf4a83f040470d48ab8c8e22aa224c5d10891241631687108b7f24142df8c1ea83b18b49d58c16a82717442f34d978ba24e14201843b1b2e1122a07c6170b214a4616a88868b7f4a4448285bf270a100c21d8035259208743c38afb16a2)))) (q (q (ReplayFast.packedGroup 6 0x7f41008f06954f189c6d94a89820205e2535c4ed0cfd253621e83ee8e671ccc550491597e6129c62145018a0209a437ac4ed0a5d1a5e05e83288b7b18546df450184d212e42de8a6b0b7a140434b891521da2bdc37a837328f51406134894d0c46140234bc9151512501c1438696951325342de4a6b85fe4ffa386c45114d516f638685bd050e09fc48a8d87157e1bd46c6866115aa2a22386d4070b7a0a1c48a86978b8a197c31490d315762b322dec9150e1a1a5c2de470d96160bfc55389150e1a17143148abb161d2c2e2e289150c522aec57d4ad58c5217348698abb15a91bd637a8b0a95ef2bdc22d8b4c8b7b18a42de4a2d8cbe307a48ac269122a188c13f8d9d163a30842808b2727b6314c1b981e30a0738843bd450189da138476c913309da0bfc6fe85030a0228b45094b1d958e0a1ca468d87188e302458e8b72988f2be44828b4e96e7314c5b98373188d367613484c50c2e4b126c3c2870c4609a427682ff1bfa1384281808d258132ae26286c2988f4e7c9a481e295a30f6464b4a2d9b4614ba48ad4a3188e24544a6c26909da0bfca1d92a328ce05fc00f929d068e05142974915a91a0bfc610870d145a0b5ca468aa715a11c3617f891517560bfc13484ed287605f49518593006a1c34280852f07fe04e40a284e10c2a0b3a48ac26909da032428189151299311e1348c2989da13142974bd98c8a1c125add4990fd92d2626183f0962b190c3824ad1a8323072516cbd9185127163bc883285af114c6e7426984d2271462f89c504d231c413489c5145a0b5c32f8269138a1e3461e4a2d8b922b0a3c6c627268513362528b0085af271413482d718e509a62668c6904d2188c51684ef1b8a361c3c682d7099a361c58a4a2d95a228b42668269050e171432f8c47120a2d22568d36f099a09a41438ad10c7643e2516d36f099a09a41438a2d0b8a197ca404a2da6de1e362e2865f099a09a41438caa899b09a4311878d09de371426646f588b62d6a266c2690dea1334516827f138a2afc6c6c6291b3928b6266878d09de09a431182d7158e5234956478d8dea4dbc3c684ab183d1e3613482870dea28b43c68ac9179e17344828b74945b09a437a8af726de0a1c54485cd138a28b470b8ee694274af41a348a588aa284a37ac6f5114a361e134827f0b8a197c493c6291de5229645285c50cbe09a4143862905ae4bbc4938d8c8f1b4dfc13444d58b761e3426a48a5914a09a4311936f04fe13bc14987270f2e24ec1b58ec2914b09a431182d71b0e52ac586426984d222946344b138cbe49ba55bcb130aa522969948ab704d20bfc45248a98a8a22a2994c269265231a2623c5c50cbe18a438392bf0f4e311a994c269282e4dbc2e2865f0c52303c55e8707257e1e9c99450f9a1f2289aa0bc269162d4eae2d28a7ca6231dbc37950f98a6a171487c426984d21bd617f86f4a5df129477f8af0954712942558aa2906320c449d52ad8c521c1c7a9c7a7257e0a5c14981010c0252bc2414d8785ae18a4591945d16092ade22b94aa87eb12946c34269938a1a5c9b783f5095609a43139401156e2dd49778b24956f4dbc32f942d2802271434b936f0b4a28c44828a428d2f171455f43f5a6de271460f8afb26225072134d36f0c4e0b5c17f8269179e0fd425586970b8a19ac389872b0f2e2a9c55a9329161d249e31385c50e261e5c335872b0e7e1f74773943726522a4a1fac627183e4c449d54269a6de189c4e2826909560fd455f85bd95762c921fad36f04d212ac17f92a3041213a4313865f0b8a1c1c7a9877507e6138422792ac84d30bfc951820905e60c1c5d8892b155a249c60f8ab70cbe189c9d58fb70fda1fc434c85970f2a06a40d2826907ea16f29b7c2d7138a4dbc63952918b264a429b7c2d726de31e29bfc62329554dbe16b8ac7163a4dba563c5cd0b8a2b1a9b7c2d718414ca631485cd052e4dbc55d4a378b4a28da3e9c63b0fa54bbe1408d9d85261cac6ce4cab8c52434c5684c479276119c14b4c09a80e2c8a55bc5cd0b8a2aa244bc65f0e21214e3be87da8f67190461a431da69211ba16bc9c5063a214c62d8ab70cbe17243d982d716be241458847b3863a27144298c5b156e172432f8bb90f662c443168a7904da225c34c47b390a60c744e28ab718b617245af87b3188e4dfc58847b390a60c744e28b5f1956302427787b29957214c18e89c5156e316c2e4865f0c561c1c95f939f1621214e18e885318d12496143943d110d214ea23831d05fe214c14388a58c52312c1fb88a490a70c74a23885318952296a0b8f5290a714d432f862916ce30d458b828108aa1904452939e8f67115ca56431d90a60b5c4e2816305be1ecc18e8bcf065a30f46268c7115862c7c5b6845509ea172431682810fda24949638c6d0dae190c65592ef182d1ece2668853138a0c743d984ef29611ece5e7862905ae0cb40b182df29461fb496394b30c521c1c29a9329280e1ecaa59cc551886307c36b84f519571c1c3ba873f0f36127473188bd0a360e840c380df19551ece6008b5108aa0a0432087b2a65330ac5ae8c0705021904994431d90a618bc17f94ab0c460bcc18e92a2899b18a45838b2529662c3ca3484cca9672c1c59285c51b7252ac227845715f61274a0c475d8eba1eaaa58d2ef0c2a52b29f4c49d27d149d6136927490a7) (q (ReplayFast.packedGroup 6 0x294699786a291d7161c31248b98c8e1642447c64708b24d0a2dec40302b1043608685bd060a23ac89b42d18a8607242b041c7838e088a086c10d0a7e174481a85bd248a072c1c28359005200bc1ae92b103920c1444788eb0c6229441688223049a1afc45c926f14ad2946086853f0ba240d42de924503960e141ac835d03920c14475863109da294456a86bf09921edc9bf4a5785ba191c45582b10b2129469f385ef060a4f842c8861712c1215e2b88a56821b16f418288eb021a05fa20cd3db1791043627684e9083216f418288eb021a05fa283d38502b10b462e893b4821b16f4182822511d617440b184ed021a0b442648bcb1fba215c0e48ad50d7e3ccc28387c90b52480a42bc5d1049e215c2b045bf8a865272168c10d09da13a447582d10b7e13245e58fdd23f2103c8f245bfa93616fa168c5bd021a13b411288eb0ba2058c168854106b213245e58fdd23de15842f792030d7e3ccc1e387c885a313b45e585bd070a072c08684ed0992452a086c4ed09d204345e582d10fba193c3288637188e510c5284ad58446093242bc543044504362de888f05ba043418285d10ace17bc14389608953043c198410d89da13a41b5810d17960b4462391a8821b043444782dd09da16f418288eb0ba218c414384a9070a072c5e5825104ce2b5442b864e95ab31fc56a48578fce1d2c199830705e512a616e82870cde0c141af82b905e5043644784ed09d212a408647338446093a2dec733206a2ef41bc85d1248a015c29f885728ce07340db849b0b7a512a5ded2d10e67215ca33849b0a5e1cca116c20b04591cce13488570e6652dca2a8a7d17d23194a5885a90c6e402242bc88f0c62174442b8a6b28ae52e45de8bc915962a1c5938ba1220a09b468086d8977b189c5508a3115de2aee2d48f249543189c55d4a6b8cce0bfc5354857911e215c6c8903528ce500c1349347154247f45654aa1a972515c550862725822aec3ee8bbc9b23215ca3385d1297609a4a5c9457297a515c6c884570906157c2b3811b28e12a863138aa11e4952ee13494b9111e215ca339457297652f659390c3174152eea2b8d9108ae500c27054b98cc6197c5cf4d918c4e2f3c6c8863715762c82a5bcb27174252ce31685cf0cc642caa58cb990db22c5aa57c6610cc62e5aa01d4590876500aa55c08b2545215e42b948d04d2223c81c94530cd61c5c5e48acb150e4414a5c549d8ba21582a1ec08d287952660cf82f2a4df19c40bf4aa1943a16a4550485790ae392a869c30915b1215e447946711d64b44a0e8d1b0306040442b90d324de43e62d4859d1505215ea2b86270ca21f7442b90f8a903143426f444988920ffa968c5d1206a4b449225467a8ce392aa3dc0570abd51d62d48a76a8cf223c27785d128ce179ca0e92d12069519e2e89245111e504ca0ed37304f94c7e05f827c911f23ac181931f11d6223ca0e545d860605faa23c62103765272a0ed41d11d6511ca2e83030ba209dc12681c904455176a0e85d128ba04540e680350a860e142af545d91d605e26b4c0311ad1511e13485d127dd473e0fd91cea87b0d6c01b542d880615041ad85648833308420c8c6aa83b23ac2e885610ace15041c2805502f14ebe07681229a4710b4691441998f22fd420c8c56a4334ebc32e4ba5a7de0732168c7230ee60b4436c9219174a2bea168cb8d172e0b445c154199cbe0562a0bc61f09c140e63169038a82b0b2c09f82d2a20b441456553ff89223af29edcba106122dda475d3db009e4ffc47590350ba24e045d3c0e5226504365d3810ca7ff23ac2e893a50acd4f6e475947c9aff13a422f8dfd14f7522c27042d785ae35fc602483f8c2e20fca304a5994b2112c53d52c1979e0894a2b873e91d7174447592c0a74b08f42f7537f97ea2bbc5f98b830c4e0a0c9d2536f8c8e4d0e7738624a6532bbc22d8b46a5df171c60f52c19a4e03942f752ad807a01c293ac5cf046149be5f98bf115de197c2e4941517e949ae5f8859f14b549a65218a490612293a90ccafb03c62c3a8fed10517922c9c5438c570c5a49d28ddc1e314ed46c605e8326a2cf3b9c1655133a6e617aa591cadd04162c8a882cc7904162e8287ccdb90e7d43b6921889524ad3cb61df83d91e59434ea3a8acaa0fb12e42974f358c4e51bc6c84ee785123b9a793c19d02a11cce3998aca9e430b7455ec12d02952ad655e8ab509ea2aca773c28b006d23ae475823d1c953b0e76b84911ead3886710916704023c42710c1fd03fe3c9a70bd1b124320b8c86e4dcf8b3e2a126e2d1751e6a46ec83e87bf2209148e22585229b670e142a085609b47171c5cf48eb80a223aa20cc5c7083123ae18285d10c62158430c854111d536764b1895309ea250a6c6c929093a250a6c3cf37237a07ec8bb4c63821e05e2629cfdd23f2102c8fe4c47988e2a1c5fa85a118ed311e5288c4703c629dc2cf8c50988f1dec3bc872b0fca49a45decb1715de49ac5184baf825e052a5d3cba906da2ec25d2c36d15dd2e8e5c686d915f5141e79985071fb912a65d18ba7175e12a45de4ba3974612b42558ba4821b2f245e28ba917622edc08692ea8d9f018c3674c0981ee03e43124abf957e45940ff8f2096e747ec7ef840b23fd2cbe1418281165d2c764c7884b0b3e25f2585ca7b03c2318a57bc45f09b92b5631b8c40957f) (ReplayFast.packedGroup 6 0x5a48514b938092511258ed00701952c6e1008074956f03c40914a5181e205724e8d043078240ea4c7c43920a525f60c493b492c7411c248903a92a7062c82744b1891612c24a1c03b00e124a6275907c923701240e981cd121317542af48f181be2e4a471ce8f02652326886910a913f06fc0f9487d886e0d8405b484b9af20e740078015075120961ad948a8daf307c25c8c68802f0ab436b805f002d200e40185f3156d200e58d864c8fd713d428e469b8d364ec23e9c7eb273d1efe02b944b0f2707c40e647898c3e1374270836929151b5e15482ad032a048a051c665014513ee27d815d265e1e4a302c30127a115ae02b943c8a43133c85c43f58b9631ba18ac05d06290e4e01e80ef02ca035c0ae8a5100e10c2e2189386857310ac1a9839a83bb03bc0c3815c835314540c68d4c834b063c09140c5832e2742051c4e91659016e9a48e62805303640394019913e016c01480190572250c185849b12c64ec43f3874b014618e40348067072605144648909109625f416a84bd11e224a47008825018a0a1c48182d31b3a254c18381a9250a0ccc0d2826b03b90316062832726850e561bd85d526a10e4e02d80190572250c18581450ad2126c4b193b10fba1c8c051864910062324484884b163a0b5425e88f11252380441283931b3a240c9ed4393a7621f743b98e63020611443f2879f0fb61df43f187010c7206a4942851b092e12540d284250d1e077c1358202818f035c352803d1d65016e14c80190572250c185849b014619244848145097a0b744b193b10fba1dcc4948e63020e20940518639065a0c0c48d80c7018a14344b18d9d00b50c2e24d93b10fba1dcc051940312110ae64c78019098e4d9a0dac755252e048a00cc01900ce01940a540198052227c00c81b512860ae4080896300d2019c08b8825258a263c31c935d276209fc14087e711921d2c16a82d3235623c215cc96300d6019c252898f072a1224243851520b506d6033806502a100664a1889f020200a44b1806700ca009400c8d8d12520474731877b0ef21cac3f281511286031c062850d277e238c17f93b1131e0e5497682d91b3a0ca46fe862305e500a630a81b5057247e44b18d8d00510ae6014849b00ce01940a581b5072a367443e8615004a0064a17811c836b258c01494b7131d00a601481b5072a263a0dac943036a00a44c741b58c8a190c46480a31212131c4be806900ce461c83340298052367444f802912c606d427382b91c0224a215cc4f3057106d60da802885730e4c41241b58c2a13cc76c402992c600a406380c5128606d428688f1053218d432787e70e9601a4033806506160cd419982671b8a0ae48bf8f410f7e421a185c6350c9e1f943cf8f33104a06a414c87db0efa0e4c4a9845507ea125c0c786f703ba1b341858fdc872718546fe41dd8c9e1f943cf87db0efa1f743c4845507ea498c28d84970106108c9a941b5913e232431a86490052019c03281b483531f9c3a587e50f3e06a429080e1066d06d6140935d02024eca05dc2ff05e500a6a5d9471018e03142869057113e258c9c88649065a18d401480bb09920ecc2b588c900b7193c3f2879f0fb61df43ee87890ee6189c02d89431252254c4258e6308a24a1433092630dae146c08487d3092e125406f818906a610ac9f681b503ba0e4a2b5c0290c6a191c16a9033063652bc3138943125225f4471845127ce0a0c3b887790c0a1df43f292f90ad6192a05dc06700ca02ec46482d502a102ee0328f6700d2464ca569201242e0cec8e7884a8053031c062850d0c2a02ec035806900ce019402d802900324d9c1d984bd2326425c7b3923f1b7e101499a924d1fe6436c0438353085600ec067818f00e21a84995933f054e0e740f286f6a9774e44a5b89629b7f13bc6df54b7894a250aa56c06900ce464c1509096a8e3031c062850d0c2a00a41ff84e2a06701a40339032a8cf055c36b5443a94650e29f6c06900ca3c44860807102ca4fb2a18c107264503ce07980ed08d5415e4a189632722129444f93b10fba1c8c82b93db8db2238a82bd39112c612949d887dd0ee6028c4848d9d09e6227c30386151bfa20949ed8e6320ae24a42e184e726c54f6e080810727b624a2a01c4bd27cf258c0338065125224de49b8e62a7b712f470d4285850a0aa29dac0d703564e640385391a722263a9d1c3bb24514e46a499366a0cf419c4254ed99db2136a8c3c06b00d21244244897d109607848c3537f86f623f2942c4ab25091a3633182830d194dc624887c4a68f0a1418482a8a68701ac034806725a7191c45c862105a54b062e8926f86f64d420e2c1c5272147f62c481f484eb096413a4d2389e6348a8fcc4ef295924fe0cf893e92b303444ac4af789d22bda168c5d505a139562738e54a3df18b49b843118c8a0b6418840a18e3602821c8c62d07211a3e02f868ea3cb017c9d14d3b83124eba687c3cd007e01c23e2cd0f07824a5c3e28013000a34ea75ec0831d7946a6764822984524b4ca18514b8c56317289bc107277d284e95e8a130cf617aa812c05507093f769979024991b12e46464f33834e1472792c5e30bcd36ce6218c6909ea31526c8c12d059d340630a8ccb8c2e03fa5e6c2ff011603046658bcc98ff038c9c04c478a820de42af46df81a61b7a5decdb30acd295e31086130599))) (q (ReplayFast.packedGroup 6 0x23d646183090ae23c22473ccb10ae2326a465c15f0186232c2f185d10bd121de06185e3005a07dc43b8f0a9197174441448c381163c6c8c28ede90ef15c446148298a7e190c2c88811a7c2491234fc805103a16844084247932623d447380b90112022c4658309128e21dc2ea8247049a228c18c830525b620a434f8b7b02ae255a4a3c3091316022c105919b04da213a473c8e701160bd491f867b128d23d645f88f4928f02e400d802d00fa131c0e68e26917f0224045924d01221754180824c82bf057c75488bf1325236630b8eb48d23022c17c8691281d22fe06180c1004602e4015801b011601f458e92db098e524c09986170c86196c19482f9028222fc4a38980917f02240bc88bf103635d446c4b7b811a18547578b7a9d6f1434757c4e509c13aa60af89930c8a02e400d807d098e4b7a6b5c20b226925be27c85e682bf057c4c08977128f166c4274885910a3bc2461c0c30bc6230a4a0c2e311cd230e01681f7011a3c3404588c31e2a15b44bc41b58c2e030404587f513164d1401681f70186022c2f181b5118615c44c048c39e0a16dc78a41b5805a07dc0468f3d1da23c346b582a11185057e060808b02be06d430b86470fe906d64a391cf036a057c77d80c1011625bc31087f525ca02344a88985128212441fb8f5c92df057c0168591212e16444b7815e928f057c046894709c6185430f86230b2225be82d86571325251e0af87cb011a139427086150c3e188c2c8905b1eb2195c4b788470b4e241a0dac0c301820234044802f003606d44a38ea91da2473c8d1850d081e3b347ac8388928f251c0af4eab82ce06b24a3c0c30182023401581330a1a143c16284e5282e22e20dac1b502be030401589470266023415b8f2e928f057c4a380c100560fdc0998647056e195c4c24947818200ac099808d0c8e0adc16288b90c3e138c32b8950836b023476880891d52102c769415f8ad23bec046808900fe022c4c994b5268a06d47558d51128e3aa47638ed51da2097421883531da6018c06a815e9d5752d49a281b5018603048e791a31d6e3aac286808b011a3c740448eaf005e006c58a8389081e3c62755d1cf23460234044802f00360b8c7558ee10f962c541c4840f1db93ade8e780c3018214348d1808d005e006c0458b1509ca0e24270862319020be44664947a96a4d140da81950ad2018c046808900fe022c4a38f5d1d6e3c7c215825d1e724da49b680d11dd93ce60468f5d06a610ac017801b073a0ecc1dc83871e95251e2488946836b15a40468f3d1db63ce476581b51e813ce60468f3d01123ac4321802f00361f2c58a8f670712103c79c47cb8186030428641b5831e03c424881b50f95494e7e8924d811648da91fc08b05fa0bd291bc2fb05e91a1e3e5868712d1473e06180c10a1d46161718f3aa0b7030404582b50fe93d66017801b07de416c1f54f0b9eb215bc7854efb803600b40e98efa9e9f022c78d808d1e9e3d642db8985230a25e28d5c5d316593ebe2e28fae90071694401519385fa518a854c5d5070242a28c7c24f2307039499a4c7d998a31f474b4eff8b9a08c4a5485569d270f046e64c7d878239f2300d3950c021552092c0ed024930ee3178633179529c631d9009273d279616e8e4c8f6b27943da849b0cea18bc77f852f15fd27963da8a711876460c5fc89e4987704043da846714e219d431886770c5e060c0478e93095630ec2e5918f2526146463e4e9394e23a4c24d9142a31f172c20f93090ab13a4e318862f185a30cc5fcc5cb10052bc630082928f6b29c43da86310c5e18cc5ff8e9317f11ed63198af08d3b1a743da4e93900617145fe49ff89363a8c6d385150a323a4a4fac6310c5e27d44ff518d81b6343a8c1c62f2305279631889e5160115462e28550a3072c14317863317fe041c4f447f38c6218cc3f949f58c6218cc4ed84ab13e9279608389e494e3126c33a862f2306463453884ab0a5e29b28c6c62f188a461e24d86750c6212ac2d2852f1859460e317863323062ffa4d0c1071341460e318863317f2169452e51438cea14ba898c63313c62bfc0838bf69cf3122c2448e78a21b191c16944d589aa0fdc93c85ff2501319e5f2936b18cd13562e383f709a90bae141820b05d515ee31f857aa21745dc83f82a123b5080e9e48202a1b7197c29a8390a14f18cc1828d1686cf0d9c26c8404a147302401b5097858207ca833c5d50ac122ae77388aa850b07841424f039e0644c40fd9142a0b70e2c25a8386a0af063c0c9909a9d9f017402f80631d9d413e33c867b02fd009e01a802d004e007c17f8c0c9aa706dc6a950338c661994273867ea05318e427a92b898ff011463f500da8320d6c0ac4d8d88aa4d5a6bcd00d1af2363280cc4ef0905404e33b867502f940360b58d8ca00f05ac0b28f96a007474c2b8916883db09840f64ff3836e0b140f9486f886621ba7eec48b1a753ed606780729f6318fc0f093468e8b499418487449f3f0dbc2aa4f9b8c561cfa7b3c4b725893cce6b5918d246a15d49294d6b9ad6460c2b6918e9ad715c42b7923699b33ccc6b5816b19b13cce0b4816519b93b6676c816902ca3ed276ccf9f02d6429a6dfcdbf1f0136766ce8f7490f321e44674eb39f0e404c0b390289b8b402c0b390209b7f408c0b3900c9b3b400c0b390189b1b3ec40b28f9a9af3) (q (ReplayFast.packedGroup 6 0x33d473093e308163992416ce3323ca207e009839a903b453489481ff1ded206e55f8d86902f511c0e74815a1be07fc77242019e060804442481396a22e341848bb090172e445ac8309176920162e7822e8f2b18b48cf469588da17ba0adc0f10d621ab4359934f04221bc437b8ced02b5147e1e083b51e9911b6073820f809601f2106c3cb247105562628504812338a41c1402d9ec60f1c91d4023817211b42e880910046089413e820f004611b4112801b005a211a011c84f004611b43ca809102aa16a410686950a3e201446e451f900a233446d903506d60dec2e3880b0a3d201606081b5065248fa34ac01b005a0734416420d841a171c4c5420d82aa008c33086272166228a048d0a108da1744106809105aa1e5400d808b005a0734a3f882d12f235ac46d420d803600b410686948f2b008c2cf884502aa0fdc2e38539005a15a40fa86610c4e030c046802f0fda1e542dd85d7016e3cca28fcde3125911b6011884f0b4a25da0aac155100a11b428f480b919e128446847f58c722a9a236c01b00560474274808d0112413c270861f004605fc182887108da157c3fa851110da14ba236c01b0056047404484e902fe0bfc43f808d09c2113c080836b08da126c29782e688db202c14b87290ef211b4488863910c5202e3138c5d1105201e27686fa900b468c28fc1550202222c0118627129e197c2e38ec8868b197c4c542e785ce1284255893485cf2444252891682ab0b9c01181551296169441d415585ce222c4a78023068a055449784a7094a23ec435894882ab02240bc881702aa3e642d9865f116a12e44a4878d125d0d160118627011205e440b894f102a244a173c81b114602240bc8023100a207440f8813011205e485088070a3e197c313808b286e1c4c40581d70f0e0b54406828305ce0c1c1a282670459207640290a12346008c3138f9902aa2074417865f0b6650dc3a087070ef24afc41b81071f4d20de045885d115e082c3c388ce905f468c011910f1241207640291a30046189c40e889d106e248240ed0a1003600b4083884710392056083889c900b20bc4024813a346204c2508814900b008c04481792346189c402881d020e3d6c44e8837894224f240ec023106e167c48e4805804620142cf881c905f008c044817923461924313801b005a51fc45f865f039a230c40985c7105d230e32f80891f32055444e85b3020e35e485982dd036a233a45fc0232346207c4908e01221e257c24d889389ca14ba417d4851029206e04481790046206c8d18023112620bc08388c6905f20bc0114893804622fc417c82f112522fe45f81551f32008c2d988c2918f24642d2883690db25dc4b384c310d9230e32f86271d9111ae22884a108d52306083928e917f008c4b585a5108922661fb8fb69013222c404889907ee0552417c5a5105d22d64608eb290db008c2d1890c82ab0234044815510da42ac0b58fa2896b12d4297481b90361694402489d90da3e6432f85b31d9121b6046808902aa403a435c4eb096a383a416c023105a16942cf886b28fe21b243bc089011632a2423c1cd28fd20461fb85c7294e1342011c02313251fd606180c1011a5202011c023018600bc3fa80b69003097434747f5818600bc011929b0e23190c96d469f811200ac00d817f02391a5617d94aa8ca7185c310858a883f025c20f44df89860fba04ac3c70ca5008e04a8023132510b68639000848f3eac84e8169202d008e973884f0046030406180b9163a1a7c00d802d0652091c91f827d039a0802123c0c10046030c046802d048e473c216898124da1b0c27085250a1910b62b4859b0b42473c5bd80c3018214342f1870528262402123c023011a00b421684e309be49b433c8246885b1a7c01180c1018602e458e81ff0e220ca4046808b085a42dc8b0915f099e234c4768309116910b634f80230182030c05c8b1d03fe1c449a283291aa20174046808900fe1fd485f90bd1f2e412c85d842d078e033c248825d0d2a0ae23fad3450d3e030419481ff0046030c05c8b1d011a25048be906522f6133c248892e8e230304194808b22c645fc4a090c08d3f23dc7e880c111ee022c92694970fe908060ff8201224d134e22a84d2812b0254973899285530a1ca55420f8186178c2f441b581160a1c17b415f82d23eb204ac15f012a030c060802301722c749c986431325025604a815f036a02e400d808b005a09f42e892531fa20ce4951820d839a18842b041b582be0254107808b036a3f4491f82f7067621dc30b865712f506d60af8095041e030c10682a9036a178c43b8f4e85530224962865725b605140bc8ead0d3d083e10785d5048f030c792420d918e25ec42382dd113a18fc0f0820d050248fc18387d30551083e05c801b00fa083c13e420d81820c8c01681f7118e23bc470897b0612400a04ac095048e0832348cfa11b7d091e06080b9003601f4194820fa926264a106c20d012a030404583290fea21dc30b92f112f5083604a802d03e6030404588d90fe902560af808d011201fc04588bf048e232c40088c7130a23bc3888691268a238446183091db63c5c7588f3d1e463b2c106820f01a610ac1a9818f01e2087c70583f70dba02540ae469181160bd4348867b10211c464c2865f11de231c016897b03ee239c47a88e1247e227443a85c90e21) (ReplayFast.packedGroup 6 0x60c6778e0d01a205ac4ac8041042627d4358939b0df237a42cd8ebf24b90006112884f118e000434f81471a9e352c0a181471a491a7e0a38cee8003231c34f884f01ea09dc11288cb000223344578cf71aaa352c69648af81be230c3b58769269e1abc45788d18312122c09340018c660504023811d02c633bc6a78e3b1c86062428c80011a51232e303860f1146233c0a082ce918f1a7c42783570c0e183c13b8225110a322c6598c85059e06240688d4b1912051465e848b024e1b543b78cb91187109428c83bd08991a7e42783570cea181c30786770c5e18cc13c82770ba6089403588c705ba0b4c4658c8b190a352c644869f028a32f42978cb90a3232f42f38cc5193e230c66048cb8c1e181c13b862f109e231c16e82d30282051c11288cf0cea19dc0c1862f0c6614bc466851911963354688816b0f6a276425089f69197146406f88d10cea14bc03582790ba608942f38d370046327c46548d180d618c413c85d3044a352c3da8ce309124ce4683819f2515233e6818d5f1a9634c2466ccff1a5e352c6ad48cb919603b46a58cd915c2341a465cd371a66230e24488c2918f0d5c303860f04f209dc11282cf110a33bc6a78d4b1a4a011c03e83e31c8622fe20a8e36909f08f44278dc10c1e181c317827705ba0b4c2e9827906ae08f40358089192e350c42083e50282376468c85e70f6a122464f8dda909f183c11e823506ae19d4303862f04ee35dc6e082dd05a6213c64b8dcd1082051c49f86fb11963762427ccc51c3e359474b8e7d0282021412d818901be109469b80ed0d1d20060428800906f007c99a482f88760ffa3abc4270a26220a370c04d02390a8e151875686af09dc1ab80d7019e363c5d68cdc86af22fc1ab83b30dc208f46e58dd50fe63a4a370c3b3106e39a41e0882e86af22fc318863304ee0d5c6ea8e69175a08cc02b884f07150d5e45f80f50c6608941ab86e1118e367c67a87c902c605ac6b88d2a918f08cc42786310c66211e02b838a8dc318cc6c78dcb19c61f240b1816b1a32183602a811c86af22fc3188633047a372c028835706b60e2a1abc8bf047a372c02882351b7602146c7805d01ea19d431886330c1a374421188c700e2001401e8d19023a058c6b784e11a260e0c1ab838b030e371c37d8359108e1b842d7815d04be133c6f2850b1bb5211e6e687590ede16d43e785691bb607d42858846918f108c35086ab26561dbc3e789311bb637646c983571b9a16d46ef85690ae207d46db48bf84ee00fc45f88c7047a37541e680710d5623342038dd0919b08f46ea80f50ede1f3c6ed8439270a132c6b781870c6601c41c986a10d4e346410886f1009a04740b188f102ba376407881391a85231e13b88bf007e231c67f8ce3079a08cc42780710d561dbc3e78d072916101c67d48c781ea089446383cd077639cc9f1840f1d05231e46384151ba9231e31987c902c605ac6b884151a5d22fe6c78da7175a105466e48af9a22256466a48479bbe37946e68db704c607fc43743578c6218cc00f83569077098c0ff92fe871318c433b82790ba637e41aa8089268103d6318862f04f209dc00e8e8f108e0e2407a88af05ba043c14c8d431ade363c37b80d7252e1a9c41d8943266a338a457c6311d1e37021c4c84700da18c474780eb0c5e09dc1c481850256052416e82991a32350c6c7803d0242035c94b86a7107601c2436d1fd0bcd0e2643686311d1e0e2409f8dc0871303ac3188e8f108e21b4012802b1bf222bc019801d0c66174c6ea8d191a8600f41c483b3117e01c46e686a1267e1d7c6ed8439071637442038dca87131084318862f0c660e246e583cd1a1e1aac3b78b7d099122fe21f85e6915f036c06b8da690db21b43188e8f1bb1228e3178e7e90db211c13b886c9107036c678486d80da126c3188e8f0c5e3c846e0485d90ba350c2458dcc90bb1ed468c484784f221b413b86311d1e0094015862f0ba6179c44185e1019604ac42388af05ba3702423c01d00fa179c095885d006219d4303860f0cee16240f988bf2286231c1668141108e05f445188cb1d22357c6988e9b1d46124489848cb93fe230c24584871ac1231e01881f3004a00ac64f82b51c8e27fc4618d4f1c76124472448c38c5e18cc5fb8a6d230e30ca45fc12b0c1e18340a180fe90bb06142b483b301d63a5c42e8d650532048436a8759115e162473e8425073e0e74245834b1d3a0f9c73748af8c0e183c30682cf028203fa451cd551cee34b473c87b49107174c2f380331106227621f80b6910721b43188e8f1106222e0a38dc0910709e400e886d00fa18c431984ff07d121b665c8279110621b2442c62f05ba329a441c10f00660074318863307164cd46568415190921b63188279003a00cc319838b195a10546429013266921ae09580fe908f0094015860f0c1a4a2c0ce80fe908b4c0c95a824e9077211441d83b30c6218cc1c18e68908b09dc112884500da0f441e98e9d10ba0a64435813f028a211c69b8db11a96342c11e8dde90d721141e98e4c908b20ec4228cb890bb18bc4f2484f806a00846c0484799160f4c6b2484590760ecc13c807d009639a441d8e97079e3a440a38e42907720ec1e583c9079a3a7466281471c991fce02887f290770ecc3188633070639bc1ec83d5195a39ac0a38e36906f18c43198382905f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dbc37b86d5252e1d64353807100121eec7c2494b9efe3e0c2038f84886b3a9c06b84351edd25269f08f72927f162495a4435917e24fc753890d01e2020c0c28434927f097c13282591eee3df47bc893f1ee5250614c81f2927f4f84190928684830ea415380070481215e9f18f82907720ec75348458b1222720f5c29900da018c21280db12821a849cb932b2662211442b8f6d03d63dd415a93031efa24fc7bb41eb878e07fc2b881ea90af01b44a086a1265621141e3838f057604fc7ba83ef03fe215a4a0c3c101b62c6c03a8f7903fe3dcc7ba81b727c20aec4a08f6c908b1094753856907821eec2da839f06923e0c4a48f6d092221124a4cea70782036c2b487bb001201c4355876f027e3e1c4618f70928f10e47c4494181b6008c034842505320ad415e82b103ea3df42b488b11efe3dcc0ca8cd3199e238402b81cd01d608cc4008f76927f0654471486d9eda039c14c81f50ad224b403e83b310da05347e383e51efe3e147c0834b084a0e743aa929705dd21b6073829905aa051c27c8f871ee23e1449a886d1f0124d606f88d1125f230c3b786d4925b01247b9492180d20b0c312835f01fa1164230491d86a60e7248cc3b307a60eac1ac8f7e922f0cec4484913831a3dc238ec4270e39244658d8f8a921b10a47c249019d6e143a47dcf7b26763dca47ac06501ce032a477c18b04ae0a9a471c08504ba4db20f6c8e303da23b609f8f7a91c73e1409d8067084a108c2148f811f063e34046836110fa1b0447186470b1201e48b341ed9d4e054c15d8f7503da239e0ff8f8a83db3a9c14c80a908423e1c6698ccf02a60afc15982b71efa3e1421283d71f0201d4a5086a10ad24cc40f648e388420234212842708523e047c48f8d06c24a6c03d8c9e91c30d7c74a48db8ece1f3a469c3bd10b9233e09e8f86919b15c47c548cb82663db2463c4291f1922fe0db8f72915f4a6c05f807c9147036c039488b81c21132442c2bb1ef50d9e21c836690df0ad47bd42ef8dee3dba10dc2ef04362582433c0852775213e0fe8f8a8f8f15d421980e10f8e3a9c7bd81471f0e3dc446183bd0ed64da41ce839f06920d4c243884e90bb3e1c41dc1471ef51f1e070826303f60f0443747a180463e2a3a6c56f03fa088611085ab81063dba110c25500c20ea498381b103663dcc1128f7704360884177943a87bf15bc41d800d8006003443342a3810e108c97f429b80ea3a9a13ace071ed909ce9818f76802b109403183bf0e9a005413a81fd1ef63dd47b9933b1ee23df40c582731d0a0d24007835307be3e0c28b884484e71d3400a82751ee63dec7b881fd1eea4cec7be818b01c209641398225084a018c9b4936d010a217200ac01503fa3dec7ba8f7326763dc41978f7c802b15b41df8259084a0054151839c802b09642b68425002a1f1c2ef401586963dfc00a800904b203843a68271044a15b41df939727361e8403981e90b563a9c7ba854900960a6c7b9485d8b263dda3a6c56d04b2109438c874d0bbd213e7c18845a9163e223dacf7b027604fc75383c51f0d1be621993651f191bce7b886e1830e3dba359c13b1ef51ac628c851321cd1a7e5e28b9d06122dc2303cb6d17820c245cd43899baa372c20a8ce286af04dc81e840f1f0904de20a80f5880e3e0a000c3570002324c000862f04ee03d416e8d9881eb03d403280010c0e183c1c48147027634546d58d3f0df21ed4245848905a636846d6819f026d0e260008d98826f10f41c440f5800205046cc400186ae03d4317863304f209dc000829905ba221409b8047026a01f408e81431a9e0ecc0b188a30312390c06f851911e21bcc3b788c3089a38ec21193e31c7d04de13b862f00020a6416e8d25044a04dc67789590d661bc40b58357110a18c4721869f1a9e04f44518dc111e20614471469f92b21acc378816b008218bc16e8633031234a44788511114613241f388be826f09dc317800105320b7411e8dc080030d5c11286b1109e322c0008c891a961a7a000c27706ae213c3588c8b1972221409b800100d203d4303860f0cee09e42e98145059a2174445884503ea1b8401a8421016d222e0f8886c90bb181c30786b104ee0d5c4278885026e05141668c8b1972000403480f50cee09e42e98cb3084a1b8442281f110ba014c6a2485d800209dc1ab884f110a174c33b884503e201a442e46e18312037c3198089046a1b846508163191e021407886f70d1e4d3c12f86ef199206b464f85171981213e000884f111604da42ec24f0bce178411183210711213e02482128d6304dc1ab813d0d6104de33a852f109e04dc0008e47187601e41098dc0826f04dc0a8484f80020d5c318862f04ee0b7415d884f0296354c64b484f828218bc13b800105ba0aec11286f9119e08f46ec46f9828209dc31782dd0576174c33a862f0c6614bc5e58079042621742dc85e6842718c41a6400186ae181c307862f04ee174c1128001193a084c6ff8def05ba050409d82d31a3a351c3da8d4b0912339c701893f0bcd084e0a38dee80030d5c0008213026e1ac609f8ca6826f019c13b8357110a04bc1c484210c5e18cc1128cbd22862f2c1d98cb901be14642268ca70ed204dc3578c8912b21a7e642823d192d084e0008135027634940008277026a04f48a1813b06ae391c33a867704ce08946e08bad0466) (ReplayFast.packedGroup 6 0x20c0e280eb199a334414f8f8d088210ec7c48f830326133c4698353043e4db42d783a90dba4da418b85730aee25a415c83fd05ca12342d9927a853f06cc2108f6f038a0a7c2ba86fd10ce1d640c9886d1f120d4c21c8f828b271bcc2c9843900622c0c111486d88420e743dd83bd119e3a9a2c9cf6f0106071421082c71eea018410f86dd0b263e349b6936901d600c47c1822305be25a47c4843d1f0215d41a987b507391f460ff80748b2703ac018844108763e247c1859312d11c267b780fb01d600c4183870910da1b743e88441087621bc7c447d190da1b7438488451ede0c1c1638f7501fa03ec015803119a6333c46585691a3e3e047c588eb0fa206440e280eb00660b8c43381610856132c2028f8291d700440fe81ff1ef223d475348cb8bc61c22437cf8312d20b8c3e8486d8e1221147b78191058e3dd4030808301fa03ec0e28cd3199e087c7c2842508463e047c18d1f10f91c26384884583ca3e123e8c8451eed1c267c68f6f03220c1c1638f7500c203ec01888451eee06cc17187090fa208946b48f728e13020c0e280eb0e124de436e93f502c210cc21784cb1f024aac7c1484584464e2c10e42c7910a0b1a2c9c2df04450bb60198844858f00c40f941c585da00c40f982ed038a3e34132886e82530b1c09441c585da03ac0188593087e110421d8f851f023e247c188cb03ee0a6446981c51eda124406282c7a5320ae20e2c03105da232c0fb8cd3199e03f416382c51efa071443648d38782234c75348cb8b2610fc7c0843b1f060d4c2208f891f0a02d407585691f160efc1ce8751265e232c16f89691edd232e2c9856908763e0c2208f89087e3e0417680eb006200441118f7704ba3df4195891f05321c766a48f6c8b270bb4018859304463ddc12e868791f63df22c9c02b004a0bb4019801d0062334c66794610b2607d42edc58111d5164e01982df05da03ac00880fd08be3db42028f6f1f06178c2b485891f021a1c2878f8885f34e2c2c982f885db3dd412d8f770062088c012825b1eee09547bc82611efa00cc00e802b28c20bb44b08f7283df063438e41bf80620044465842903ca15a401a805f129607bc7ba81bf1eee021412f93c30ec2176c2db93df1f0507be4a581ef010a3ddc0dc8f7283df098c02f842903ca06c4008936d273607bc1508f7b02163df24a5c1891ee121b612e8f76801706549cb805f03ca238c7bb86a12656047c0058013054e098412b8f751ef221b475393030ad216243dd8f8090db06fc436889e84e7065402f81e500122604350939726564cfc090800b0026252c7c685b91f0210943dd88e30ad209ca4c0c1e512f301c41ec8f8a8013065402f81e50006002400281211ee61b549a792b50eb215a43dd8f810b123e344a5c42904ca4db2014c1fb005124fe7c0893f0ada3e2a49fcf81069610941d98585873a4da43b587ce89b3079426c88c31f0113661d984d90f9e3e2226cc3610766146424d8cd3199e0fc444584291f1a4d9495584d91ee622742c281bd1235215e21f87a180221e8447a483b81ae01c2364d1e5073510d6612836106b2252a1d5c01104b223d47bc401187563a9c00883b31f0a02f47bd81471f0e083c1e48f7e875700447c286c91f0203241eb83cd13ea3e1a0d2c3e50d8100467c280110d923e04211885680233e140c28f7100223df40cd819f1eda3a947c481a51f0e122409183ab0da9069649f883a80233e140f281a50b563dc421a8f7500c2061413080111eda067438e8f88802310d47ba80611f0a07942d5818504c24db49cd82a103de0044347493f9ee23e140f284351eea3e2c0ff898b1f1201d435583ab8ede1f3a0f2c0df1ee106962b486c91f02069475381e507c63dfc3648f8110fa0d5a0f2c6c91f0203241d741a58ad21b247c08f85019207940d283ab1ca20d64177d2331f05079621a8f7504c207940ef8f7d13ee0bba0d2c569086a3dd449f8f871f1607fc0d2800313c924fe3648f81086a3dd40c283e11f163dfc0ff803f062a021c4bc46c99f0a10d47ba8061030a1b247b6819b033a3df47b78f891ee2098404180df127e3a9c1e0871c927f1b247b6893f027a26024ffc3b5193126067c286c91eda3dc40ce8f890a2e3e1c29683bd090e2f5249fcf850d923db47b78083030a10d47ba80611ee2037c0cd8f7d04c206747c483b30e391b267c28425086a3dd40c28f7101be1b242488f89033e3df47b78ea504c20a8449f492f8ed61132364cf851ee2109406f87c51d4e21747b88f8501be24bc21a8f7511a21b244c049f7a63601d24facd631efd069621a8f7503fe262c7c483db00ea1a849cb933f1ae63df40cd8f6d1ede122475281a493cb10d47ba8061030a16ac99e43df83fe098c1ef498b886a3dd40c2819d033e3db48cb8f7c93030a847be497b8446101416f8cc292f321f47c1497781ba3dc2364c1850336067c7b68ea50d923e22177c19b05de3db24afc4271f0921be4378f7c886b257c7b686b30869257e4a4895f086925ae36a8759073d257e4b380bd03e20a647b88f7b1ee6012418c81d3028e14fc7c3891b07c6257a4b3d2b51ee5257e7c089351f0910d67c58f731ef64f8415d8434824f4a6409344359eda10d47b84957884a3e124a7c491073d24fe041868e886b3a9c06b84351f1a3dcc9f092b5127e0a642b48f81078e)) (q (ReplayFast.packedGroup 6 0x3d47c2422184b24db207ac85d01ea25fc1108f811f160efc0f2843300c6008c7b888c30ed61dbc9b4839d073e0d4c2438f831f121bcc21c83ab0b5d03d61108f811f1600547bc80e7077e079421985d700463dc4008858f1c5e09d407a8f7f07ce3e1c461876b26d20e741cf8353090e251c7c140f584423e042eb858f04ea3e2c0118011002a3de40738e2f1ee224fc7c4843901e909d67c580151ef2039c496807c8443088405f84371f0a3e0c13a85d704423e149f28f71087a3e2428b843705764f5c2e985d115723164630853506ae3bfa15dd2d90a5509d61d2820f246508867c5802300ca001c11087a11ef207f47ba82739ee601240db803706b20d9448d42219f16008c00882211eea4f947bc80e71c5d08867b886e11f16008c1d58f710f423de44bb82210f9a3df4486874c844301847c5802300ca001c38d8719273635b40f48f8303623dcc1b08049006d071612a8425077e15c4445876b26d24e6c643400f884a06241de848b038a003c41641c5877a071210fc43b11e9086e7b88519119d07160c4848b0d9106ce21283b50ff905867c08f7504aa079421087c71f1a11047c488d31226233442540c5887a02dc039c35906c20bba02fc1f91f0a00c67bd802b85320aec15a8f6d04e63df2014c1fb12ee4e5c03a40259eda065413a40079ede001c7c081b31eda0714041821b1ef225dc0128f8908624ffa012c21b018a00a40d98d01000e3e04012842b1f061be42c8402580e63df4015821b1ef2009400889770062032c0d98f6d031e020c02f81c501d64fd4997821f05320cac16f81610996085210fc08300523dd40d98f6d031e086c7bc8977018a15a40038f81038a03ac9c68f7b0fae122c0fd8f87028e3a9a039c21b1ef200a47ba81b31eda0a84039421b80523dd40d98f6d031e020c0038f81038a03ac4228f85084a3dec9ff868f1f120a6415089171ef900c60188f8d03663db40c78083000e3e0402f81c5084210ec22085af1f063e247c28759043d03160188f8d03663db40c78083000e3e0402f81c51ef225dc10d85af0eb2031421d84411f063e247c2821f86a61244469839a818b00440188f8d00560094062421b80623e34012802b00221084062d373019501ce4bb8073000e255c7c04031908a001c7c080291eea00c41728f78806306cc7b680291eea03147bd82a11efa00c4085c0110215031600380c51f0100c60038f81086606cc7b6818f010607140758299108a1a3a014c031005207d2062c43300e706cc7b68083031e03ac0e2868e8053001c7c089570366001c01488450b023db40c780831f02017c0e280eb00660074012802b006200446698ccf043e4a5c21780c51f121104287845f26de07ca014cd010ca6162c30f80fe800f06cc7b6894b05da3dd41638ea711ce06cc7b6800705423df40e280290ad201cc14c80111ef608847bc833b06463e140f288671eee086c7b9422192ee01cc0148569058e3a9c0fd81b31eda001c15082211ef90bb62178006858f0b1c0148025005600441d2807b01950b1e019801d115d079e05f929a80e701cc7538421004a00ac00880cb026f01ec21a8f85084e3e22039c073000e0a6401881f311ce3dd2039c0730152108401982c680e701b42108007053206cc7b686a126623e142138f89026e3dd47c582a103fe01cc7be8f7b122e03a2039c0290ad20094008937706aa3dda014c033016e06cc7b681c501d6108421e84371f123e0c7c28197010e07947198f8503ca06cc7b6805f084210f47c48197038a10dc7c18087054e1a840198489075a3e1c1f083e51efe343c7534007800e10f47c481b31eda10840cb8f8503ca03ac0e284371f06021c347400780664a6c1d985b7252e1a9c0398ea7000e3dd40148f7912ee244209bc42905da3e32014c031091a15da003c0731d4e16dc94b86a70da64c341d981c50052001c7bc80a90aed01ce2db86d50ede0f8c1f28f711f0a3dfc7c3813709b23de42bb8857118d001e1d981c511ce001c039402983f600a4003c00703cd16de0d98f6d129606cc7b680eb024116ce2c485ec8b2707fc00687d68aef06cc7b681c501d600940158011019623d40668f851d4e3dc40c481210d1e4a5c00186a712f1123648691fd1f1910be018894087fb3e2c475931c85cb1f1c7c242c780ea0ecc94d41b39ee20b947c6890d1ede061c246842f1f060ff40158025002206cc06580cd058e3dd40308083038a03ac0198031043e1b74433897b1eed12362468f81085e15ce7c1856910f912361728f8d07fa00ac01280110366032c06682c71eea3dbc0e28575086615ca217c5771f020b947c6842f07e60ff40158025002206cc06580cd0e123df41638f751ede03f40e280eb006602dc2b4848d12023e222bbc2e51f1a0b1c7ba85750aed0b960d980fd01f600cc6698ccf0bc615a468f8f8105ca15de1fe802b004a00440d980cb019a0b1c7ba8f6f038a10ac2b9c573030e3dc22b9c7b510951236030808303261f5c10f82990dba0cac16f896887fb00ac0d982c707533dd418bc8eb1f150b961ff8f82853f0adc7bd41b38e123df41638f7501f602fc42285930366213c7bc8f7b19b60cec17b827c836721142c98f771ede03f40d98f81087a10dc21f8f8909c63e0c7c684cf0b6e29d20d9cf85058e3dd442285931eee06cc21080611ede) (q (ReplayFast.packedGroup 6 0x174c2f741338c2a188c166410b85061714175820b045e05a414a40c58b9e4fea059c22b054a0a4a058c37b0902187c47e40738b4a29b2037d49928d5019e9d58c5e8073067c286403185fe199c3198d168057188430982ca80530374110401586060d0a008c0df19f900360db92b5039e218481a400b80a250f2004c0d726e1001e0038299005225247ba400780523dd4343800d1f0a00a47ba8015000e3db40398ea7002202d405880cd04ca00247c6806f0d42002c81640299ee6004412a8f7904b63ddc012c233046d005600680bf01720ea40398ea71f0a00c44a4401180e60044074800c8023009400880b3000e3db400680cd017e02e40398ea71f0a109c00a8f891eea3dec48b8f7d062e465a012c0110166001c7b6800d019a02fc05c80731d4e0a6401283fd1ee900967c2801592ae3e0421384291f123e342c480c48023005400888fb1ee9004601485ab000e3db40068f7103123e1406680bf00e63a9c02e82a7267a1a8401f8075002200947bf4029801a02fc05c8316804b0f047c38d631f0100560038f6d001a03340398ea71efa065401280151ee900964a480251eea3e1403980311d4d00960038f6d1efa065400680cd00e63a9c00ac8e7232d00461eb8074800f001c0088133002a0a7c7be4015804a3e040038011026607b414c80291eea233400680cd00e63a9c1308f7103163e141e080148053001c0088885026500964768f851f0e001c008813303da0a6400680cd017e01cc7538cd3199e0f5c7b8815300560adc15f82b31eea3df4a508261031615a400ac5931f1500360338f81001a005421e89131f1100560338f8100e63a9c01c80151eea07ec008806b06aa3ddc12a8977004a1a8435493310e3e4ddc1388569044a3dcc97980b6804b3e140338f8100e63a9c01c80151eea07ec4bb810b00ea3dfc1d98b52801b3e1401280671f0200e400a8f7504aa01cc75381fb12ee00a47bf803f079a0c5400680870ae500a609b8f77011600940338f8100d600e400a8f7504aa01cc753897700ba00441ac802926da021c7c18437019503d61d986c08053019c7c08029253600a40338f81086e3e0c04383ad0ad203d209bcf85004a019c7c08039002a3dd412a80731d4e07ec4bb805d010a219c95d936d0ad21d849cb810b1efe0d640148e5126ea3e0c2ee8f8c805301cc7538039002a3dd41d98028821700fc1e688a281eb009401c80151eea09540398ea703f625dc02e8240804b3e144af8f89007200547ba825512ee01cc75381fb01ea00947be80671f0201ac21484231f1a3e0c0468c9e81eb001c00881ed0265019e7c28039002a3dd412a80731d4e07ec4bb83c1084a233434940159f0a01a40088f8b0046032c4b38f8b0072099c00a85b31f0100562b480731d4e0f6401c8977002a3e3421d8f830b6a1d643558b1a80733de401c8f8a80bf227c9f0824e807301cc75380390ad2017c01c8023002215bc2b88f8d04963e0201cc0731d4e00e40348f7503fe210c01c80f50c8e01ac03488d900ce0b3c7c080731d4e07ac7c240f59ef600e408580731d4e01a47ba81ff00ce21147be8261004900e601180731d4e001c0088cd3199e00e40ff8f751ee63dec71793e1036e0af421082b1108a23847bf80f511623e0207acf7f086e0d5a01cc0f51f1a008c00880391eea05840654039826e03d47c68023002238bc01c8f810ca63e140398ea7078e008c0038cd3199e3dcc9f081b70c8e23847bf81b3007e1d6435588a28073001c21e83a71f0a3e240e28039252a07c40df41c580e63a9c7c283d911461aac3b787cf1ee104de0398ea7026e017e02f8f74838307040fa413781ea3e340398ea70022098c0b083551eee21149bb93310d4207147c08433026d07160398ea7123201cc14d416184c601cc7538421108a04dc7c0843d086e3e147c48f8307b2244c1514137878e1a4a07ac02300e63a9c0088f85019607941ec843f08763e047c185b50eb21aac09b8f73256a03d47ba413780463e140398ea708763e0c21f8f810b6a1d6435584411f120f640f280f51eea161c03880731d4e001c6698ccf000a00fc7bf8f7327c206dc470829905861c7207ac0730fa23a9a039c01100ca3e2c01180f51f1a04dc03985e1019501ce0b08f751f16039c7bc8f8500e63e041df8425026e15a40328007038a222c3b59369073a06cc1a98f7f1f06012c45f943c838b3e1405f8f710022144428b850d1f1105860398f811f163e141df842501ce3de406680bf026e15a40118f7111d609540b081c4826f01cc7c08f8b00463dc44b38f750ae204dc05f80cd01ce23ac7bc8f85038a095421283bf02c3086c8c4884a826f01cc7c08f8b12ce3dd42b880f51f1a008c7b88065002204dc7bc821f1f0a032c7c18425077e11041a985851f1104de7ba80731f16008c032801103fa032c0b08f8480e701cc07a8f8d04e610fc03d83ae80e73e2c07a8f8d10ae3de47c2802300ca001c2b485891eea09540fe81370e364e6c0f481b11ee601240394137826e3ddc07a8f8d10ae3de47c585891eea07f412a897704e208947b9827580924fda09bc0f51f1a215c7bc8f8b0b123dd40fe82550ad209cc4bb8f710d663db40c4813710cd09ce07a8f8d087e3e2c01180650022032a07acf8b0046019400380f50ade15b47ba82731f0101ce039803681eb) (ReplayFast.packedGroup 6 0x74c0a6855b057a189422f93128ad715ac0a091fe8ad715ac075891f125a06249f0829907ce0f8c1d98121269e1bbc347924121ae146447886c902c63f9c0718cba8d1f03ac0c4829902421b543ac828b009206dc21281f50ad20e7c2458ea101f115ae03281b70ad624b49f08299123e0f9c1f183b30092246495a85690d1e48f4925842b128d1a3e49f807f028224b49f08299123e0f9c1f180df0d1e47ca49fd2b50ad2022449693e10532247c1f383e3076602d44a3893f2479251e4a08755252e234437b90dc92830e7c48e848b249d24fe7f3840b24691a3e0c48425001e1a3c07890dc81f303e474581d2925b04d40a0907e923f05048834919a1e2074a489c9130699245e2458128869b01241a6491392e60f8c9a8491181f235c2486cd710c1a1592480c2d90c8a343247dc04f03a506563318ba0831f23ec0c78189032a429247dc8fb030e064482c48fb92a64122476c62d27d501a6034803703ea07cc22f8e8a8bb710ec0fa905308be176a475c45f01fd239e0459288854707fc1ec82a291c32cfc5b0839716a91556299855491a713d45ed48cfa0c2192a466cb030e35232e0c6819720bd2316462911f0a263aea463c065008e428a462c5151d75230e025838a917f2c1c2508afa915f11042f548ab8df20a52408c5d510220b4487848a3890e1224840488d8c2e18842c64885958e2b042e48c6e8cf719eca3f8881847617ba437c67d0df516762cc859c8aab166c2aa486d85160cc2433c5cb209921869a493548aa318a42a8485d8c4e466242bc4ab26a9213e4fc84ab13bd212ea158a0090930b740a64845905a052a421cc07020e2c3a41cc2fd06020c9a408c8110abd20b60198021023920563f48296902337740e585668ffb0b44a4847e995be27340838b8c8fc34ac430647d9a1a62b7a3ebc0ff1151070631081c08fa3069c45e47c78c420a2ca4847c5964a27240838b888f6b098412e915c8f4318ec5ac479d8c822dda08cc111023200da3ccc12d11551b260c386c8812713bc0494393830e0e4a15dc03f05751d86218894e801f037c007475d81be230a28fc3bf0a3d08b62e4822c81b3036458d45018a92140236fc1910dbd07ee0fd92a68d0f12f42c2460b8c161a1a10fc2d9043d1d3621289fe8e870224736471d819e250a185c03b1f690776243830a805f05940ee401b805e006a38dc4e71bad028606e80a08e3318ac462470985fe518a37ec5d30e651be63158c36845f1734117401b80362f32379c28916111b862e88df48dbb0beca3146d380a64b72364c0d11d551ace0c78ab6886b01441ad838684c7098c21a469d8ba217841d28df48d272e548f646878c26188430c825e8ca74a9441944d194ca169460942bf8e82378c3c782bf09a117d625e8e0e80db01b40a545df889e187ca4484688bbb1d7493045bb897e4b122dbc5d3214d16d62d38641072e14cc0f0857c850b18fc14245b384f6392a2d7c07b013603a22d5c3f113660fba0d9c759036516762998f9e8b270c0c9e0458582320df4240457b86ea11f22bbc15716b515ce299857a8aa718c441c450b8c66397227bc5a103c2462a26cc4411e4912360838470886b10cc2ba87d8885f025c938823088370bfc05143fd81f60a421d5cd691ae107060e082ce83d314cc0f443a98c4e4f321d3c62d0e2619ac3cb872b15e2154a1b4c4a527610d965fa8be9094a2f6a1abd2bd00290c5e1f3838282ff067c18b817e86ab10943e24343831206b20bfc17f28ba3bd218bc4e909da142a18ac62105160a2487888fc85df089c89a42ed95d60bae1b98ae485cb4bf4172836d14a90b961b992fc84eb08cc13a42c786122ea215fc407081a1fa215dc3d1053f06a49cc883a853723c498b89c684e30a1434e857a8487172c2e38c708127024c12184bf1889090e0498243097e508212fc3630759090e121809309ce13ac24d825f097e112ca2d8c5684bf12fc6354243812612fc63c40938126139c62a84eb18d211dc24d84bd17e6310c22590290b461674638903518e9024e04984e7179e139c24d85c707ee12f45f08c2b0c7251d46cd409389d609c40498243097a2fa2121c4e704e2024c24d84bd17c222045ed41a394b616945f740938c4e139c5e784770936171c0d1844b0126090c62687070fbe4bac81a8c508347171c0d142438b8e0a6a0d1c4eb0c4e2aec53e409389ce2f3c23b86790936112c14f85a90126168c298855f1501024e225829f0b5216742e38627111a171c040809304861c4c70481a302ce1ebc3cc85bb09ee097c2ef8743109216ba14fc5c70c4e0a7c20d82bb0bea366a15dc5c70486059c589429f8b8e189c3f0427189ce2f3c5038271140214d427584e713e627e433c89eb08aa13d49eb881084e313ac14f8a0909ce27cc1fb89f90cf20aec4eb926f13d6280c22a84f50a7209c440842bb853e282431385c709362aec4d4429f89ce27cc1fb84eb13f2126c25d89d728da27aa14dc5a306de14d49928f9e84e710ec82941bf837e0a5a138c4a50c72115493184f50f161f7c3bf864b0ada1252125c5d326b109061b484028443088440a82410a2e1e72120d12f03fe3c02110d0e922b6145c8ab421f898e086e322865883db04bc143913a83d7174c9f741e986e615520f2c5f924ed0716182817c837f4ccc2aa4161a3b6468417190d0826f)))) (q (q (ReplayFast.packedGroup 6 0x448c7fb8d4b208d079e891851924ad02e61f192f481330d641f181e6808301240db804100fa02fc95a80b916a60262106c3b90419084e9159241076a4952069c48d020e4d2a05cc065009206dc109804103e601f405c92b501a6160435f93ad03a6026411f86470aba07344208d09050e089a11fc379111d089e33d8ad483670b0c0758920835706ac35240d380924ad40db80d303e506ae0d986d4824f065c24881270ec1028621480a083230bf41784041836e01040fa417b8c721e820adc0850102021c7e9412982521244244920a82534834245921681f3046424040eb8cca1894054c45f08ba00da020c041036e026602481d30a7e246a034c61f0fad01060db81f5036e01241a6855d039a4e940db806500d2008c1a690f101d601249f083e301a615741bb8405053215a405483e7076603e40ad8141267602640c78041025241020adc0f9036e01a4011834d00924f841f180d306ee160432380a907ce084c72288c7029904a681b903d0856056a07cc065009206dc9f083e300d2008c069834d0aba0ddc2028ee721e20a6405483e70252053407c817b081636946ac8e89126a39c20bdccd719c2341449a8cf8825306dc032806900460d348788c6327c2087c1bd83e700f602a402483e301a60ddc7739039039a03ac14c85690766050499d80ff11d64e2c22785e11c5e06842798129140e49fc4f94129831e22d4348842502b63fe409487e882b724b409041299ff2210c0ab8f8e824b08ec5954099815202647fe40d3836e25cc0e940a980d2008c0db804900ca07cc0e9812d21e1026604c80a90092414483a9083031e41740bd80ef02ca0cbc06e8c7f047206ac83886ed265e32da054cff3044d0266034802307c60ecc0db804900ca4ad49f0800d047e09bc2b481d312e608941bb90f1080a04b484790891f2210ac48e87510d5e256482e40418082019402481b707c60f9c1d980ed01324f84006823f0532074c4b98377080a063c88e9111122e445204cc3e707c6012403290ad1b52447488891091f7643ec0b4848b01a6095c36f8ebd21ea10ac44f82bd22290106032804907c615a41f383b3031e010409481791f4a056c04c8191015206ac12e81251a7626747f091bf0d9a09b4a4a419181da0ecc0db93e1001a08fc14c81d3044a0ddc4b98d4b080a3f9448b8fe882b73e941f383e3009201940bd90511aba42247c8908327c209d4077806301a20af48388d130856423a094c07b048a09bc2f74099831e1bbc04c934f03224eba054c0a901ba470c245896b1fb9049607683e70082063c2b483e307660cbc12e90c9238604944ae8433061204a48e2409981da1bbc376934f265e1a947ee829921aa227c65b91a48083063c908909321b203b40b280411fde09bc8e4832f01ba06ac37786ed269e4cbc3528cb70532227c8d7404182ca0344020815b01320894006425d8322122c19791c282f706dc82890751f2241740c3817b065e420c113d33b20f50646841848b2411049683a91c9238647347ee848b057101a60928069212a04ec8ff417b82ca01041d8817a80d301240db81d30eb24f840db81f50b02161c1cf85db024a0124109806506ee15740c8808b27a61f1c03489212122102c7c9823918fd06460db81f50ad20e7c2ed83b307c615ac0928367084a1da404481911ffe424483b907320aa3e4c48e80e10082089c0b4883d0ea106460db81f50ad23fcc09d91a1100243f48e391c101be09740c8480181c2094c8fd8191811201fc2128063123a4da49b6840b1fc606447d447698aba0ddc3ac93e1036e07d42c0839f0bb60f8c09283670092084c03287c721e21da47f980fd02b24dba3b4c37703ea15a421280630766359c848907720e601a4043891d01c2094c82a936926da06146da90568eb30e7c2f645db836e10cc0f981b7122607d2219c35b009201940db943d011a084c9f093ad1dce176a1cfc1b70092019495a93e1001a074c489823f06ee0e7c202c91f08090e7e1cf800d047a3efc205911a873f4f842b58049036e074c1bb800d044a4ad44898569047a0ecc1f183e7024a0d9c21280df0bc20ffc1cf875d089a1f3c84c92590a2204bc286439f87661dac3b493690d5e247481f89591fd90d9e846813b23e504960db812503e50ae6219896a824b15ac1f383e30766012410981b700ca0a641b3904324aa48f474c848b024a074c36a855d0eb20ae4925808d287a1f1c2ed897303e90d9e0db81f506ce0f9c1d985691002109446886d50eb20e7c245912091a30a642b583e70dee4054092848b21b920061b383e322251016046843b080a1f1c034468f88163f9a1b3c56b07ce0f8c1d98049042601940c4868f27c20a6440093d3260615a4489858111a21a9436a934f0eb21bbc1b3924111e2058c0b58fe704724e9a1b3c5690116109448c8761073e0d6c245936f06ce4962468d04520761094468892d891625aa400c3b307c60f9c34793e10532047c2b581b700924ad42b4891303a605341bb933b0bc20ffc4009045126a40ea400c0df031203b435292991001247e21d8e5e900324648d3920f246a108c4004919884a2502489c6470ad60f9c1f1804912e6244c2c586790c3e151423f838a8d1f06dc0f983b307c648f41f39255091615ac8218fdd0daa1d6415c924b1d32047c0248065057b06dca1e828b0426) (q (ReplayFast.packedGroup 6 0x52a08fc96901e612f4011811f066a17840f6819d09f210b496983ed0a0a07c42c084590cca125219ac5ed071e090e0118242823f25a407984bd00460cd42f0811f025e13e49de83e925a60dd480681f10b0206aa08fc96901e60cd42f08d35097a18cc01180cb00f60fbc1f883a30b7213e41be900d0f3225e44bb8067094a0da4429811e87db12f403c837d07d913e61d185b9221a188c34388c6866b25a4079844309f24bdc25e8647004617b402c858b07de25ac47a84e704820cd202cc1f107460e942c18119107a1d0c47a81ab039e0df402c44f98c8e008c2c6888d0c3e0b4c343812d1151125e011883d026d1256319802307d24ef41ba891a835718cc22c891a81e703cc4b481ab033e1254151c5e103d9090e2f681ed017e12620d5c24303e203cc27989690c8e15a414c84950bc216e40f6893f09f201cc4bc864f12ee0a8c3ee87db0fca118403387730efa1e7c28e84511cc620cc24b81ab0a3513e605e886f0986201c29783e907de19e46ab80410bde1bf4990449581e6008c24a80bf019217b424cc4f90fd112564b480f303da110e2f6838f817a25ba121c0f30486067c4b4896703d9090e4b4896701e613cc01181ed033a443414588d9071e0e8c4638079048601cc151c9770f021182121c4c3100e2d24306814a83db143428784c3112503ce4b48d3503da0a8c24a8b03066a25a44bc82a31a6a193c3ee877301e6090c16282b50046262c03d897708c224dc03341ed848625a40f680c9066a2c0c19341ed92d225e415188070c9e1f9c3a580f304860ad41838647004607b48d8824b20d227220f6c1ed08851256a5c89790c9e1f743b9897708c2019c3c688330a9e11ae58f910f14010be62f083a5066a09042c5424392d234d412180f3050e0be2221c2df04d10cd62f083a508850b7e065883d0b5d0a8e69a807281e725a469a80f3048752e4039820192f2090ca1c40f392d2259c69a80730c8e25e414c8023050e2c0c15183071316033403d8201110e25dc4bd93b10fba1f6c3f387730efa1d2c199833504ce261c23080f31172187c27140f38cce0ecc1c78d1f089e125424c819705be20cc23580f326021a9436686d5265e1dbc1d087cf1dc5221e2c6861f25b21372100c9690046259c4c5807b00e625e410083eb06d6193c3ee89770ee620cc230ca690b4a305a100c9e512d20e8c5e7802312ce262c03d8321050e199c0398979110e01cc4bc89871a3e118474782010c9e1f744bb8a7d14d22a043b993e893cb2f3c4b4802312ce0c8403989790bda221e41e94428547191c58182870cce25a44b38d3500e625e42b48023110e0b4ca0a813b025e193c1f783f113ca1f743ed83a30ee61df406580cd0546347c227811f06d60e2c02b846917ee088452e42a39cae3a6c6ff8e87197a3a440cc8261054527d652e84a514bd2796011858d1a3617b42a382f1107a08724e4c33312f501ce0398977094a303a4d9d4b9287101ce77e84a1095601ca4c5c3210195261e33985ee81fb19bc1d18d1f01fa08fa4c0c5b9221925ee52785a5178125e631c8977987a169453947d78fae1cfa4b5c5470c3e151408c847e91f7092447d824c92d3068c2d485a315011b4e369848292cf17841d2858e92c712bc2d1942492bf1fd4583495d833e032a4abc5cf085d047e323844f0c3e188c45c82d3071e047c24c4953851636424a7c1f11171252e2528a6e9293197c638494788a2041c9a649418ea22f4a163c941167225041638b7892832e0c1848b46927f0a1c0ce82f905a524d63149004917b13d445e492d8b6e09a23ebc5cb0fad135e2e78a9a82df05bc26b4921841635f248fc91f1242102c2038fd69243478420a8fd8923f3f6c8fb840f23c51c0e277907c876318e41d441b39d8209b43d687030761006600c81b291cf006447340eb803203aa054c019015101a600c806881f3006407c46d380321b4a08cc0190231204600c88108dbb006436e479980321e623fec0190ff91f1e00c87c6862b006418a48a9803222a21abc01906ad002e00c800a923b00648c9491b80324dba48cc0191bb9245e00c8c0c92270064509470980321c22468c0191949231e00c8ee6916b0064a30488f8032518a421c01921e120f600c8df89007006464f480180324af23f4c0192515032e00c80ca806f006401b4459803211623ebc5c717d51e863bc846a8a97258c7ff45278a4e152c2a787188ed314cc14093d922551d862e685c5153d1d6632f8bf2814b0294865804d09051d462508bda8e172f441b98bec8dbf198493e46af820e42ba34dc4510e31176e1c693808b0f139c70a44df884a0e6a035c5d5214d01962e5880280334d9c035806509be00622b5c6610e0d157609490868a9b14cc0df445d89421a6c22e45278a9a388a28fc4b91cb512d6275852688bf171ca32445d894220ca219c129210910b627584b487730ee47b293a32479101631086170c3a188c38585908773261c28f8f56852b1be414a85fd0c0644f21d8c59b24bd0e7e3098615097637da1b3c5d1097e389a1a6c4bd01610bb62a181b70ac10af65518aaf09422a92004cd231ebe492c91a911b0012424215cc04700f9091e123842c84df09bc0b48167204d09be00381651f750976176836d15e5091e123816b02ca3e52122d11f1fe2352c821423f89ca13ac2304227a136) (ReplayFast.packedGroup 6 0x154c15882c3029e14940d040e980b24b4419f4019824e006402c80e906f65142074c2bd024e03a402c801900460c542e882c910220c14096810f059e25842f742cfa86607c432787dd0ee61c8c5d185df01fd0b260f8943304d204ba15ec0590032049c2e882bd0ac2187c011831509510af62e880230ace16fc4214127803201642e8812701f30dec25e80f8824f03a409381f183e20b2425282ce83e312ac2508c2f0b3e29b2093c059003203a401183152866193c3ee8773024e0dac0f88811025a160428e4127824e03a402c8019089e0b4c15e8023062a1744318855f0c3e186430985410b1a110c198881088874c7c5c985ed113a0faa15ec0e900b20064093844f05a650cc011844306d607c4408812d057a3f1a221c5d10abe1504221807903960fac98f889d0bd90b4e22780c9017e016400c812701d2008c18a85d10ace15842df836b06fe355c309891903ea04b416983072866162432788390fba1f9c12887730e96099c2c0833317610af632787dd0ee6040415e451d8a3a2bea2cbc5c71805164e32787dd0ee60af623882bd10c6146a2c6c1450b1705041f845898c9e1f743b980590046158448c812d0b0251e451694388b03078c2388833020223ac57e910f13c10cd6a19812e859f302c2cf8a5e85932fec2cf8a5c857b2a8457d42b58ba23c92097d4b928ae50e2093c0e90032016416a812706f60164074940103d604bc15e8e4b04ce52e416f82b513ea16242cf90c315e90ad631384ab085e0ad20dec09f1c8104be02c801901d20b5409385d1066a50040f5812f06d6008ca1985b3037a185422785e70fd210ec27194b9059251e4a1c42c98a46114c22882cf15f904be16a831f025e0b22227c0590ba203a479242cf8c06114c22880d313c106f6074801900b20b54093837f0ba2110ca4e833503d607341b58023062a50cc2d98631059e0b2c6798e4b0bce10ec22781bd0d6a027c09e8e88889f113c2918c1b0b3e29a2291cdeb08d1110e01183ed025a2462093c1eb0b66008c18a85d10c62157ca3e861f0c32184c2a183ed1726110c67985e7087e0faa074c01900b24b0429f85d126a2191ca3f85470046049c07485810ffa09a4a5c852305be22fc2a290c309422e422c4cb85094a2e1a2c1c6b51c95148e02c80190ba24d44323947f0a8e008c18a86bb0a463a2a2c0c10f1579148e227801900b217449a8836b258209a4a5c94572872388c31c8c0081d3016400c92c10ba24d44323837f0a7e008c18a863101d2148c16880eb0aff2f3c293c5270a89151e1f180412725151660784a51801149e25584a1056a2bfc61885c711d9148e02c80190ba24d44960852281d3016400c8127258251fc2e8935106fe1a7432380230c4e432c0e683ab05da4e4c1f1814b025e032c074826703e20af416f88bf109e025c21780070cbe4ada16fca63095651e215ad3b713b107c6a2b851d15f636e44af412780320164960947f0ba24d441bf869d0a7e191c2b48023062a0ecc318829909360f9c1f0939303e2210c07581cd025a14140938c090a460b7c0d082b51f8d148e1b5851d15f61174583451d9542171c60f910f140d146e2e38b2488232ec44e9910f15c5049e2088683024e1af227cc1a70a4512562e888fd19221582239c4730c49006600c833e890b522c58140f9988e008c2af861f0a8603e21f6c62107d911ae01185670ac20e0448c444383ea0b2a19ac5d106690fb630982ce871f13d463243698d7e392a167c335059d0d1e2a18118867f43e4935433585da07d200cc64900b204342e8903528fe015c29f864700460064623944b118e07c401b845902320cc200cc0570a7e191c318802328e60e141ae84c917960d649c980410d763a2c3ea80190562053a17cd0cb18fe0fc2166d3cf0fb90b1605484e28547139433f41338df60a8c69a844125b1047e06485e280b30164034c0691502167c63640698b2e1694541405980b20b5408f831f054617842f3867900d21bec4b4406980b2047c16a831f054617842f385c3063601a403989791365047e02c82d5023e0d044378968823f191c02c82d503d6047c17d8924823f01a402c807312f204cc16a8023023e20040978647059a09fc2c994b90c4e11844bb84510a4e11aa0f6c9a114bd04ce02c82d50bc2346c1a0406980b20b540f680c9063e04bc1a08069059204cc52b86710b1225a425e849483db016416a864703da0a8e011880116560d1a0f6c5e10bce19e40f6896884872f5c5f241ed804612f41d2896b0b15047e595833e822333a4a2e40f38046032a034c0231a36244c18f834080cf02f4a47405992d2047c02c819f0546067c1214059823e25a407984bd0046016403381f10b720b1415a83e906ea04640a6406792d203cc011806707da22e446c88a9025a0444034406792d203cc08f8059097a18cc01183a30afe07b446b92ab00ce0f8c5d7811908ea1bcc15bc6b52431019e4b480f3023e01642bf81ed025e0e8c69a8307097a191c01183f100f2231c1678141090a19e42f7826712ee019c3a489c883db25a4079811f00b2178425e86330c8e008c065832700f6199c14383f10c4a11d40a9c14b056e054a02cc443097a4bdc3238023064e17b40f6805907de23d446682f883db008c25e85ed25ee18cc32389670b1a23d430f85470a8a0fc434387990232))) (q (ReplayFast.packedGroup 6 0x443c7cd845d0a9e2c7a166c1eb01d1060e307840482bf3674803815f213d053e331865f148d04be0068b710b3e290a085c45326ad03a6096810b01d21bec33c8d3509b2179a074c12f025a060c0a7849b01d1060e0858068829f4dfc1bd80b10a861ee4a3e412f825e03a60859457001a51bc79a814f1b9e03a2097c1f1021704b40858807025a04bc08592c1030609a400683250c92073c0d181ab85ba45120c1c12d025e042c134800d00460b3418184ef28a2045c693818283430e8c1f4412f821604b4403800d021609a4a5c812f117e15140d081aa825f0034085826902f604ba169d3e10b1d0b3605e80bf06560d5a164c333066e0c240d38b98835712ac5b341a3801a181c2d2897b03460c2452141a3949216945cd41a1a73e1cac313845b05be19aa085c12d02164b0481a947f06d6432c1d5800d03422a4c5468627034651e444b8aa8834726bc1409431020e034c25086f90b8e2ac20d0c5d103460684a3b8db9136e189c2f78267085d0686313939f08b61cac95f81ab09420b4c0d089e6835751e4516866a834700340d18acd13622b3ca3b8db909420b220d1c627034626ec4e089bd0cbe06aa0d1c2d328f22d3432f83808343197c2e487068217528c08581a10b4a2b0a0d0c1a10c76265450b8a0b1432436c140865f029e2304947849b0202284470d88a5142906860068a910b4a2832085c649001a042c16e81cf025a189c0d0849b05f20b340d185a5163e4e7c3958dc30cd5068e006810b0c920b7409681a109360be40e783310346268a198c00d0216192416e812d0342126c17c82cd039e0cc40d189968663370c58c42cd839e003416685a5034626fa166c9990347025c7e141a1839e068431d8dc32871068609681a30341042e09682cd0216189c19885a505821c1c95f939f067e10b42668b10867f2bcc2508b00866304b4198842d067e0b0458c894b14f10cfe51384a514490cc61988a7f164a26942688281020e0dcc45543318c4e197c38392bf0662288c58c8a608663501c4d1943114510b3608582c1245d042e0d0865f0c4e19ac39e87170e0e4afc006810b0b4a2b4c4df80c505261b64104827f0d8a2cc2085c65f1332287c51e810b018a0a4c519820904fe1b120d1c65f0c4e1c1c3ba87a7039e003416681a3097a0be419f833113310cfe00685a515422b4a198c0971f910b3600682cd197e26fa166c00d059a16948878ad2859b287c51e837309190b0632f92a91291068e0068a37169506860068b6b0b4a2902096c12d067d053e31382cd0c9d04b616081a1029e068c011800d0baa0b4429f8c47215211640968649168e0d9419841a38342068a0a7c14f03421124006862708861d64335872b273e2bba221c649021a189c22144498b9e171c54f44438eb22d0c54789b90b920e0621782671c95053e0d08381029e1d643138725088616949cf8aea88871d6452a8a0f163228820a7c00d03422d042d2814e87031d8426b41a18342174c160802312d214fc1688c4721520e04221883f001a0bf4011803708b204644358baa888706844b4838105a20b0429f90a90046174c623803708b240d46bb85e1001a0c94806864905ba174c62382d10b52008c08c84430aa611dc0a6812b092d110e33e847f09360b3a1c0c1eb0341025604a8c811e8a0f2c7a842bd9e5a3cc41e391ec8343068449482c08343068415e84af14c6129c324903506d604340068a99167a319c4f18aff0cbe0e0215ec00d03420b040bd8443179e0af40d08bcf206a19241b5810d0b5200343138a3b141a50a44cc42bd857a50e2221d03508ae139c22185e10892136c21e86e088934f8c3704443a8b23fea0d0c2c10342110c38189628887168c0d083d5079e16a43138a1714fe268c32f919e8343168c2d481a1142e29fc514865f0b9250da0d0c5a303410e06313919f07aa50da169c097020e001a160c2d307022f4c2d482c08703003416542d385a612b43a842d3801a0b4c2d493288663116c57742d3801a0b3e521845b14610b2e57d845b16a10b26711914b08a2041c56742c382f6193c3ee877310662d64291845b08a22c1a160c4a714b90af622d947684fb44dc08387a10e5106ae2e487f48343003451e85a91681053e0068a350b4628f2099c6310ab611ca098c3050aa5049e29f939306b2512a00cc379003103a632f8c7480b3197c54240198a7e0e040d5400d801a016400c80e9021f17442f382b5088234d2006c0590ba20064074800d004620442f3831526a2191ca3f869d0a8e125c0988d350986067c07ec98107dd03ce4d4859f1405003602c85d1003203a42f385ef00460c54006827d263e039c9b985d126a2191ca3f837f06ee35a40e6844905da160c9c98e8b07c208fc297400d80b20064074800d056a032416a8132801b16cc2e885e70bde008c18a863126a2191ca3f869d01e60ddc18f9419001a4e4c88682cb01fa0cf2074c01900b2174401180e909d6311c093810f05a21164096c1191919049e00e8381024e11aa087c05901d2043c19f4127988e18c4011855f0c3e186430986d2821f17446238647206a51fc29f87be81d3192402c810d003203a419f80590ba20d7481a853f0fc212547148e4b00b240d41ac89730bc251fc3239393008218c40118279047620f408782c110063a34337852a821f191c9c981591d16) (q (ReplayFast.packedGroup 6 0x392c13b811b28020cd2291c5cf0a4515ee757882509b915e68998d568aef22bc286456d8c6238ac2b043ed87da15822a7c4a718691516083936123be192a293c01d28c9043ea3f810e8a47171c4d5451d820e217218ec107063a50c2283c723273d13ee27d84af15cd13ee57f84a715d113dea0e85e689b311a4a3c424d8b8e093226bc7fb01290fd62e383f489ab055c26a44d188a61c32266c4cd16ae18f45b744cd8c7e190461f44ad872e13da24bc1a7117912564a685aa891b2ffc60c839717a1113e227870a88e718a43fc40079db23714003446f8be61042235c9d11d8911961b68bee88c34a342f3445d9e4e32521b1c363252a52821e1c6650ffd0c26389914b1c461e5c232421397322efc1848b66805b00b41ec88951ea9083610683c308ba48a41de9222841b084c1069225077e488222ec3c9076e48f222dcf43242a0f049074249a31e0922227c36f06da3052221c9cd012e2a5a217c4dd09c619e49ea42a38cca0a8a208c629275110166358c5709ea31121efc8d50f6d0f6e3328506879f025c93a43b9a23e0f0488942a19e863b5c7628eb91dde0a846a5436587720d941ed83cf07aa3d1a1e8c6911d5a0eec76c800707a2059c80543d1a0420eec81143b986ca0ee41e883c91ec90ee67a683d724510d961b283b907960f347b443b99ec20f4c92a43a58ba2150c2b242a19dae0a84789437d86fa3c1a1d1c4eb253d0e661cc856f0ae247d21ccd16d0ada45e21c0c4151fbd0df68b683c122e10d96915922507b23d221abc6c10d690d565f088d317d10cfe06b81ae812b02541dc43318d7219b41da8682857b0af419843018d260c048458f3086633cdc8ff83c123e50cae3c28770860323e41da8f2a82f7115c138835b09c1046e0bd811b16e90b7e0d3931882f7171c00e86270cbe1c1c3ef817b0c99046e08d8b25003a29c2169c5ff08dd093e0458089049d0b3e2e49464859b204408642cb955a128455942c9982e128461e428d85fa52ac1468118858719343ee82c18c4e4f3a146c28d04324a8a08dc01d0b8e046a138c45714f6235a08dc63b0cbe0ea2089c11b0226246212ac5390bb20e642bc424d8b9e2a52111c62d279d0806333892c83e318b434641e58c721e7208ec5f1023906ae25290288347035c1aa41a1806635fa0c9c62d235106163318576825f197c99b412d8c7e09c2095c19309f5047633481e481bb03744774011831a0042074c663218501e6909891680d3174c28540319282129c2568c00803b03a4096801d0ba603e4018806880e70deca3e403181d207ac00e85d3025a49bc2b48633001a192416e8079060a13bc111803103460c9471a80728063007407485d3006201e2039c5e500e501e607481eb0c92003416e801d0ba604b4937856900f2068c19291d7025606142f0807304762eb48198fd5270a0472039d1d70ba6089459591b3049a04bc0709169036209540394185a3ae07ac1d980230bda0b4c8ee8279175a4f841d2842901963f548b4818501aa0f7c794841508160f8c9f192068257003407481eb00f20c9400e85d3025a49bc0d186490355047620591d480f3007407485d3025a49bc165811d037a0a3403c81d2823b03a4165827905fa199c00e86330ba604b401182230bc2179441e811d266a093c10c8023097a04ac23d81a1023104ae25e845909020dd445a886b006d0476096801d00f30df425e807907e101ce0fe89ec80bf12f423f84bd0af6046200ec05f01d204b40068649004607ac16e811d00e618c4408801d006635fc201812b01920ca43848159071a0b2c1608bad04021a7c2cf81f1059d0b0600680c9065251f40f8836b001a51bc32787dd0ee6451434f88130b3e46ea100d1d723aa102c7ea412b8256047607481eb00be04b40118073102251fc10082ca80e7017c08e849b0dea01ca126c89f03e606dc12442239aee03a2100cbad18c504be11188fa823b0b0410040f38a8a12aca08405f81d2017c05e80bf092d017e096811d01d2174c006805f004603cc0f880c90fd2126c29640f3825a03a401182c31022007499a800d023a174c0f5864905ba03cc2f3843b0986314a079c00d01d204b408e82cb04ce008c1618811003a4cd402f82cd001a03a4a3781eb0c9e1f9c3a582fd29723cd4079812f05920932166c00d01d204b4a3781eb0c9e1f9c3a5826700462044019801d01920ca41668233122e03cc09782c908210b36011881100660074168888f0df90b2e09b80e885870034074812d023a01a402fc5d30bc2259c68d81f3106e017a12dc5c718b509362e38a4d0b3e2f0a0dec23305ed047608e812b81d2174c792411d825a03a408e824d0046204401982d10c6200340bd85d30c9240d4a3f82dd07fe0dac09581370bce21bc69a883d03e608cc0ce8891037a3f1c17a81011a42164c12d880b0942204a12dd16920f2467487f91d723a6096c007412b823a51fc81a836b025a03a4011881100660ffc00e8649001a093416e817b05860bf441f80cb025652647e381011222138c2bf8592858740d41b594b90a4e0b0c165424d80462044019801d05a2174c1808277266a093411188d10db9047607485d3025a00343248023059a0b7416f81370bce130c8a18d35107a0674933884902a220b403c88c3023a34841f442df858200340bd80730c9e1f74425846112ee) (ReplayFast.packedGroup 6 0xc038460989fa222c8b84593a1d602048b891750b260044304865d881645ba304c05d1e0e01ec360459389fa45c406686a1082a102c8b5916f0d820f8c4a18f0689fb45c405f83b309fa45cc1e483bd22d62d4c8b644fd89fa02fc2c98d6322d505ae0b58ce51a75164e8b883cd1e0e038c2c8c4151f951576203916e89fb45c41be916d076a45ac224c0e308923f2a259c13d20c511268b880bf081651648b744338e3a3c1a176c2ed03e50fee3b3893087db34e469b867e85a7114c08383ec852b18ac14a410f821e0432129c77905a507be12981ee87bf035c4e743db88924f2a1dcc3df06c90ede4e18107169d0d5e2ae84328663121c1db81dd0eaa1d3c25940ff8c3e188407f42e3810a331a15bc3b9056e0f1c1df8eea856f44441ec8ee882ff200c044817e83b31bb499780f102ba027e2658504806b164c5454033804200d41ed809f03e60adc3328021006600d49558e1d0661027e01083db07f61ae401083db0cce00d40f98529013e29140ec86b0813f00841ed80350d7207cc29486650c3218443338357278e13f435a809f0802182495586cb058e0b8c2c8857104ee1cd41058a9c86af1ae401083db0cba07f452d41d98c3218440ec81fd0b220d5c32e46b980420f6c1fc46b1965229140f08b7e87b7199c03e80bf25f60f6a1d4c66b280a0ea2352c53f0c864f84a254203a73e09b4101422d84da08b2152c6470c62199c00c82871a1108b611682a50db11a4e25f86c28d23072c48e468d95de1b645c1464da86619343ee872305262bba21dc1cb039200da1dcc3b91ddd0ff62e885e726ca10eca2c88fc837706ec1fe468781be1132338c05700a21cca336c269261d193e2528c228c6f0c940ac460f8c5a3b222ffc59b0a6615f2218d33f26561244218881f0ebd1576451855c8bf70f641df8f3a8bf345fc7a081ff243517ce756826f07821a422f2c9a51336267c4ca906f133117764b083268bb3402414b45c9a2da10c48ba45bf97a20f444ee45b99f8e157a087c37b021e157a137c26f215a09bc7d29010848b091484a44598c3e42a422c45b3a6424c7c28744d5961a26d45458add164a2c8c26a44978cc2125a1a3c5d126fe0d3462383468b63191c81a947f024e015c3c9402d805a43b22d7c60b25ea157a2d2c3f71fd5168e1fb91528b3f2a1c2cd8c768b3b041c53345939556041c4d6458d8aaa4a9486245899c4617fc49a43098c520c222c3cfb9080516061b785dd0b39155e24f84510c7a1c62184c3090bf217ec45985568af31ac48aa45758c521e8a2b9d49f164915b630890ee8acb00d48794563a41e15d48c045458cc229da237c5d708dd047600e85cb0239149e04b83f71fd912d642e85f10bfa44b2237c59b0ae505ee273817a84e3139c13842558c7a09521cfc39f0ca90fb631691f083df037c0f742c581820b121eec62d0ed10e9627988c485130a243e34363a932143208ec11d08de0ea21a2d2910f0d0ce69998d3c866b0dcc2ac4333895e4b3a18fd3110f9d0b0e18183c2858319948d18457123500aea3f802b05820cd443b8811293a046c310861f09510b062c0802a8487198432f8c27189101ce31c8637127100c62e3936b048500ae015803100e60074a19864d0fba0b0448a402b806201cc2e8802b003a50cc32587e50f3e0ce4161836b0aca0e942a08333063e0ea2199cbcf068a0cca18fc5c708262f1c50392e918d10b0ea19864b0fca1e7c18f87e30eb60b0c63a8bf324c231a219cc03100e6007419c83632972519497a836b0a2250cc32587e30eb61f7439184630a36171c6218c7517e62e7c1ee8397277e102408086d7096a433c4c79230867300c419c83638ba2159430f851e867300c427586311e1e515c00e943306722f3c1d44339806213ac0bd43338232161a18fcc35176a2f6c27c89ea84c7171c5fe4031806203cc1314031a8660cd42ea801d0c62098c32687dd0fb61cdc199836300620c7c28e85970672146c6008c1f0b620fb21b1c2fd05464bbc18f433384c61284a19801d0c9a1f7439183350baa0ccc018831f06c6146c89b89ea86c7171c5c740318c620a8c43780308667098c250947d066a175417e836304ce18c4151811b050e50cc015801d0c9a0c7c3f3874b0a4e0ccc183938a82971f840a545278b8e2eca131c26328f90dfe2e387c484c700741bf9433003a4bbc131451d8b8e2e221bfd43306d6192c3ee877310660dfa1f6c45503e10dfe4f5910f160d0d8e2bc825086732e3457d8c071b2a277a19ac02b05cd0c7e5e783a90c6e280c590851d18350b9e2e884f71c95098e6cd865f1b7228b42a28a06822711241d4402ba8fe0cd4039802a821f187c0899018805700ac08d82d5066a201c18183b30532007431885d1293a07ac2d9947d0b7e0f0c0fa83ed285a186431086130a82349c1bf895302f2210c94a8363027204d417385e32482207492d9195249e0d4c131402b8236043c19a831f0ac60dec92285c300560c6ca5c80f30a4d0c7e19a8073023600ac19a8e4b06760ce4087831f0ba25274a3e85bf03ea15b430f86130a820dfc4a984f1252a143421741c18c3e18640e0402ba8fe046c16a949d0b7e07d4015410f821e0cd619a854f125200c419a454fa8aa153c5f4458394c612bc22445818c920432088c4ed0606044219ad47f066915fe604890c866b))))) (q (q (q (ReplayFast.packedGroup 6 0x37bc002803f1f96000c02685da807f001428881ef22d600fc78390eb01ca13b4297935f1b260df201fd0eb22e200140f7916b007e050c8b981630a2214b402f916d077a10942c981890686122c00986ea80bf0f8c63d403f81a243aa01dd3e322dd0046375826b035d00168b880050022017c8b94005807e45ac008917322e200ec1d990eb000a0f8c09a916d20c6122c212818900261d9c3ae4013a6564cfc1cd801302450016875803b07663c1c00280a101ca3f2a002d0eb002200140a840e58e3a1a9c05ac6f107d500160b18f07016a45d4008917322e200ec1d990b9030e23c437786ed272e4cbc41d800502ba132c95083ee816b00448b99171007602d40b180e520c604d478390eb07660c7c0d440e5816a058c8b8801122e600ec1d981970912039478380f1267e048c8758005053d039605a816322e200fc8b5803b07660f8c8b680e521d502d605a90ea81e30ecc06d84270a261a2a05ad171002200fc8b5803b016a418c1d9815107c645b421888da816b45c400891730a2600ec1d98135013b3c1c03ac7cf031a037c3b5876d0d624e5c378871d00ea0cfc7e5826b22524dec8b2403f802245cc8b8809d22ea43ac05a9063026a3c1c01f82ba816b037c85c80f1007e2b8204ed0eb06d6004401d809d20c604d41f8409da2e2027406c40a1800632ea04ec18922e200448b9816311e2076485c4011a2e200ec1d980030936050c09c90eb1e0e418c02e811722da0f848b59177231a008c35493970e3e02748ba90b9010600448b2881b082a1f347e59169009a02844019178813b463435386f101be145c1a1803f82c60362008d18d0d461a8499f8023007e45b40c4805d01be000c6f78ded1be237cc04180f10d661bdc320809d00220a9c8ba8429084645e48b788031a420d848b4829d016a1a140d88037022a036205ac34f06a21fda04ed18d0d424cfc37b86ab0ede00fc00180b5013a45a4343851722ea059e21e895c813b000c18687b512fa058c0b38fcb046a027208bd0eb0272418c0c481431e0e01748b880df00760ecc6f6842503461244247917522ee008c85c808301aa1b6c9b6802922ca045c7e58167082e294420586de8053000c014825722f2200c8b44117994644a206acf07272e0352072c0df0a2e10c4375834281b3000c07240d58e3a01d47e5881b1946207201dc03b0006035465d844d22d500ee01d80d522d645c42c880031be605d40bb824b165900ee06c803b099103668b9803b179603548b5800301b245c415c840722de10e4793850c81b345d4324917301aa45ac00190eb0a2a0cc4361916d075a0ebc32c80210192191403e8c9481ab000c02a80d522da045c8b981fb22ea121c06c41fb822e00ec8b98bcb01aa45b48b883bd17b616b410d845c822f050c783803b21d604e483184c901aa45b41c19171034612448ba85d12826110480e8f2481b32f6c1e280d881ab00ec02a8b32807707ec06a81510076000c15c40d583f645cc8b880d507ae04d478340d583f645cc8b8803b01aa45b418591750a261b0408b430b98f639549504117a2de45d438d852117b903560fd917322e20ef401d90eb0a322fa202fc51921d500ee08b83b303f645cc8b88463000600ec8b683e907de10946ab81351f9643ac83180d50a3212c43c1892e8077045c0fd803b07e239543fd92ab123d00ee08b917703f645c4001847508f6355c1f18fcb007621f432e403b9e0e00ec011805f22e637bc6f986f308ba1d5c8ba41fb88f245ac8b88003022e039665d859081b301f4783409988160d6c8b74003a2e203648b6842507fe3f2c0fd917308923c1c87580e522ca026427e80bf061620ec001834922d2085444980388693017406e83fa861745c406c916d084a07ec8b984491e0e43ac355876f126103661a4916b08923c1c1ff8fcb01ca459404c84fd06b2320c2b4917710360364354875306150d260fd844907fe3f2c8b8836b0692101c8b783f10d810ffe1ff8098889345c40718fcb089210ca304c76f0eb916b62458593826a418a226c1ef1f9510ce20a916a83f702640fd8fcb07ff45c4205916f082a20948b543eb8d9242e20fdc4fd01c6039478391650d6a45c404c81fb22da038c87580e522ca109427e80cd017e1aa4355871f0ede1134288881b0f9a00e48b4434981c60dac07284fd07d6206c52d41fb813213f48b88d9322d645dc0fd8fcb01c60394783881b22ca350435484070ea645bc43e8569061700742d641fb8132364c8b581ef882a45c204cc09922e245d428b90ea813345c404c8fcb0cba45c405f841528b245aa04cc09922da45d40fd917522de021c87580e522ca018c8b884fd061607bc8ae430ba252096611c823683f745c421384fd019a113487580e31e0e45c427e80cd0ed64da435880e522ca038c7839171017e09648bc83ff069250d43dd4099a2ea164c04c916f06c207ec7e580e5061507ee8ba8593013245bc1b081fb1e0e039c185d16504b220bc8bc41fba2e2109c27e80cd19d613f438e4099a2e2109c27e86090ed64e5c04c916501ca039c2198fca813313f48b886b91f96101c8b581fb01323c1a0fdc1fb06151ae627e80e31e0e1ad606c91768c1313f48b8840b1f96039444591648b2745c48ba84270b263f2c07180e522ca182478390eb22e213f406686b180ba1dac3b393970022) (ReplayFast.packedGroup 6 0x110a0abc5e514d229cc13e8a48829b473ca4d85d1024604ac064819f033a05642e8863126c600ac11b801d1e4a17bc297853f206a0cf46c98057039a06dc4a7910b02c22cda095c2150fd1048e2e885b30bdd04862eb9412822f315c504910502ae438a08ac3b715ad03fe011887510462614293895081eb206c54340f18fba1c8c34640ef8db2146a06ec49b258a2f2a06ccbc918d6069c50440d7819202fc06187e881ab032405f80c30931034622d85fb24120f1c79f40b5860e4e3a050c53f0abe358c414409d80ae0e1c25d884680eb27a41cb89d480e3187c2ad848280c74d44922882900ae2cca02fc3f72469017600e83b0809b20f4725403f9cce00f63d6872b052617f41d3403b874e15ca017c3a503ce3aea014cc770832002e80191da800b030407f8036800743ac002902b000600a40c69171005e037c28b8fcb007645ac6ab8163035a1bbc9a7800b22da00fc068400ba2e200bc7e5803b22d6000c6ab805127020c1401e800b22de37cc1ac804d070e13bc2a9403fa2e245b402e837d077a00fa02ec00b22de0d4c9cb936922e2037c002902b09be01749568f06807b45c4005916f0302017c8b683b3005e3f2c01491710a2e0634002902b00060f8c78380d90079017e1d9802f1f9600a48b8818d001645bc0018353007645ac02f9173090e137c3aa86f101b223c202fc3b3005e3f2c01491710a2e037c0c6800307ce035437780d9035901760508028807f04f48b9403d807a20ec9cc8d4c8053002c8b78029084645c2014c02922ea01c405a917900ea45a40c5802922e645d4005916f010e0014815800300be3c1c01e80d71076017435387b50de2239c01f851922e1017e05a917900ea45a40149175000a000c04e805f01ba1ed4473819d0299017e8ba800b22de018c8b6917100be060206ec07522d200a48b98005205603740b290b881bb062c005916f010e0a9c37588f122e102d606e80b480bb017407740dd805245d406e807180e245c206ec07522d209940c5800b22de021c002902b01ba3c1c02e803d01ae03be982883a81bb00ec8b5807522d20994014917322ea017c8b6806322e2062c005916f010e000c06f8519139e03660b18d56813b037c8b84075805245cc8b8800322ea00bc7e58089100645e4038807522da002c8b7835322ee3a149b4876b0eb901d6001808902cd01c68b983b307920ef48b58c7b22d900a68ba807501b200a4017837d10823f2a014c005205645d406e8f07007a035c03886a104224cfc9cb809d001645bc03a916d0856018c043802f1f960144077906301da062409082a70052067c85c9169061e0e82077d175013a00bc7e5805100ea45b4002902b01ba3c1c01e80d700e21a849cb819d0052061c85c40298112002c8b7842b00c6021c00182a70052032c8b2844122f20b8c94e915c81bb027406c8003041d036604e83b3001645bc03a916d06a610ac0318087000a40ac00183e722e23c1c8bb80df007a01c401180d50d421b6c995933f073a0e64401916903160374471915d11ce067485c906301de05941d0897d0e8a048204ed16b0077002c01d4075801645bc6c981d080431384282400b816a43ac005916b22e2037c0108437087245b48ba80f1076a063428b81ad02c61fec04e4021a2e243ac01080052056036403a916d25561b0426583e521720e4c783407580ea3c1c63f87fb000a0714274938480eb45c4212800b22d60d2c03180d900ea13cc87580df000a40ac02183f31bda37c48c688b10d424cac108874d0c7a42e404180ef030e0594363815d07421a046cb8455050614f49614075a1d645c406f800b22d645d40c6851701e206b40b187fb1e0e0f3403a40f1801645ac01086ef272e463478380f1034a45b2078c00b22d61bbc9cb918d1e0e4da48ba80a10e990366005916b07660ed4360916c8017002c05ac02f1f95002e1ad802100a202d400584bd0715002e0018d2705a2002ca2c805100064cd421c8af7262502d60288003266a349c1ad8df3070a01ac21a4021800a00bc7e580f1008a008406c916b07c602d206cc0f5005e3f2c078804500064cd2010c02f1f9603c40228003266a00848ba917322da121c2e48005205642e4077816301b245ac8b885130256132c8bb82730732163c2968c2e81e30084078917480430454010948a822b20948b5802f1f96000c99a80f582c643ac002902b22e642e40778187053645c2078d173000a40ac783803d0eae45c2072c05707de0e1205ac35b09264aaa017d171086645c432e80b501ea00bc8b9917121d614640728f0707c61b0205ac02f22e645c48b690eb0a321d7405a876c805f45c4219802f00060f9c107402fa2e200148158f07082a45ac078871d0d421aac20582110ede45bc08a9175131e42e4265802f21d504563e790ea81e345c41be80f50cb903660ee9315138d034683180ed0ebd02862438491096645ca04cce4b0d7e5272026c40b070a01447e5403f800a40ac0ce906321d642e40b28342807715748b84005a2e200ec8b6800522e600fc0018425077a01343b58767272e32ec7e5871d1e0e04d483190eb09160624009404d807645b400291730eba43aa01dd171009a3f2c205803a809b000c01f8cba800b00148b8804d22d611e4026916b007e000c6ab902501323f2a002c4c30009013606c803f9be6)) (q (ReplayFast.packedGroup 6 0x2f3c00e8ab5059e36ca0afc2810fde4c8a0aec533273e166c9ad415b820e056614b81bf04a61ca20abc7a50c01053697384bf0ba2022c2638a5b0b5e05342e8855f0c26195c0a38094829b0dac24d8a4314d228c4712883282971984169413990c24c8a096c6390c9d04ae2cc858082530a2c25441238c660e8a090c6330581043e2e7841e80670c9433280330b7903fe2e3805f8c4e0ea2005c1eb0baa017c005903528fe20a41ac86a480bf2e6458b92db0c86084c6328b670db21c84396828514f9002e63285d503d62c5c23080ff00be048c607800b0c7a18fc5aa400b9732043c2ea8461165e002c16881f702520c94090812b025a29b42d08562824314c42af901b06d61cbc36c8121050a1ca424d89c514d904b60958a6d0b4204b2095c45103e21c8436c41299732043c45b88bb14762d5447085a1093e490c8c592412036077c09f8147028a1ec44658ec30a96444c5b1810704aa0f7a091cb17165e2e6402f81eb00160b7425f92c5064a18d436c87210e5a2d9c090c2ab050a04a453640ff9732017c58b80ff021f2cfc5298be3050a406c39740ff83d6002c07f805f00ce03440a3820f041903fe0cf832280bf07ac2ea805f273a23f40e58541060e084c08b82fd00f1037644e941280bf07ac58b800b05ba0dac2ea80dd06ce389c607849b1f82017c3bd872b2905037610982fd06d60c1c2ea81cb022e064403c827f0c2e0ddc1bc8c0f01ba3f04281805f8426078c4198c4b0836278a005c2d103ee1754001811b01fe196c32b86170c2652742af810f00be002c1098191022f08cc2f7405f864a4e842f1805e8017002c632410f87c216ba07fcb0b16c903f62ea85ee81cb17440874051977a014437e40db86de172c2d393b9273d0286361808b8ba240d441483e106b21a94922407588ae0d72003c00709ca174403a87890abd01d603a85d1000e139437d835d0af501d600384570a3e05ec00340739316046a036c1070529017e0de85e880a712440b5404f86da2f6a003c0a101fa001c30884b90ba2184c2af947302220dac2b086350c6214440e6838d009e126c00e8bcf00a6117c59289ef1f82300a029c49b003a19443ee877303c650e42e386d6809f18c400386110ba2184c2b080fd097202842af9473022207341c6804f00e6131416e861706ba3a2c1c2835906d638a424d8c77164e017c7e08c20809f001c309804e801317443099440800f02842e880fd0972001c2af811128e601cc07e80a10ba2001c2af856100a6002499d8127097204441c283591c520d7426280e500da01d41fc86830a1214a400e8571189d01d63188625055e0b72004c0fd097202842e880070abe014c08883850ac251cc714815900da1314086835d0c62189413f835901ca04fc0a281cd05ba089414c82b1024e17bc8c18075003a0914113864d05420f04347800880eb2fd42f98a0880a7001c027c0fd098a028408685d10abe12e4088838506b238a407285ef057a460c5b9801d17e9001e07e84b90142174430c8543000e2ef402784ed02620732027c053009d01ce25c85d1174a2ef2029c0fd028a04e430c86310c4212e405080071a1214fc305824100a6070408d405381fa051408084b90142131424d82d700a63ef46028c1d091a0fdc8f5405381fa131463b80a115da03f425c84c5164a2c3457c8b0507ee0db41cb921c809f03f425c85d10142001c30c86310c42342429f860b0482150c2a0853106ba131424d80e5009e00dc436811b28be31dc266805315da135c1e885bf140a27c403a83f706da4872029c05317a22f7c4ea82d31689014e26b83d10b7e270c4f4836d0502155a027c53f0c160904310802300a601cc32887dd0e462024011808b009e233c14b82f710f22032029c089120e0f44411404f811221c455080fe800f048c07280fd098a150c08b85d10ace072c029853f03ea013c0908241043a056c050860b0256052c33e8341012a3c9409f84211d9e063c4eb800704de3ab40af8f9d231a036c1309304829701b4295412b8ba209042f7833b123d048e08b85d10ace072c29f84f70bdd0486050810c822f03f426280a1021a015c01580510a82028407e84b9204a14fc2628c770c160904123805f934e28144f889d500ea168402f4111a8f6158207ec06d0a590396050806d0ba218c4072856128fa186431086130096372468440e586d2028669a806da39e174409580a100da473ca4d85d10c6202f4064819f033a18140ac838d1c96179c792947f206a19ec651823305ea044433f850b0c8e14940728547051203f2088c11b05ba106480f8a0881cb0c640a540a180da473ca4d85d1025603240cf81590142047ca0940a18ba218c4a3f90350d86190c58a901d0142072c09384b705623422036c1232826085403691cf024213cc6da8803023e0444a3f9035046e0dac91b892901ca0c6458a886f06820b5416b84d5022e272c5c5831d166903966da811f2936473c10a880302b2044449485d10bde51fc81a819d0c62053429288171ad24bcc11f8d1f01c90536a3f85d10c620cf41d5814880db17442f785b30ba205342f7826725b21104015823709da4ff429284eb0cfa00748e7949b04f62004401819d246e0d040ae82d51ad235c49f0806d02ad05767fa8e170885055ea2b801d059622fc0ab82070dfe1c3c39182310db2) (q (ReplayFast.packedGroup 6 0x1de1d7928d08c202fc89c406586de0baa02dc5cd074d00962e881c68027004c587862d257e2f3c62a85c70e0d004e009806516b9004e0128c570026087c5f04025961e00745e780ff18a9004e53b801318ae16a40128c4d17f22c3a012ca770026315c2d4805b0ca21f74391802500cb4e7c58740258026315c0158a770026315c2d4805b0ca21f743918b0f0db22e5c5ae87e50f3e0ecc0128bb7021a001c4f984f91895004e0328077097e301ca5a808b0026313203bc6c300cb31440328c4d00ee2d741888c4b025630aa03bca7700ca31346288b0f0a0e1ec42da8c2a80cb314453b83b30ba24b9c0fc8b5d185616bc256405b80b6315c2538c2a80b729dc24d805b16ba01946268c2b0d8631442da87b10a0e2c3a032cc2b0946001c625405b8622312c2518c2a80272c3c53b8013161e019462b401394ee004c5f0837100b62d74a5a8c510b1a30aa02dc0db14ed004e00989f318561144403821f25b6131c6258b5d0c861274628859b1d3e0f72009cc2b020e004c02d8c4a802730ac2288bd916ba0dcc18e401185de44fa007c00f10821b045b9400fa3e602cc8ff8425220e039c8de80cd108201dc05792030a320ef452d8123026a41fc245800f0312004c0084123a20e3f7c818812312b2182435b40af816601dc8ff910701ce46f406688411fbe04f40a1907f206206240299205024602bc6a5832d065e0a6444891da8247089417493f72299014e0c4851700a502ce8ff820f23d221041c040af9082050c7ef928303b640c2056c59d145d02ae083805a810f316453c81e116bd016e02d8296810b001c1fa40818c5619aa03fc9b5012e2a2a027c405106a31da00ac04f1312005400e807f0f7a1f7c041407f815625fc4ba80150236191c00e808701020214318947f015a199c143807f0b0e46b412c8fec815b005400e8087010a4cb41fe91ac80ff19942e8853f022240d4a3f8631002a046c323801d00fe021c042828706be03ac24281b9235902ae04380850a72171c2e0404f802a00740278988814f001c278402586361e1c17d80251c21020e02e8650809f49747278e18802b020c00a887b02e2229c0278859010202149cf872703ae2012041c04f010621440bf804f0106029c4328d8b0dca1dd44c880ab10aa240442d90e110bd02ae027808302fe029c4328d8b0ec61b92053c083009e264405380af015602b400388690622131442a86c3050220ac4bf939f0b36078431f85330e4e1c843cb87010f521cb47338555040a15f4156866907761b3c24783dc81072134136817102fe020c040808504561c543738d8b114236f405988bb125222b2059c2810102021413680b2809f013c0918083010e02044aa882702de24ac6bd87910dd2068a0b7c16f125225920b7c123104e00540278083010e02044aa88f3034e05bc22a8944809f228402788e505fa0054479817f032e25946c581a50dca24ac3ba81071cc625120cbc04f11ca0bf44c8888903aa065a0d2c1d5206505fe0918826809f048c027882682e34b9c4c8404f932205c402789651ca604040bf404f81060204495804f0e761b9c0d1cdbd114105c60b88d8b0dc64e2402741719322048c00a80830102203c43d8d850e761b9c6de8171243e23a20cbc4e51659048e09189908323068416641239852048c13488e50106021487188a082ff068c450412391120c142e985b7014636bc041808712aa24ac3158d7b258e065c3f6404f9b0a228200ac04f002a026e26292ae802b013c0d481d51306013c70c87c30f821cf40d288730322005446f89230cce048a00ac0151042020c04086e71b7a226a00ac1ad002a013c27685d304ee517404d935f02fe17aa0d6c8731306013c0d281a9800e25b20d2c081010a3864702822e802b226c30281a511be00541338081010a21cc059827f017506960e18d848323361444d404f83222594027899083471ce46c2404f92aa4abc25f84c70936020c04381a3121e013c88c41a389ea115416d92af098e12fc0d1878b0efe126c80e897f25c6242a0d1c083010e35ec931890e8323020c04089910c5e4abc0c88b17098e12fc49988ff181e075416188191b7a4b2c9594191832218bc0d181d50586209a0d1c2fb03aa40cc450892b255e126c0418081020e36f4372877508e2398c263804e8323064447292af0106020445088271b0a1cec37384bf1b7a24aa0cbc5c713110646317830303aa0f0a0c7c6670c6d031e0638d64831b171c993418b83ca31120c3c45507b9060628a857882f70ce49cf4175875a4bd49be416b8f6e4bd41b2416798822dc460d8bf108a2127c8e541659406041c60d40f395a6041c4df405d81e6017400e80071886527c61e405d82ca126c0b38639003a01742fe8bcf1b72507c89641678b8e03cc2e5800718e105960b384a1145a05942e5805c82cb059c2508a2d02ca304c2e3805c82cf310c0b2801d117e0b2460085c50aa2119c25a4165800e03ce0798031803a00c4080854f02ce2c940b28101003a12d449e85cb068e30e20b3c65f0062040400e81650b8e017c5834165894a18e42ec8b16806300c40b28b170936386c121801d02ce017a018c165162e126c70d8243003a017c058803082cb12bc2528bdb069a129424d8e1b048600740b5816500bd05ae592949f1601059e2e5825a82cb171c2e58c3882c3) (ReplayFast.packedGroup 6 0xb1c1aa85f8802b006c97385d50ac200c400a804d1c9608f4631404d92120ddc36185d502220b4494a8f24802b1b0c00a4031a5ce131c0458015813207ac19285d50ac200942f780150d3e0342005c01b000e4b9c00540198036189c08d80830fbe0064383805315b50066324804f000e006c014801d0c4e013400c80312866017c4678da280bf020c07887dc809f04ac00d8b2701d22e82026d4b901061f74391873f0a361b641bf8296805300a40e581eb00360b7408d800505a2001c192841923b2476c202802301520ff42714041885e4924271402983d6006c16e811b05a251fc83381f70a82000c63b8325083200a48ed889d0ade4772002c01b05a2017c06480c1009e013400385d50a0a1994020944d000a072c79286310a7e190c07540418036017c06485d500ce046c0208f2480cf001c282805f018206440f5801b05a2067c02685d50c62019c29f811101d6191c20c82dd01b243fa033c05f0baa0324792405f800e175406b850c800b067405e82d10baa419c2b387330a8219c46ab81770009013e0f580070baa013ca3f8f25019203542bb404f8baa2202026c04d0baa18840928560809b001c3e580070a0a019c2ea86210ac2044448486170c3a006c026804f041e017c0dd8c7b118e396462382bd0121017e0038151029211e406d80a30991013e31085d5102203dc07d85b8809b185c0f5804d25b60c5416e404d8c42242430b801b041e013416c92c5097e0332026c5d50c4204440f5800703220b7415988c7188e033a00dc00700361f2c027805f0c420a3c408804c80bf0bf4168800706c610f422086e103e9013e00382fd0036013c03985d51e4a030c02f407391b2163c220836280bf006c00380670baa3c9406487e8809f0bf400385d5087a14341b180c10c2e188414788111212049c2d7401b85fa07ac00385d500e61584484801b009a013c09386170c86191c02f8359289217b411992a280bf0b74001811b037a017c54381fd237246dc87b83bf17cd017e00780f4809f01cc2ea856105fa013c08b82f4809f07ac02793a10569013e039828705ee175408b8560809b0b440fa82d103e61754088890905a206d4152401b80e624241bb85d50222158458182fd05a207ac027869d00361a44162804d05520ca200dc01b00e6001c9bf805e803701cc2ea856105fa24241bb811103d6006c45a8811254608e4631404f80e624241bb85d50222158417e81eb009e006c45a81172545013e039890906ee4dfc2ea811116060bf416881eb000e01e407e93a1016e0ca406082c5116a029c02740fd80e601e419082870baa158417e81eb0bba03f203cc90906ee1754088856105fa01e411980fc81ff08840a68123024204c407f895b1339009e0138b2080e71884039938a82630534525412d800e0e7c278407383d604b49d0861f16064b9c09884e300e504c617e86212956187c0868129102101ce3188f0f05fa1884a55800700e60d1c27840738c6204b40f593a125ce3c3c003807301261322039c1eb000e18c478793a10a8218842ea80730bd2037c0a9828d09e101ce29f81eb000e4e8497385410c420bf42ea85ef01be054c1dc828d25460d545e5811722b1013e2f194ab017a0c8403981f7009d04b629f85d51e4904ae2e38c7881e3189ca5c93c51649033e264884481232f2c5ed8bf501e24ec203bcba71aad017e31884f11e1d015e9cf8e8127b9014e006805e805b035415a402782ca059a00ac09506d6174406f80d1000e0054934820105fe106c951854504fe185c962849b01fe048c268863f0e3214e45424015812a015c5d685d101be03440fc800702c6005416382ff08364a8c0138617039a4b141128b4702aa07841aa8fcd0f923c4200ac5d101be16841fc812b0b4202542ad8bad0ba2037c068807703f2001c0b184ef09d2024428282bd005a1edc1738d23033204fc0a282251d9e0adc235805304c2078412285170029014e7898fcf231641ac8c880cf00a502562e880df01a201dc2af86190c4204ac33e82f1012a0b1a068c077025a034452d412d80ee07e4003812d09d214142fc80d106a904b6200812b8ba204c427b40a785fa199c05391aa8247053451c4121829a289207fc14d14b9037e35f846d0acd010607f80190082020c3ee87230db2205200cc0df0b62010404187dd0e4614fc01586d9024218c432381c908b20064337944f0c490486006887f11ba017422f4019805607242ea804101061f74391800d08b2006402e9035188e3a8423c886d087503fe32480df0219006629f86310c8e0064312862304fe3ecc24140df8a7e03fc484836b008200ac0e480df072a020c3ee8723052609fc30185fd0db218c43238773001a189c39f805d08d2098c28e81b5000e03ac60785970356102409640ff81fe010404187dd0e460a4c2fb86030bfa1dcc02e903506d613644fe40ff81061f743918041052e040493786790be9010629f80ff26fe14fc07f802b0c8e003400385d1206a2c5c27d8c470222049c090804128d214141fc9259240a0ac409940ff81061f7c31380ff0b8636e438340ff81061f743b98b07117e2bec419836b26a1037e0e5802a802b037c00a4083801a020a02fc05f0be217f49c140db8c6215fa066d2b128e60a4200ac015139d005e00a80168167005434040af802a1a2201cd3a10071)))) (q (q (ReplayFast.packedGroup 6 0x245404189801604ac23f417f82fe00ac0b58a3c82ff28fc0b38b6882ef03c427a80f280530ed40144175888a00a20b9c3bd005105c61e6802882df0f64014416b8b4200a20b3c5a70051058e1e5802882c30f4c0144155872e00a20a9c4a300510546265850e8293132c9c2413f8996100a009c4dd002504de2708012825f13a4009412b89ce004a072c4e50025037e3328012819718fc96640b580120392048c5c70059023e05a93f2810b29a45218091146101d60028533082101ae1f4820d005100ee0b5802880730a0c14080de803b007401d81eb006203da00ec1eb05fa01ac01d801d195e4a8c01c86231606138a00ec2fd00d6006c00e802d0cbe001429a92a302560a1c077813f07220372035c01b003a04bc133802d060e07ac32f91ef0d3203da034c209113100ee09b85d305fa01d4009866700d201ac00381eb00760324190819b033e0b7429680850196023c27f860d062e0522065cd35025902162e982fd00ea4e1201dc27903d60ca40da80cb0ba60bf403a8013000e001401d8007000a179c2f0813080771984042803a825f0824016801b000a14d42e291ef27f204ba018c02d009e00142e291ef0cbe1c1c0948031022e2c5c0a8845709ce3d4a018c04f23de00b432f80050b8a053419687130f2e04a429a8153005200c425194a4825313cc466812882a700b402791ef000a171432f87130f2e12f40a99423005900c65da8117011200c47cf4153825203cc0a8c013005a197c3a0878f1b190536016804f000a171410080dd028b03a407a40a9834e02a2002c00518e5013e002804e810b0014042407f800a01fa08ac005022902b600280ac827f00140c54035800a00d206cc00501b104d60028c768267001452c4131800a167a096c005089d04ae00282d6825300142024125800a0652091c00511090486002948c823f0014a29411d800a264a08dc0051319045e0028c32822700145824111800a269a07fc00515f103f60028a8681f7001456540f7800a2f2207ac005174103ce0028c4481e3001463540ef800a2dda075c0051841037e0028b3481bb001459340db800a272a06bc005141103560028a1a81a300144da40cf800a28ba044c00513d1020e00289c2805b001463c402b8b3200a200ec00507e90066002800706e631ca005c4570025001600e802d000a002c08d80830fba1c8c00c808880170014016802b003a006c005947714c64fc408385228017046c00e801b005a020c015887128f20d1c01485830016298c3f2879f02c20cca002c02b003a001400d8268800b0074324802d0236020c3ee8723000a034418280cf01de1472068c87101ca51e2002c02d0236020c3ee8723000a022612686d928ed001600e802b005a0014324810d0236020c3ee87730e462044a5884ab0bbe04a2002c4630236020c3ee87730e4602240c688710bbe00146fe94b100262a2442b40cfa6160392016c02d023501761b280288057001c00e400b803a00ac00580192346115c0d0943f06f210ea005c01d001600aa00ec11d163e007402e811d187a18e432587dd044631c2066cc7115862e6c5e0822d163d031e26d80128187235c00940c18b960cd205ed117248d02de26092ae8157127c01440a98146064c0b940a7889600a2051c229228232d437240a19206004a04ac453057d02464d4831d08a229ca047d1e723c2133c866408b86de00a203ccb1518810006000825e80eb0004151407380020e32035c00114d5019e0008dd280c700049b1405fa1ce427426790e480a70c04014405186de10b4014404d8b9a249a020c371005100ce0008f0e8063069c3e883d525ad00060008986801b03cc5a54001800218cc00686310706073c018808f071100c6006802900663a5c685884118fa33143f98030806700340148ce31baa2104568400d80820ecc33a86770ce6046c14c800d1c9a00cc0a38145027e33146d880c707d9010633a86fb008201343178633188a2c9c61080ab18d501363178a08808318c43178001039e19d437d82690cda44146dd403380ba007474e4031879a39ba014c02900620b640188e59005100c6014800917de2fcc2e28aef168e0a043ac8de680532fd401486270eb200c41ed808280632fd400e8759168e18ec089402997ea00c45f786270eb200a404187dd0e461cfc2e3801b164a1b645c0403197ea046c04187dd0a92189c3ac87d6805b020c3ee86270e7e19a432f80531649003e0a3800e804b0e84269401587ba19a40ae401180223f0a005d2f304e1002600a92c90016524c16d80090cad005697385d10142392c27b800b8036005430c8025005a002c2ea856705a20c14035805080170054309802d000a175472580df004a0b4429f81f5258a002c0f584bf1c96099c97380fe805b005430992da804b005429f85410ab6009406e9124804b00540168e4b0ab60094a09853f03d6047c19392e7012900b600a86190c2600b4725823b1c7a4b1400384bf09e100b600a85d50c3e001402040158baa158444092e7002a00c40f585d5121200b496d83770c2a0014217402d80ea38a40318e4b005a138a00ac031002a001c27885d503d60054973804d003600cc596404da5b604b42b640318baa00c42b685ba806324241cf80990baa40cc00d82d103d6001c23b847b0d864b140ba81f50a0a191419287b714b6) (q (ReplayFast.packedGroup 6 0x4074515802b03d1011e017806504b900c680e8004805f4b240024021804205bc0b18f4a80433d8c0b0922680270eb40294011800a04ac275809f258a191432186170c2a196c277867d0cf24abc00480130042011c09d80b90bde004413a92a3064a00c401788c900721a7a009c0050cf24abc009804700f61cc2023c00500264b1432186790bce0fbc21f85aa8073181c2cd92688027001496286430cf2118400986790d2a01aa01bc661176a2ee459d8187177500b68a8915902e6455200dc6c30009004600286c30cf2008403b867d0cf20944010801108da004a008c0050cfa19e4480801100421b0c124824f025613ac04f847b255e0dd401693a10bce04fc44e83ef027600e401b8219003600c201cc00507de04ec66592c4805b0014361802c80630014957821306ae30d2016c6791e49008e32d800480430014240865b258a190c2c58019828200ea008c5850032120402380108037017c0c080bd22b2133c85a40198096004e00292c50c8600ea008c05500b9001e0048005800e013c0024007802203dc00280070032006c095800b00420294008801301ba047c07d80f301e2036406b862d02a6029c04b8cdf1b05004e00c800526fe1504009402180360064095800b011a02d4002401b823e006c07d8661000a0064003817701a200840898117011218b405481a70fa2040496b849b0162029a010c455000a001c0bb80dd0c5a041200dc005003203d4003811d01e603740bb80b508aa18b40c280d6800b0144078803901ae004400285cb003203cc0318629004203ec00d812501ea1fb496394670256002c01184bd08f9008e00c8011004203ec00d80f50072035c02880f101e6001431485cb024a1fb496394670e821b9c06c8063004605b408084bd0311008e01880050b9600e406b805101e20044314802101f6006c09287410eca03d400c80f30fda4b1ca33812b00160dac01180d90fe205a4170928f01b9008e034841c804300e4008805101b2035c11280970042089401c801100a2036407880d7000a172c08d80310c521d043f886e70eca008c6c4810f088e00b2028c063085a006201cc0ff01ea00142e580e901b900c600880f6805b18a43898797233e03144ab84731276038429b82168047035c07d8097002203dc00286290032014406c802112ae09b407e402180321984095800b014a337a008c019125200640f580230062073c008803905f600b4094806d00de027c095800b004101be2d1808080db4f8c2ca818300dd00e6008803123de024c09280dd00723bca008c03103d601d4011809300da191c0088267068a00b409291ef12ae49cc10580da8023008c018801903d6073c03a807100da191c25e82d505f20044709930e80eb00c4002802d01a2024c03680dd01ea1b64141820b0e4e20c404787af081e2482038c03100c7001407e816701160442018c0230ba200640f592c10b62043481a90cb0a7e02646238063012601b407e82ed024e179c30a85e128b202440bb809f00e201d4710807f04ce00c2049c1eb023d02460958136804707ac01140758b4a00b2011c075003217440318023003217446238007002601c6016813f02ee027c1fb92508047001c09a8019004602d404880ad28fa23f430f807101261202056c01906d60dec0b580ce8123006401180b50ba2311c003811901f2150c0b59489019d020600580c680eb07ac09a8005024604840988074802704ac005801280db07ac07d401981ba0204036801901d6024481c86630e821de40798833093a03c2036c06d021602b407a406d80320244075806d01ad020607580dd000e006404880ef0e5602dc331808081df1b640038019012202de07a806d01fe035a00cc0dd0032042c0568091028902b617f80b680330244075801901e20374056860f0bfa03cc06b849d128d006600c80ea816f199c71e80fe811f0c4c36c4083801604ac25e847d06ea004a034c3f3026d00c63168957120a020a00ec38f1881004e09b948b0025006e00e803301ee00c400d403381ca00ca00dc0f100d202dc00d8005005a171409080ef01b901a607b80b701ae006c002802d0b8a0484314808e803b00b400e801b000a0bf403482f481df02b4a4380ee815b02b40754111800a154401640638cc204940958062819f04cc06740ab81561a6a085c091025e198427790390fda4b1c0888115021600b208ac4ef01d504462768177025d041693f802c81ff03fc068408d811a04da07fc005005a501c38180ea81ab52640a840d184d202de3338073016e04bc00d800505fe007417a82f30412188c016813707e63eda05bc02d003600140a6862901d6114c0bb927e815b037408380d6806b24a405680b701d624a406a80ad016e03fca00811503d600d408280d1273e4afc2e7862b0df615ac0724105820a02b207fc0ad01fe041605b810701b903fe49480d5015a02dc0f5803501a252cc06d40b381661ab2056c92901aa026c0568511000e07ac0028035039e17340b3817b070604b48a78559228e1eac3d682d50eca1cac08a939f01a203fc03f8105021e3f140ba888310823be2056c0ad022105ee24d8007013607ac0e780d5125200d40028383025a451c0bd82d5022905ee2e6817b0ab203fc3298112829310e40a440d586060404276817c818f04ac06340cf81aa033c3ca81108317) (ReplayFast.packedGroup 6 0x2ec0424023803e00042cd802e80430024280401f8002007c0038b1e803f000c00f85490046073c0108a8d16421734299859b1bc21042011c0210ba6009c044807100f6179c2968617011e125403a84410046011405280631f3a26da013c00300422c5c01a805703f22bec56c8b071642078424e859b2329008603580790006007e0b38b2500ca1542004c0df0011006600180428023000c6208165215d002e010922d24ae05c47b54003808e002c001802d003e028a001c0190016000c034801100de11f4036861706ea16ac1f780c9113a346c03b4019805a00ea005c615005a01ba001c03500060064288800b013e020a005c00300d2004402a808b0032019c014800b031211f4080836b004e0214040806300561532014c66100060154045801900ce009c04880850102115431e85cb00c600ac0288574804f01a44644003805a0044037861500d6000c23f4019803224a461a40238036007c24a401992522c5c4948b990cc62cbc02680c308aa013c5b3808b00aa1ecc62f886718c9000e00c8002803f05040014013828e000a007c04108c9000e01a8002801b00e461e4009825e0232002c5cd0611000e018802300ae00040018007000a15940118007012e004a002c00303f22072001c023005a001400680570286001c1c18009001e2c5c607801f017e039c03f81f9075e00a40018093010e02841b9809d006d007e011802d000a015c0038383001e303c18c807d003e07dc001906d010d003e0538008801b008c0168007000a00c4056800d0002003c0138043802a277a013c0230936009c1408043215e012c0554043988205ac02e8c3c804f2c5c5908b07163e078431f81551cc60cac2ff400f82fe02a2006c0ad006207e400080030046009c021800d02fe010400791e91c5a2072013c1e1004d02b602b802281572d7c96a8c2c8153010c56c805d16d900a68e8802923a5029617e80d50065028e008847e808b038c0228807266902768e891b5065e4402031c7d900c500e627a804e805700ac01c4037805600da04dc02b01990266015818e800b39d40024097813a0012049c02b04250246015880a811f30a4002408d9c620012045c39f000902265ec8004810b00ac303408180561a7a03fc02b0d2d01ee382800480f34b6c002407780562eaa03ac02b112101c6260800480df4b14002406d8c8a0012035c643000901a625d800480cf00ac192406380562b8a030c02b17810166388800480af131c00240558da20012029c0790009012600a89da808700544dd4009800a502c02a80032292002405f83191e6200040ff91fe80130014004800500aa000c0309149004612fc7168565039e478c94d822523da014c1a5813d02862104024907b205e3f6c88181d301da010c4ac81b1016501560029149203a4ad2026c09f0256002c003802d0312020c23e9427012100b625f80048003015c02a8001135200b4134814e805b001400089a900c629a4016800b23f100b600280011352018c53491f90c2a00140318a690caa00140318a69097e29cc02b8a7d09ea027c02a8a1d1462054c90082d914860a04026818a8003001402a806314d229cc02b8a7d097e004402c8101031211fc04f84f50c2a186c31180090d864b6c0e78001005901660158a4f00ae29f45188055143a069c0518e7b05bd0156002806314d201544d485b70c3647e202ac02b000a2a140048a810b8a174c02c806314d229cc518862d00ae29f4527805527e6019c480926880c729cc02b8a7d08a21274003805928362a0202bc059000e2a0402b8807000e2a0402b80630e0629a2031c005000e2a040458a31150a14d41888a43050229cc32080aa80bf13140024057800a24a45348373098a4b8404240558256004424d8496809f00140048c5f009e059c53e404f800a002462f808b000a013c61a8b170012317c25f89010d8629f45b38c6502ae1ecc0aa81e10f6217fa027c005162e002462f8c0f008203043d587ad0ef21cac9cf829316ce180c32282d9216211a2023c69300090056002803516a22bec00a8a690012305c0b38faf183d0056015800515f600d45a88bb1002a303c0d384c714d200ac0028bb100ae2ab428387470f620cdc13380090d86174c60b8c1b08de17a200aca69000a00ac01a8b5118022ec457d8047102600246558c171836057400a81b30b86115455680e500cd011e0028b510fa6032c6558c1a807f32ac0024035a5ce0012017c5cb007d00ae00282db009e29cc027802f14d2001401a804f2926011c015800900a900ae031804f008e00ac3bd872b286226a201ac00500c6013c017809b00564abc24d803500bd018e0278a4311ee001202ac00500564abc24d805480bf4b54607404f800a0024002809b292600c4023802b005e013c47b805f02d605fc62089fb18221abc62c404f809e07ac0e7404f800a524c031802f009d018e00294930115017e0f581cf229901760208158806b00d4023802b005e07b202ac83321c201044d1405185060a0459b404b80825022023c005008e23dc0f58009203a07e40e7804b103a00bc172804f8706451a025c005008e4abc420814302f1011ea49800480570014a498005001200ac0178afb008e00bc1c18b1f000a0b6c71c92af0936059c2e5858880570014023802f05b64abc24d8a25144628a441987770f2e))) (q (ReplayFast.packedGroup 4 0x2e01f80188007006400d805f001e002400c80170036000c009809f001a002a00bc0170032006c24d800f0046002422980212835008e00c801b0936003c010801f0002059c02d949f1591008633080212971005e00f80170002008c0b385c5007a497200cc015004a007c00a803518da2dc4000939f02ce1c9c3cb80c0801f003c00c400380060e0a012c0031835008e0018c1e802f000c60b400f801e007c00b8000801f000c024803514022db40078015003e0a0418e80d308a2126c00d8c40802f01040b3815b293e281a00ac007002a008c0304015800e005c01a8015004e008c500935f001201cc0a48098802f00540118a010046317c0018023182e005c24e8c3c802f000c0118c17006a007c00080270c5a00244b88b6d0cc204e414081090206005c014940d0129005e0f0863f08a6198423487190ee21dcc29d853d258e1cb43cd80af002e3ec436d87eb09ea0092014c413081a37ec61e40158006005400f81070002009c0118007006a2db431f81e102be02140148c5f0066052c29c8c708053000c00a8007020e42bc61e40278002008c0038ac30046009c003801f006a00a45b6826d000e4e7c3938a0103ae0f3a014c023000e0182013c0350002008c00f8007158601845b6939f03c2080c390816b0e5a01e40658617060e) (q (ReplayFast.packedGroup 2 0xdcc18e88071405000e00480030002001c00a805918d9000e0008015000600d402b801b16e1000e0008059002a0014315801f00060042004c0050936127400d801518810016000801500b20092001c02500062b141b980048007144401280090cc200742e580948003001c00780170006002c134809b0001) (ReplayFast.packedGroup 0 0x100b200540038003000200946368c65003e02240298b7108a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37316 : (runProg 6 (evenMask 217) (s37316,get4 s37316 0) p37316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h28 h30 h38 h46 h63 h64 h76 h77 h80 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3966,(R (R Z7054 u18 18) u77 77),(R u1 Z3 1)⟩,⟨Z989,(R (R Z5046 u63 63) u127 127),(R Z7763 u28 28),Z989⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2946 57),Z6436,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),Z7258,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5930,Z2186,Z2186⟩,⟨Z3317,Z6652,Z3317,Z3317⟩⟩,⟨⟨Z440,Z4492,(R (R Z7445 u28 28) u80 80),Z440⟩,⟨(R u126 Z1541 126),(R (R Z5384 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,(R Z6084 u104 104),Z2429,Z2429⟩,⟨Z3512,(R Z6803 u18 18),Z3512,Z3512⟩⟩,⟨⟨(R Z703 u77 77),(R (R Z4708 u63 63) u127 127),(R Z7603 u116 116),(R Z703 u77 77)⟩,⟨Z1758,(R Z5528 u117 117),Z1758,Z1758⟩,⟨Z2652,(R Z6268 u77 77),Z2652,Z2652⟩,⟨Z3722,Z6894,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4115,(R Z7074 u80 80),(R u65 Z23 65)⟩,⟨(R Z1074 u117 117),(R (R Z5076 u84 84) u90 90),Z7799,(R Z1074 u117 117)⟩,⟨Z1977,(R (R Z5788 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2962 121),(R Z6488 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7295 u77 77) u80 80),(R Z296 u102 102)⟩,⟨Z1358,(R (R Z5257 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2245,Z5982,Z2245,Z2245⟩,⟨Z3351,(R Z6696 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z514 u12 12),(R Z4576 u117 117),(R (R Z7484 u80 80) u116 116),(R Z514 u12 12)⟩,⟨Z1591,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1591,Z1591⟩,⟨(R Z2479 u64 64),Z6124,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,(R Z6829 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z754 u77 77) u80 80),(R Z4914 u84 84),(R (R Z7650 u28 28) u116 116),(R (R Z754 u77 77) u80 80)⟩,⟨Z1791,(R (R Z5586 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2676,(R Z6322 u80 80),Z2676,Z2676⟩,⟨Z3763,(R Z6925 u77 77),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4167 u84 84),(R Z7163 u104 104),(R u1 Z40 1)⟩,⟨Z1116,(R (R Z5098 u84 84) u117 117),(R Z7828 u116 116),Z1116⟩,⟨(R u71 Z2023 71),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z6548 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R Z7329 u77 77),(R u71 Z324 71)⟩,⟨Z1378,Z5301,Z1378,Z1378⟩,⟨Z2285,Z6018,Z2285,Z2285⟩,⟨Z3388,Z6741,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z586 76),(R Z4616 u107 107),(R Z7516 u18 18),(R u76 Z586 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5448,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6176 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6853,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z4962 u117 117),(R Z7703 u116 116),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5642 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2744,(R (R Z6362 u18 18) u28 28),Z2744,Z2744⟩,⟨Z3808,(R Z6947 u18 18),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4223,(R Z7203 u18 18),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R Z5843 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6602,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4416,(R (R Z7399 u18 18) u80 80),(R u7 Z344 7)⟩,⟨Z1459,(R (R Z5348 u90 90) u117 117),Z1459,Z1459⟩,⟨(R Z2346 u77 77),(R Z6044 u80 80),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3449,(R Z6773 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z625,Z4666,Z7572,Z625⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6222,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3670,(R Z6874 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z926,(R Z5021 u107 107),(R Z7742 u28 28),Z926⟩,⟨Z1846,(R (R Z5686 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u120 Z2857 120),(R (R Z6395 u18 18) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3861,(R Z7004 u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4060 u90 90),(R Z7059 u77 77),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5056 u63 63) u127 127),(R Z7777 u104 104),Z1023⟩,⟨(R u38 Z1927 38),Z5768,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2950 121),Z6448,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4283 u90 90),(R Z7273 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5204 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z5958,Z2196,Z2196⟩,⟨Z3321,Z6660,Z3321,Z3321⟩⟩,⟨⟨Z460,(R (R Z4510 u63 63) u127 127),(R (R Z7456 u80 80) u104 104),Z460⟩,⟨Z1554,(R Z5391 u90 90),Z1554,Z1554⟩,⟨(R (R Z2450 u107 107) u127 127),Z6092,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3522,Z6809,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7615,(R u7 Z710 7)⟩,⟨Z1762,(R Z5547 u117 117),Z1762,Z1762⟩,⟨Z2658,(R Z6284 u77 77),Z2658,Z2658⟩,⟨Z3735,Z6898,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4120 u63 63) u127 127),(R Z7078 u80 80),(R u65 Z27 65)⟩,⟨Z1092,(R (R Z5082 u84 84) u90 90),(R (R Z7810 u104 104) u116 116),Z1092⟩,⟨(R u7 Z1987 7),(R Z5794 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6512,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,(R (R Z7300 u77 77) u80 80),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R Z5273 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,(R Z5992 u28 28),Z2253,Z2253⟩,⟨Z3357,Z6714,Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4586 u63 63) u127 127),(R (R Z7491 u18 18) u28 28),Z519⟩,⟨(R (R Z1604 u87 87) u127 127),Z5419,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6136,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3569,(R Z6839 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z778,(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7673 u104 104),Z778⟩,⟨(R Z1813 u107 107),(R (R Z5597 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2686,(R (R Z6332 u80 80) u104 104),Z2686,Z2686⟩,⟨Z3780,(R (R Z6930 u77 77) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R (R Z7173 u77 77) u80 80),(R u65 Z64 65)⟩,⟨Z1124,(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z7834 u104 104),Z1124⟩,⟨Z2035,(R Z5819 u117 117),Z2035,Z2035⟩,⟨Z3071,(R Z6558 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4366 u63 63) u127 127),(R (R Z7348 u77 77) u104 104),(R u71 Z331 71)⟩,⟨Z1388,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨(R Z2289 u107 107),Z6026,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3415,(R Z6754 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4624,(R (R (R Z7526 u18 18) u28 28) u104 104),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3616,Z6859,Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z4975 u117 117),(R Z7723 u104 104),Z897⟩,⟨Z1829,(R (R Z5652 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z6368 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R Z6955 u18 18),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,Z7224,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1184,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1184,Z1184⟩,⟨(R Z2157 u46 46),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z3181 62),(R Z6610 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4431,(R (R (R Z7409 u18 18) u80 80) u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1470 u30 30),(R Z5356 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2384 126),Z6052,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z6786 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4679 u117 117),(R Z7588 u28 28),Z657⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6232,Z2613,Z2613⟩,⟨Z3690,(R Z6879 u116 116),Z3690,Z3690⟩⟩,⟨⟨Z940,(R Z5027 u107 107),(R (R Z7746 u28 28) u116 116),Z940⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5692 u63 63) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6404,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3866,(R Z7022 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R (R Z7063 u77 77) u104 104),(R u1 Z15 1)⟩,⟨Z1044,(R Z5063 u84 84),(R Z7787 u104 104),Z1044⟩,⟨(R u38 Z1934 38),Z5774,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2954 121),Z6460,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z261,(R Z4291 u90 90),(R Z7281 u116 116),Z261⟩,⟨(R Z1282 u90 90),Z5216,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2207,(R Z5968 u77 77),Z2207,Z2207⟩,⟨Z3325,(R Z6674 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z470 76),(R Z4556 u107 107),(R (R Z7469 u80 80) u104 104),(R u76 Z470 76)⟩,⟨Z1565,(R Z5397 u90 90),Z1565,Z1565⟩,⟨Z2454,Z6102,Z2454,Z2454⟩,⟨Z3530,Z6815,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4731 u63 63) u127 127),(R (R Z7625 u104 104) u116 116),(R u7 Z719 7)⟩,⟨Z1767,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1767,Z1767⟩,⟨(R Z2663 u116 116),(R (R Z6296 u18 18) u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3741,(R Z6912 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u84 84),(R (R Z7135 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z7819,(R (R Z1102 u18 18) u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4334 u107 107),(R (R Z7308 u18 18) u77 77),(R u7 Z314 7)⟩,⟨Z1369,(R (R Z5281 u107 107) u117 117),Z1369,Z1369⟩,⟨(R Z2264 u12 12),Z6001,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3375,Z6722,Z3375,Z3375⟩⟩,⟨⟨Z531,(R Z4594 u107 107),(R (R Z7499 u18 18) u116 116),Z531⟩,⟨(R (R Z1627 u28 28) u30 30),Z5425,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2507,Z6154,Z2507,Z2507⟩,⟨Z3575,(R (R Z6843 u28 28) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4937 u90 90),(R Z7683 u116 116),Z811⟩,⟨(R Z1817 u107 107),(R (R Z5616 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2726,(R (R Z6342 u80 80) u116 116),Z2726,Z2726⟩,⟨Z3786,(R (R Z6936 u28 28) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4191 u90 90),(R (R Z7183 u77 77) u104 104),(R u65 Z68 65)⟩,⟨Z1128,(R Z5128 u84 84),(R Z7840 u116 116),Z1128⟩,⟨(R u57 Z2086 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6576,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u107 107),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u7 Z336 7)⟩,⟨Z1392,(R Z5320 u90 90),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z6031,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z6758,Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4644,(R Z7549 u18 18),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1669 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2581,(R Z6196 u28 28),Z2581,Z2581⟩,⟨Z3644,(R Z6864 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z913 u84 84),(R Z4987 u117 117),(R Z7733 u28 28),(R Z913 u84 84)⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6378 u18 18),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3833,(R Z6972 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4240 u117 117),(R Z7233 u104 104),(R Z163 u12 12)⟩,⟨(R Z1205 u56 56),(R (R Z5163 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2162 u46 46),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3199 126),Z6632,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4466 u63 63) u127 127),(R (R Z7424 u28 28) u80 80),(R u1 Z398 1)⟩,⟨Z1495,(R (R Z5373 u90 90) u107 107),Z1495,Z1495⟩,⟨(R Z2396 u102 102),(R Z6064 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3472,(R Z6793 u18 18),Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4689 u63 63) u127 127),(R (R Z7592 u28 28) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5502 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2623,(R (R Z6240 u18 18) u77 77),Z2623,Z2623⟩,⟨Z3707,(R Z6886 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z958,Z5034,(R Z7751 u28 28),Z958⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5701 u63 63) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2938 57),(R Z6411 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3875,(R (R Z7029 u104 104) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R Z7069 u80 80),(R u65 Z19 65)⟩,⟨Z1054,(R (R Z5069 u84 84) u117 117),(R Z7792 u116 116),Z1054⟩,⟨(R (R u38 Z1945 38) u46 46),Z5781,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u121 Z2958 121),(R Z6476 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,(R (R Z4300 u90 90) u117 117),(R Z7288 u116 116),Z268⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2213,(R Z5976 u18 18),Z2213,Z2213⟩,⟨Z3333,(R (R Z6684 u104 104) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z481 76),Z4568,(R Z7476 u80 80),(R u76 Z481 76)⟩,⟨(R Z1579 u63 63),(R Z5403 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2472,(R Z6114 u18 18),Z2472,Z2472⟩,⟨Z3545,Z6821,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R Z4906 u84 84),Z7631,(R u7 Z725 7)⟩,⟨Z1782,(R (R Z5571 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2669,(R (R Z6310 u28 28) u80 80),Z2669,Z2669⟩,⟨Z3758,(R Z6920 u77 77),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4154 u84 84) u107 107),Z7155,Z35⟩,⟨Z1108,(R (R Z5093 u84 84) u107 107),(R Z7823 u104 104),Z1108⟩,⟨(R u71 Z2018 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z6539 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4342,(R (R Z7322 u28 28) u77 77),(R u71 Z318 71)⟩,⟨Z1374,Z5293,Z1374,Z1374⟩,⟨(R u76 Z2281 76),(R Z6010 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3382,(R Z6729 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),(R Z4604 u107 107),(R Z7506 u18 18),(R u76 Z576 76)⟩,⟨Z1634,Z5431,Z1634,Z1634⟩,⟨(R u57 Z2518 57),(R Z6164 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z6848,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),Z4954,(R (R Z7692 u28 28) u104 104),(R u65 Z843 65)⟩,⟨Z1821,Z5632,Z1821,Z1821⟩,⟨Z2738,(R Z6352 u18 18),Z2738,Z2738⟩,⟨Z3799,(R Z6940 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z87,Z4203,(R Z7193 u80 80),Z87⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R Z7849 u116 116),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),Z6588,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4400,(R (R Z7388 u77 77) u104 104),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,(R Z6038 u77 77),Z2332,Z2332⟩,⟨Z3443,(R (R Z6764 u77 77) u80 80),Z3443,Z3443⟩⟩,⟨⟨Z618,Z4651,(R Z7561 u18 18),Z618⟩,⟨(R u65 Z1689 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2586 u18 18),Z6212,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3651,Z6868,Z3651,Z3651⟩⟩,⟨⟨Z917,Z5014,(R Z7738 u28 28),Z917⟩,⟨Z1837,(R Z5678 u107 107),Z1837,Z1837⟩,⟨Z2837,(R Z6386 u18 18),Z2837,Z2837⟩,⟨Z3854,(R Z6995 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4260 u90 90),(R Z7248 u28 28),(R u76 Z182 76)⟩,⟨(R u120 Z1224 120),(R Z5172 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6642,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4478 u107 107),(R Z7437 u80 80),(R u65 Z422 65)⟩,⟨(R Z1499 u77 77),(R Z5380 u90 90),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2406,Z6076,Z2406,Z2406⟩,⟨Z3503,(R Z6798 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R (R Z699 u77 77) u80 80),(R Z4696 u117 117),(R Z7596 u28 28),(R (R Z699 u77 77) u80 80)⟩,⟨Z1746,Z5509,Z1746,Z1746⟩,⟨Z2634,(R Z6252 u77 77),Z2634,Z2634⟩,⟨Z3713,Z6890,Z3713,Z3713⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5041 u63 63) u127 127),(R Z7755 u28 28),(R (R Z968 u84 84) u87 87)⟩,⟨Z1885,(R Z5755 u107 107),Z1885,Z1885⟩,⟨(R u57 Z2942 57),Z6424,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3879,(R Z7037 u77 77),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3971 u63 63) u127 127),(R Z7055 u77 77),(R u1 Z4 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5050 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),(R (R Z992 u18 18) u28 28)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5764 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),Z6438,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4276 u90 90),(R Z7260 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5950,Z2187,Z2187⟩,⟨Z3318,(R Z6654 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z450,Z4494,(R (R (R Z7448 u28 28) u80 80) u104 104),Z450⟩,⟨(R u126 Z1542 126),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,Z6086,Z2431,Z2431⟩,⟨Z3515,(R (R Z6804 u18 18) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z704 u80 80),(R Z4715 u117 117),Z7612,(R Z704 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z5531 u63 63) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2655,(R Z6272 u77 77),Z2655,Z2655⟩,⟨Z3727,Z6895,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R Z7075 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5078 u84 84) u90 90),(R Z7801 u116 116),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5789 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z7297 u28 28) u77 77) u80 80),(R Z297 u102 102)⟩,⟨Z1359,(R Z5268 u107 107),Z1359,Z1359⟩,⟨Z2247,Z5984,Z2247,Z2247⟩,⟨Z3352,(R Z6704 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z515 u12 12),Z4583,(R (R Z7486 u80 80) u116 116),(R Z515 u12 12)⟩,⟨(R Z1600 u87 87),(R (R Z5413 u90 90) u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6128,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,Z6830,Z3564,Z3564⟩⟩,⟨⟨Z762,(R Z4915 u84 84),Z7654,Z762⟩,⟨Z1794,Z5588,Z1794,Z1794⟩,⟨Z2680,(R Z6324 u80 80),Z2680,Z2680⟩,⟨Z3775,(R Z6926 u77 77),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4170 u84 84),(R (R Z7165 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z1118,(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7830 u116 116),Z1118⟩,⟨(R Z2024 u104 104),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3046 121),(R (R Z6550 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,(R (R Z7333 u28 28) u77 77),(R u71 Z326 71)⟩,⟨Z1381,(R (R Z5302 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u76 Z2286 76),Z6020,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3390,(R Z6743 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7520 u18 18) u116 116),(R u76 Z587 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5450 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6178 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z6854 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),Z4964,(R Z7713 u104 104),(R u65 Z853 65)⟩,⟨Z1826,(R Z5643 u117 117),Z1826,Z1826⟩,⟨Z2772,(R (R Z6363 u18 18) u28 28),Z2772,Z2772⟩,⟨Z3809,(R (R Z6949 u18 18) u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4224,(R Z7217 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6604,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4418 u63 63) u127 127),(R (R Z7404 u18 18) u80 80),(R u71 Z361 71)⟩,⟨Z1461,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R Z2347 u77 77),(R Z6046 u18 18),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3451,(R (R Z6774 u77 77) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z652,(R (R Z4670 u63 63) u127 127),Z7575,Z652⟩,⟨(R u65 Z1700 65),(R Z5490 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6224,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3675,(R Z6875 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z928,(R Z5022 u107 107),(R (R Z7743 u28 28) u104 104),Z928⟩,⟨Z1848,Z5688,Z1848,Z1848⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z6396 u18 18) u116 116),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3862,(R Z7007 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R Z7060 u77 77),(R u1 Z12 1)⟩,⟨Z1032,(R (R Z5057 u84 84) u90 90),Z7778,Z1032⟩,⟨(R u38 Z1928 38),Z5769,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2951 121),Z6452,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4284 u90 90),Z7275,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5206 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4511 u63 63) u127 127),(R Z7457 u80 80),(R Z461 u12 12)⟩,⟨Z1555,(R (R Z5393 u90 90) u117 117),Z1555,Z1555⟩,⟨(R Z2451 u127 127),(R Z6094 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z6811,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7616 u116 116),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),Z5549,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2660 u116 116),(R (R Z6288 u77 77) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3737,(R Z6899 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4123 u84 84),(R Z7097 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R Z5083 u84 84) u90 90),(R Z7813 u116 116),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u7 Z1990 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6516 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4330,(R (R Z7301 u77 77) u80 80),(R u7 Z308 7)⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,Z5996,Z2254,Z2254⟩,⟨Z3359,(R Z6715 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4587 u63 63) u127 127),(R Z7495 u18 18),(R u76 Z520 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5422 u107 107),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6138,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3570,(R Z6840 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u12 12),(R Z4933 u117 117),Z7675,(R Z779 u12 12)⟩,⟨Z1814,Z5610,Z1814,Z1814⟩,⟨(R Z2689 u56 56),(R Z6334 u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3782,(R (R Z6932 u18 18) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7175 u77 77),(R u65 Z65 65)⟩,⟨Z1125,(R (R Z5118 u84 84) u107 107),(R (R Z7835 u104 104) u116 116),Z1125⟩,⟨(R u38 Z2041 38),(R (R Z5822 u63 63) u127 127),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3092 u64 64),(R Z6560 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4368 u63 63) u127 127),(R (R Z7353 u28 28) u77 77),(R (R u71 Z333 71) u87 87)⟩,⟨Z1389,(R (R Z5312 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨Z3422,Z6755,Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4628,(R (R Z7527 u18 18) u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2561,Z6188,Z2561,Z2561⟩,⟨Z3619,Z6860,Z3619,Z3619⟩⟩,⟨⟨Z909,Z4977,(R (R Z7725 u104 104) u116 116),Z909⟩,⟨Z1830,(R Z5663 u107 107),Z1830,Z1830⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6370 u18 18),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3824,(R Z6961 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4232,(R Z7225 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1187,(R (R Z5157 u84 84) u107 107),Z1187,Z1187⟩,⟨(R Z2159 u46 46),(R (R Z5852 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6614,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),(R (R Z7413 u28 28) u80 80),Z387⟩,⟨(R Z1472 u30 30),(R Z5357 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3469,(R (R Z6788 u80 80) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z4680 u117 117),(R Z7589 u28 28),Z663⟩,⟨Z1712,(R Z5495 u117 117),Z1712,Z1712⟩,⟨Z2616,(R (R Z6234 u77 77) u80 80),Z2616,Z2616⟩,⟨Z3691,(R Z6881 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z941,(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7748 u28 28),Z941⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5694 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6408,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3868,Z7024,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4084,(R Z7064 u77 77),(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5064 u84 84) u107 107),(R Z7788 u104 104),Z1046⟩,⟨(R u38 Z1936 38),(R Z5775 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2955 121),Z6464,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4292 u90 90),(R Z7283 u104 104),(R u38 Z262 38)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R Z5221 u63 63) u127 127),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2208,(R Z5970 u80 80),Z2208,Z2208⟩,⟨Z3326,(R Z6678 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z473,Z4560,(R (R Z7472 u80 80) u116 116),Z473⟩,⟨Z1574,(R (R Z5399 u90 90) u117 117),Z1574,Z1574⟩,⟨Z2459,(R Z6108 u77 77),Z2459,Z2459⟩,⟨Z3531,(R Z6816 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4732 u63 63) u127 127),Z7627,(R u7 Z720 7)⟩,⟨Z1770,Z5559,Z1770,Z1770⟩,⟨(R Z2664 u116 116),(R Z6300 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3752,(R Z6915 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),Z7145,(R u65 Z32 65)⟩,⟨Z1103,(R Z5088 u84 84),Z7820,Z1103⟩,⟨(R u7 Z1996 7),(R Z5800 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6532,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4336 u107 107),(R (R Z7309 u18 18) u77 77),(R u7 Z315 7)⟩,⟨Z1370,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1370,Z1370⟩,⟨(R Z2267 u12 12),Z6002,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3376,Z6724,Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R Z4595 u107 107),(R Z7501 u18 18),(R Z545 u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5427 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6158,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,(R Z6844 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4948 u90 90) u117 117),(R Z7688 u28 28),(R u1 Z823 1)⟩,⟨Z1818,(R (R Z5621 u107 107) u117 117),Z1818,Z1818⟩,⟨Z2729,(R (R Z6344 u80 80) u116 116),Z2729,Z2729⟩,⟨Z3789,(R Z6937 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4192 u90 90),(R Z7185 u77 77),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5131 u84 84),(R Z7842 u116 116),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z5833 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,Z6580,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R Z7367 u77 77),(R u7 Z337 7)⟩,⟨Z1393,(R Z5321 u90 90),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z6032,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,(R Z6759 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4646 u63 63) u127 127),(R Z7554 u18 18),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z5473 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u18 18),Z6200,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3645,Z6865,Z3645,Z3645⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4990 u63 63) u127 127),(R Z7734 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1834,(R (R Z5671 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6380 u18 18),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3835,Z6976,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,Z4247,(R Z7236 u116 116),Z164⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R (R Z5862 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u126 Z3204 126),(R Z6634 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4467 u63 63) u127 127),(R Z7428 u80 80),(R u1 Z402 1)⟩,⟨(R Z1496 u77 77),(R Z5376 u90 90),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3475,(R Z6794 u18 18),Z3475,Z3475⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4690 u63 63) u127 127),(R Z7593 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R u38 Z1729 38),(R Z5504 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2629,(R Z6244 u77 77),Z2629,Z2629⟩,⟨Z3708,(R Z6887 u18 18),Z3708,Z3708⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5035 u63 63) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z964 u84 84) u87 87)⟩,⟨Z1871,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6412 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3876,Z7031,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R Z7070 u80 80),(R u65 Z20 65)⟩,⟨(R Z1070 u87 87),(R Z5071 u84 84),(R Z7794 u116 116),(R Z1070 u87 87)⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z5782 u63 63) u127 127),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u121 Z2959 121),Z6480,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,(R Z4307 u90 90),(R Z7290 u116 116),Z287⟩,⟨Z1352,Z5252,Z1352,Z1352⟩,⟨Z2242,Z5977,Z2242,Z2242⟩,⟨Z3337,Z6690,Z3337,Z3337⟩⟩,⟨⟨Z484,Z4570,(R (R Z7477 u80 80) u116 116),Z484⟩,⟨Z1580,(R (R Z5404 u90 90) u117 117),Z1580,Z1580⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6116 u18 18),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3547,Z6822,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R Z4907 u84 84),Z7634,(R u71 Z748 71)⟩,⟨Z1787,(R (R Z5576 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2670,(R (R Z6312 u28 28) u80 80),Z2670,Z2670⟩,⟨Z3759,(R (R Z6922 u28 28) u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u84 84),(R Z7156 u116 116),(R u1 Z36 1)⟩,⟨Z1113,(R Z5095 u84 84),(R Z7824 u104 104),Z1113⟩,⟨(R u71 Z2019 71),(R Z5805 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z6542 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4343,(R Z7323 u77 77),(R u71 Z319 71)⟩,⟨Z1375,(R Z5294 u117 117),Z1375,Z1375⟩,⟨Z2282,(R Z6012 u104 104),Z2282,Z2282⟩,⟨Z3384,(R Z6732 u77 77),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4607 u107 107) u117 117),(R (R Z7507 u18 18) u104 104),(R u76 Z580 76)⟩,⟨Z1637,Z5436,Z1637,Z1637⟩,⟨(R u57 Z2521 57),Z6168,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z6849,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),Z4956,(R Z7694 u28 28),(R u65 Z845 65)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨Z2740,(R Z6354 u18 18),Z2740,Z2740⟩,⟨Z3801,(R (R Z6941 u80 80) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,Z4215,(R Z7195 u80 80),Z88⟩,⟨(R u7 Z1141 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z7851 u116 116),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5839 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6592,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4404,(R Z7392 u77 77),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),(R (R Z5336 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,(R Z6040 u77 77),Z2342,Z2342⟩,⟨Z3445,(R Z6770 u77 77),Z3445,Z3445⟩⟩,⟨⟨Z620,Z4654,(R (R Z7564 u18 18) u116 116),Z620⟩,⟨(R u65 Z1692 65),(R Z5484 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6214 u104 104),Z2596,Z2596⟩,⟨Z3656,(R Z6869 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z919,Z5015,(R (R Z7739 u28 28) u116 116),Z919⟩,⟨Z1838,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1838,Z1838⟩,⟨(R Z2848 u56 56),(R Z6390 u18 18),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,(R (R Z6996 u28 28) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4263 u90 90),(R (R Z7252 u28 28) u104 104),(R u76 Z185 76)⟩,⟨(R u120 Z1228 120),(R Z5176 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z5886,Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6644,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4484,(R (R Z7439 u80 80) u104 104),(R u65 Z427 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2423,Z6078,Z2423,Z2423⟩,⟨Z3505,(R Z6799 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R (R Z700 u77 77) u80 80),Z4704,Z7598,(R (R Z700 u77 77) u80 80)⟩,⟨Z1752,(R Z5517 u117 117),Z1752,Z1752⟩,⟨Z2635,(R (R Z6256 u28 28) u77 77),Z2635,Z2635⟩,⟨Z3715,(R Z6891 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z976,Z5042,(R (R Z7757 u28 28) u116 116),Z976⟩,⟨Z1888,(R Z5756 u107 107),Z1888,Z1888⟩,⟨(R u57 Z2943 57),Z6428,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3881,(R Z7038 u80 80),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4052 u84 84),(R Z7056 u77 77),(R u1 Z5 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5052 u117 117),(R (R Z7766 u28 28) u116 116),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1923 u117 117),Z5766,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2948 57),Z6440,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),Z7261,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z5954,Z2188,Z2188⟩,⟨Z3319,(R Z6656 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z458,(R Z4499 u117 117),(R (R Z7450 u28 28) u80 80),Z458⟩,⟨(R u126 Z1546 126),(R (R Z5388 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6088,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3517,Z6806,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4716 u117 117),(R Z7613 u104 104),Z705⟩,⟨(R Z1760 u102 102),(R Z5542 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2656,(R (R Z6276 u77 77) u104 104),Z2656,Z2656⟩,⟨Z3729,(R Z6896 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4118 u63 63) u127 127),(R Z7076 u80 80),(R u65 Z25 65)⟩,⟨Z1076,(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z7808 u104 104),Z1076⟩,⟨(R u7 Z1984 7),(R Z5791 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6500,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4316,(R (R Z7298 u77 77) u80 80),(R Z298 u102 102)⟩,⟨Z1360,Z5270,Z1360,Z1360⟩,⟨Z2248,Z5988,Z2248,Z2248⟩,⟨Z3353,Z6708,Z3353,Z3353⟩⟩,⟨⟨(R Z517 u12 12),Z4584,(R Z7489 u18 18),(R Z517 u12 12)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2481,(R Z6130 u28 28),Z2481,Z2481⟩,⟨Z3566,(R Z6834 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z768,(R (R Z4917 u84 84) u117 117),(R Z7668 u104 104),Z768⟩,⟨Z1797,Z5591,Z1797,Z1797⟩,⟨Z2681,(R Z6328 u80 80),Z2681,Z2681⟩,⟨Z3776,(R (R Z6927 u77 77) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4176 u84 84) u117 117),(R Z7168 u116 116),(R u65 Z62 65)⟩,⟨Z1121,(R Z5103 u84 84),Z7831,Z1121⟩,⟨(R u38 Z2031 38),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u121 Z3048 121),(R (R Z6552 u28 28) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4356 u117 117),(R Z7335 u77 77),(R u71 Z327 71)⟩,⟨Z1384,(R (R Z5306 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u76 Z2287 76),(R Z6022 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3412,(R Z6746 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7522 u18 18) u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5452,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6180 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z6856,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4965 u63 63) u127 127),(R Z7718 u104 104),(R u65 Z854 65)⟩,⟨Z1827,(R (R Z5646 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R (R Z6364 u18 18) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3818,(R Z6951 u18 18),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4227,Z7218,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z5846 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6606,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4419 u63 63) u127 127),(R (R Z7405 u18 18) u80 80),(R u71 Z363 71)⟩,⟨Z1464,(R Z5353 u90 90),Z1464,Z1464⟩,⟨(R u126 Z2377 126),(R Z6048 u18 18),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R (R Z6779 u18 18) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z653,(R (R Z4671 u63 63) u127 127),(R Z7578 u28 28),Z653⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,(R Z6226 u116 116),Z2611,Z2611⟩,⟨Z3677,(R (R Z6876 u104 104) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z935,(R Z5023 u107 107),(R Z7744 u28 28),Z935⟩,⟨Z1853,(R Z5689 u117 117),Z1853,Z1853⟩,⟨(R u120 Z2908 120),(R Z6398 u18 18),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3863,(R Z7017 u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4068,(R Z7061 u77 77),(R u1 Z13 1)⟩,⟨Z1038,(R Z5058 u84 84),Z7779,Z1038⟩,⟨(R u38 Z1930 38),Z5772,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2952 121),(R Z6454 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4287 u90 90),(R Z7276 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z5964,Z2200,Z2200⟩,⟨Z3323,(R Z6668 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4512 u63 63) u127 127),(R Z7458 u80 80),(R Z462 u12 12)⟩,⟨Z1558,(R Z5395 u90 90),Z1558,Z1558⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6096 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3527,Z6812,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4729 u63 63) u127 127),(R Z7621 u116 116),(R u7 Z714 7)⟩,⟨(R Z1764 u102 102),(R (R Z5550 u63 63) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2661 u116 116),(R Z6292 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,Z6900,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R Z7105 u116 116),(R u65 Z29 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7815 u116 116),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u7 Z1992 7),(R Z5796 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6520,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4331,(R (R (R Z7302 u77 77) u80 80) u104 104),(R u7 Z309 7)⟩,⟨(R Z1365 u28 28),(R (R Z5276 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,Z5998,Z2256,Z2256⟩,⟨Z3372,(R Z6716 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4588 u63 63) u127 127),(R (R Z7496 u18 18) u104 104),(R u76 Z522 76)⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6142,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3572,(R Z6841 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u12 12),Z4935,(R Z7676 u116 116),(R Z780 u12 12)⟩,⟨(R Z1815 u107 107),(R Z5613 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2691 u56 56),(R Z6338 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3783,(R Z6933 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7178 u28 28) u77 77),(R u65 Z66 65)⟩,⟨Z1126,(R (R Z5123 u84 84) u117 117),Z7837,Z1126⟩,⟨(R Z2055 u56 56),(R (R Z5827 u63 63) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4376,(R (R Z7354 u28 28) u77 77),Z334⟩,⟨Z1390,(R Z5317 u90 90),Z1390,Z1390⟩,⟨Z2308,Z6029,Z2308,Z2308⟩,⟨Z3424,Z6756,Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4635 u117 117),(R (R (R Z7529 u18 18) u28 28) u116 116),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z5469 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2563,Z6192,Z2563,Z2563⟩,⟨Z3620,(R Z6861 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4978 u63 63) u127 127),(R Z7726 u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨(R u62 Z2790 62),(R Z6374 u18 18),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,Z6968,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z141,Z4236,(R Z7228 u28 28),Z141⟩,⟨Z1193,(R (R Z5158 u84 84) u107 107),Z1193,Z1193⟩,⟨Z2160,(R (R Z5856 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u126 Z3197 126),Z6620,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4440,(R Z7416 u80 80),(R u1 Z389 1)⟩,⟨Z1475,(R Z5361 u90 90),Z1475,Z1475⟩,⟨(R u126 Z2390 126),Z6060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,(R Z6790 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4687,(R Z7590 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u38 Z1723 38),(R (R Z5498 u63 63) u127 127),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2619,(R (R Z6236 u77 77) u80 80),Z2619,Z2619⟩,⟨Z3692,Z6884,Z3692,Z3692⟩⟩,⟨⟨Z942,Z5029,(R (R Z7749 u28 28) u104 104),Z942⟩,⟨(R Z1868 u116 116),Z5696,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6409 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3873,(R Z7025 u116 116),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4088 u107 107),(R (R Z7066 u77 77) u116 116),(R u1 Z17 1)⟩,⟨Z1047,(R Z5065 u84 84),(R (R Z7789 u104 104) u116 116),Z1047⟩,⟨(R u38 Z1937 38),Z5777,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2956 121),Z6468,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4294 u90 90),(R (R Z7285 u104 104) u116 116),(R u38 Z265 38)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5231 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2210,(R Z5972 u80 80),Z2210,Z2210⟩,⟨Z3328,(R Z6680 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z477 76),Z4563,(R (R Z7474 u80 80) u104 104),(R u76 Z477 76)⟩,⟨(R Z1577 u63 63),(R Z5401 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2461,(R Z6110 u80 80),Z2461,Z2461⟩,⟨Z3533,Z6817,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),(R Z4904 u84 84),(R Z7628 u116 116),(R u7 Z722 7)⟩,⟨Z1771,(R Z5562 u117 117),Z1771,Z1771⟩,⟨Z2665,(R Z6304 u80 80),Z2665,Z2665⟩,⟨Z3754,(R (R Z6918 u18 18) u77 77),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),(R Z7150 u116 116),(R u65 Z33 65)⟩,⟨Z1105,(R Z5090 u84 84),(R Z7821 u116 116),Z1105⟩,⟨(R u7 Z1997 7),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6536 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),Z4340,(R (R Z7316 u18 18) u77 77),(R u7 Z316 7)⟩,⟨Z1372,(R (R Z5291 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2279,Z6004,Z2279,Z2279⟩,⟨Z3378,(R Z6726 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z574 76),(R Z4596 u107 107),(R (R Z7502 u18 18) u28 28),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,(R Z6845 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z827 1),(R Z4950 u90 90),(R Z7689 u28 28),(R u1 Z827 1)⟩,⟨Z1819,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1819,Z1819⟩,⟨Z2732,(R Z6348 u80 80),Z2732,Z2732⟩,⟨Z3792,(R Z6938 u80 80),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4195,(R (R Z7186 u77 77) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R (R Z7844 u104 104) u116 116),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6584 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4393,(R (R Z7378 u77 77) u104 104),(R u7 Z338 7)⟩,⟨(R u76 Z1426 76),(R (R Z5323 u90 90) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2319 u46 46),Z6034,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z6761,Z3430,Z3430⟩⟩,⟨⟨Z606,(R (R Z4647 u63 63) u127 127),(R (R Z7558 u18 18) u104 104),Z606⟩,⟨(R u1 Z1677 1),(R Z5474 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2584 u18 18),Z6206,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3647,Z6866,Z3647,Z3647⟩⟩,⟨⟨(R Z915 u90 90),Z5000,(R Z7735 u28 28),(R Z915 u90 90)⟩,⟨Z1835,(R Z5673 u107 107),Z1835,Z1835⟩,⟨(R u126 Z2816 126),(R (R Z6382 u18 18) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,(R Z6992 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4248,(R Z7243 u104 104),(R Z166 u12 12)⟩,⟨(R Z1207 u56 56),(R (R Z5168 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6636 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4468 u63 63) u127 127),(R (R Z7429 u80 80) u104 104),(R u65 Z415 65)⟩,⟨(R Z1497 u77 77),(R Z5377 u90 90),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2402,Z6070,Z2402,Z2402⟩,⟨Z3498,(R Z6795 u18 18),Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R Z4691 u63 63) u127 127),(R Z7594 u28 28),Z695⟩,⟨Z1740,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1740,Z1740⟩,⟨Z2632,(R Z6245 u77 77),Z2632,Z2632⟩,⟨Z3710,Z6888,Z3710,Z3710⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5036,(R Z7753 u28 28),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z1873 38),(R (R Z5707 u63 63) u127 127),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2940 57),Z6416,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3877,(R Z7032 u116 116),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R (R Z7072 u28 28) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5072 u63 63) u84 84) u127 127),Z7797,(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5784 u117 117),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z2960 121),Z6484,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R Z4308 u90 90),(R (R (R Z7293 u18 18) u77 77) u80 80),Z294⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨Z2243,Z5978,Z2243,Z2243⟩,⟨Z3339,(R Z6694 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),Z4572,(R (R Z7479 u80 80) u104 104),(R Z491 u90 90)⟩,⟨Z1582,(R Z5406 u90 90),Z1582,Z1582⟩,⟨(R (R Z2477 u46 46) u64 64),Z6118,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3548,Z6823,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4912 u84 84) u107 107),(R Z7643 u28 28),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5580 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2674,(R Z6316 u80 80),Z2674,Z2674⟩,⟨Z3760,(R Z6923 u77 77),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R Z7158 u104 104),(R u1 Z37 1)⟩,⟨Z1114,(R Z5096 u84 84),(R (R Z7825 u104 104) u116 116),Z1114⟩,⟨(R u71 Z2021 71),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),(R Z6544 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R Z7325 u77 77),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5297 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u76 Z2283 76),Z6014,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3385,(R Z6733 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4608 u107 107) u117 117),(R Z7509 u18 18),(R u76 Z581 76)⟩,⟨Z1643,(R Z5445 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2522 57),(R Z6172 u77 77),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z6850,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4957 u107 107),(R (R Z7695 u28 28) u116 116),(R u65 Z847 65)⟩,⟨Z1823,Z5636,Z1823,Z1823⟩,⟨Z2741,(R Z6356 u18 18),Z2741,Z2741⟩,⟨Z3805,(R Z6942 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R (R Z7197 u80 80) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5148 u84 84) u107 107),(R Z7852 u116 116),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z5841,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R Z6596 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z342 7),(R Z4408 u117 117),(R (R Z7393 u77 77) u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5338 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u77 77),(R Z6042 u80 80),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3446,(R Z6771 u77 77),Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4659 u117 117),(R Z7568 u28 28),Z621⟩,⟨(R u65 Z1694 65),(R (R Z5487 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6216 u104 104),Z2605,Z2605⟩,⟨Z3658,Z6871,Z3658,Z3658⟩⟩,⟨⟨Z922,Z5019,(R Z7740 u28 28),Z922⟩,⟨Z1839,Z5680,Z1839,Z1839⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6392 u18 18),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3859,(R Z6997 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4266 u90 90),(R Z7254 u28 28),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2183,(R Z5895 u80 80),Z2183,Z2183⟩,⟨(R u126 Z3209 126),(R Z6646 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R (R Z7442 u80 80) u116 116),(R u65 Z428 65)⟩,⟨(R u126 Z1535 126),(R (R Z5382 u90 90) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2425 u63 63),Z6080,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3506,(R Z6800 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R (R Z701 u77 77) u80 80),(R (R Z4706 u63 63) u127 127),Z7599,(R (R Z701 u77 77) u80 80)⟩,⟨Z1753,(R (R Z5520 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2637,(R Z6260 u77 77),Z2637,Z2637⟩,⟨Z3716,Z6892,Z3716,Z3716⟩⟩,⟨⟨Z977,(R Z5043 u117 117),(R (R Z7759 u28 28) u104 104),Z977⟩,⟨Z1897,(R (R Z5757 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2944 57),(R Z6432 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3918,(R Z7048 u104 104),Z3918,Z3918⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R (R Z7058 u28 28) u77 77),(R u1 Z6 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),Z7770,(R (R Z996 u18 18) u28 28)⟩,⟨(R u38 Z1925 38),(R (R Z5767 u63 63) u127 127),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2949 121),(R Z6444 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4279 u90 90) u107 107),Z7262,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z5956,Z2194,Z2194⟩,⟨Z3320,Z6658,Z3320,Z3320⟩⟩,⟨⟨Z459,Z4508,(R (R (R Z7451 u28 28) u80 80) u116 116),Z459⟩,⟨Z1553,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1553,Z1553⟩,⟨(R Z2449 u107 107),Z6090,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3519,(R Z6808 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7614,(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),Z5544,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2657,(R Z6280 u77 77),Z2657,Z2657⟩,⟨Z3733,Z6897,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4119 u63 63) u127 127),(R (R Z7077 u80 80) u104 104),(R u65 Z26 65)⟩,⟨Z1079,(R (R Z5081 u84 84) u90 90),(R Z7809 u104 104),Z1079⟩,⟨(R u7 Z1986 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6508,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4319,(R (R Z7299 u77 77) u80 80),(R u7 Z302 7)⟩,⟨Z1361,Z5271,Z1361,Z1361⟩,⟨Z2250,(R Z5990 u28 28),Z2250,Z2250⟩,⟨Z3355,Z6713,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4585 u63 63) u127 127),(R Z7490 u18 18),(R Z518 u12 12)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6132 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3568,Z6836,Z3568,Z3568⟩⟩,⟨⟨Z774,(R Z4919 u84 84),(R Z7671 u116 116),Z774⟩,⟨Z1803,Z5596,Z1803,Z1803⟩,⟨Z2682,(R (R Z6330 u80 80) u104 104),Z2682,Z2682⟩,⟨Z3778,(R Z6928 u77 77),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),(R Z7170 u116 116),(R u65 Z63 65)⟩,⟨Z1123,(R (R Z5111 u84 84) u117 117),(R Z7833 u104 104),Z1123⟩,⟨(R u38 Z2032 38),Z5817,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u121 Z3059 121),(R Z6554 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4364,(R Z7337 u77 77),(R u71 Z329 71)⟩,⟨Z1387,(R Z5308 u117 117),Z1387,Z1387⟩,⟨(R u76 Z2288 76),(R Z6024 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3413,Z6752,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4620 u63 63) u107 107) u127 127),(R (R Z7523 u18 18) u28 28),(R u76 Z592 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5453 u63 63) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),Z6182,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z6858 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),Z4971,(R Z7721 u116 116),(R u65 Z856 65)⟩,⟨Z1828,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1828,Z1828⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6366 u18 18),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3821,(R Z6953 u18 18),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4228,Z7223,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R Z5155 u84 84),Z1182,Z1182⟩,⟨Z2151,(R Z5848 u117 117),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6608,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4420 u63 63) u127 127),(R (R Z7408 u18 18) u80 80),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R (R Z5354 u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 Z2380 126),Z6050,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R (R Z6783 u28 28) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z654,(R (R Z4672 u63 63) u127 127),Z7585,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z6228 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3689,Z6878,Z3689,Z3689⟩⟩,⟨⟨Z938,(R (R Z5025 u107 107) u117 117),(R Z7745 u28 28),Z938⟩,⟨Z1859,Z5691,Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6400 u18 18),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3864,(R Z7020 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R Z7062 u77 77),(R u1 Z14 1)⟩,⟨Z1041,(R Z5061 u84 84),(R Z7780 u116 116),Z1041⟩,⟨(R u38 Z1931 38),(R (R Z5773 u63 63) u127 127),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2953 121),(R Z6456 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,(R Z4288 u90 90),(R Z7278 u104 104),Z247⟩,⟨(R u121 Z1280 121),Z5210,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,(R Z5966 u77 77),Z2204,Z2204⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z467 76),(R Z4555 u107 107),(R Z7461 u80 80),(R u76 Z467 76)⟩,⟨Z1564,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1564,Z1564⟩,⟨(R (R Z2453 u107 107) u127 127),Z6100,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3528,(R Z6813 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4730 u63 63) u127 127),Z7622,(R u7 Z716 7)⟩,⟨Z1765,(R (R Z5555 u107 107) u117 117),Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R (R Z6294 u18 18) u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,(R Z6901 u77 77),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4128 u84 84) u90 90),(R (R Z7132 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5086 u84 84) u90 90),(R Z7818 u104 104),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u7 Z1993 7),(R Z5797 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6524,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4332,(R (R Z7303 u77 77) u80 80),(R u7 Z310 7)⟩,⟨Z1368,(R Z5278 u107 107),Z1368,Z1368⟩,⟨Z2259,Z6000,Z2259,Z2259⟩,⟨Z3373,Z6719,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z525 76),(R Z4592 u107 107),(R Z7498 u18 18),(R u76 Z525 76)⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6150 u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3574,(R Z6842 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4936 u63 63) u127 127),(R Z7678 u104 104),(R Z783 u12 12)⟩,⟨(R Z1816 u107 107),Z5615,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2723,(R Z6340 u80 80),Z2723,Z2723⟩,⟨Z3784,(R Z6934 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7179 u77 77),(R u65 Z67 65)⟩,⟨Z1127,(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z7838 u116 116),Z1127⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z6572,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4384,(R (R Z7359 u28 28) u77 77),(R u7 Z335 7)⟩,⟨Z1391,(R (R Z5318 u90 90) u107 107),Z1391,Z1391⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3425,Z6757,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z596 76),(R Z4636 u117 117),(R Z7542 u18 18),(R u76 Z596 76)⟩,⟨(R u1 Z1668 1),Z5471,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2572,(R Z6194 u28 28),Z2572,Z2572⟩,⟨Z3642,Z6863,Z3642,Z3642⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4983,Z7727,(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,Z5667,Z1832,Z1832⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6376 u18 18),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3830,(R Z6969 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4239 u117 117),Z7232,(R Z162 u12 12)⟩,⟨Z1203,(R (R Z5159 u84 84) u107 107),Z1203,Z1203⟩,⟨(R Z2161 u46 46),(R Z5858 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3198 126),(R Z6622 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4464,(R (R Z7421 u80 80) u116 116),(R u1 Z392 1)⟩,⟨Z1484,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1484,Z1484⟩,⟨(R u126 Z2393 126),(R Z6062 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,(R (R Z6791 u80 80) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4688,(R Z7591 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R u38 Z1724 38),Z5501,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2620,(R (R Z6238 u18 18) u77 77),Z2620,Z2620⟩,⟨Z3696,(R Z6885 u77 77),Z3696,Z3696⟩⟩,⟨⟨Z943,(R Z5032 u117 117),(R Z7750 u28 28),Z943⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5697 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6410 u28 28),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z3874,(R Z7027 u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4092,(R (R Z7068 u18 18) u80 80),(R u1 Z18 1)⟩,⟨Z1049,(R Z5067 u84 84),Z7791,Z1049⟩,⟨(R u38 Z1940 38),(R (R Z5778 u63 63) u127 127),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2957 121),Z6472,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4299 u90 90) u117 117),Z7287,(R u38 Z267 38)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R Z5234 u63 63) u127 127),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨Z2212,(R Z5974 u18 18),Z2212,Z2212⟩,⟨Z3331,(R (R Z6682 u104 104) u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z479 76),Z4564,(R Z7475 u80 80),(R u76 Z479 76)⟩,⟨(R Z1578 u63 63),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2463,(R Z6112 u80 80),Z2463,Z2463⟩,⟨Z3534,Z6820,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4905 u84 84) u90 90),(R Z7630 u116 116),(R u7 Z723 7)⟩,⟨Z1773,(R (R Z5565 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2668,(R Z6308 u80 80),Z2668,Z2668⟩,⟨Z3756,(R Z6919 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u84 84),(R Z7153 u104 104),(R u65 Z34 65)⟩,⟨Z1107,(R Z5092 u84 84),Z7822,Z1107⟩,⟨(R u71 Z2016 71),(R Z5802 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6538 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4341,(R Z7320 u77 77),(R u7 Z317 7)⟩,⟨Z1373,Z5292,Z1373,Z1373⟩,⟨Z2280,Z6008,Z2280,Z2280⟩,⟨Z3380,Z6728,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z575 76),(R Z4602 u107 107),(R Z7503 u18 18),(R u76 Z575 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5430 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6162 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,(R (R Z6846 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R Z7690 u28 28),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5631 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2735,(R Z6350 u18 18),Z2735,Z2735⟩,⟨Z3795,(R Z6939 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R Z7189 u80 80),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R Z5133 u84 84),(R (R Z7846 u104 104) u116 116),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R (R Z5837 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6586,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4396,(R (R Z7381 u77 77) u116 116),(R u7 Z339 7)⟩,⟨Z1427,(R Z5325 u90 90),Z1427,Z1427⟩,⟨(R Z2320 u46 46),Z6036,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,(R Z6762 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z4648 u63 63) u127 127),(R (R (R Z7559 u18 18) u104 104) u116 116),Z609⟩,⟨(R u1 Z1678 1),(R Z5479 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2585 u18 18),Z6208,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3649,(R Z6867 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5001 u63 63) u127 127),(R (R Z7736 u28 28) u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,(R (R Z5676 u107 107) u117 117),Z1836,Z1836⟩,⟨Z2825,(R (R Z6384 u18 18) u104 104),Z2825,Z2825⟩,⟨Z3840,(R Z6993 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4252 u63 63) u127 127),(R Z7246 u116 116),(R u76 Z178 76)⟩,⟨(R u120 Z1223 120),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2173,(R (R Z5868 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u126 Z3206 126),Z6638,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4474,(R (R Z7434 u28 28) u80 80),(R u65 Z421 65)⟩,⟨(R Z1498 u77 77),(R (R Z5378 u90 90) u117 117),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2403,Z6074,Z2403,Z2403⟩,⟨Z3501,(R (R Z6796 u18 18) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z696,(R (R Z4692 u63 63) u127 127),(R (R Z7595 u28 28) u116 116),Z696⟩,⟨Z1741,(R (R Z5508 u63 63) u127 127),Z1741,Z1741⟩,⟨Z2633,(R Z6248 u77 77),Z2633,Z2633⟩,⟨Z3712,Z6889,Z3712,Z3712⟩⟩,⟨⟨(R Z967 u84 84),Z5040,(R (R Z7754 u28 28) u104 104),(R Z967 u84 84)⟩,⟨(R u38 Z1879 38),(R Z5754 u107 107),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2941 57),Z6420,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3878,(R Z7034 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u117 117),(R Z7073 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5073 u84 84) u90 90),(R Z7798 u104 104),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u121 Z2961 121),(R Z6486 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7294 u77 77) u80 80),(R Z295 u102 102)⟩,⟨Z1355,(R Z5254 u117 117),Z1355,Z1355⟩,⟨Z2244,Z5980,Z2244,Z2244⟩,⟨Z3341,(R Z6695 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4575 u117 117),(R (R (R Z7481 u80 80) u104 104) u116 116),Z493⟩,⟨Z1585,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1585,Z1585⟩,⟨(R (R Z2478 u46 46) u64 64),Z6120,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3550,Z6826,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R Z4913 u84 84),(R Z7646 u28 28),(R u71 Z751 71)⟩,⟨Z1790,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1790,Z1790⟩,⟨Z2675,(R Z6318 u80 80),Z2675,Z2675⟩,⟨Z3762,(R Z6924 u77 77),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u84 84),(R Z7161 u116 116),(R u1 Z39 1)⟩,⟨Z1115,(R Z5097 u84 84),Z7827,Z1115⟩,⟨(R u71 Z2022 71),(R Z5809 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),(R Z6546 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4348,(R Z7326 u77 77),(R u71 Z322 71)⟩,⟨Z1377,(R Z5299 u117 117),Z1377,Z1377⟩,⟨(R u76 Z2284 76),Z6016,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3386,Z6740,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z582 76),(R Z4614 u107 107),(R (R Z7512 u18 18) u28 28),(R u76 Z582 76)⟩,⟨(R Z1654 u128 128),Z5447,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2535 121),(R Z6174 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z6851 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),Z4960,(R Z7700 u104 104),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5637 u63 63) u127 127),Z1824,Z1824⟩,⟨Z2743,(R Z6360 u18 18),Z2743,Z2743⟩,⟨Z3806,(R (R Z6944 u80 80) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4219 u107 107),(R (R Z7200 u80 80) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6600,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4415,(R (R Z7398 u18 18) u80 80),(R u7 Z343 7)⟩,⟨Z1447,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨(R Z2345 u77 77),(R Z6043 u80 80),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3447,(R Z6772 u77 77),Z3447,Z3447⟩⟩,⟨⟨Z623,(R Z4660 u117 117),Z7569,Z623⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6218,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3663,(R Z6872 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z924,(R (R Z5020 u63 63) u127 127),(R Z7741 u28 28),Z924⟩,⟨Z1842,Z5685,Z1842,Z1842⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6394 u18 18) u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3860,(R (R Z6999 u28 28) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z194,(R Z4267 u90 90),(R (R Z7255 u28 28) u116 116),Z194⟩,⟨Z1235,(R (R Z5179 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2185,Z5918,Z2185,Z2185⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6648 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z436 u77 77),Z4487,(R (R Z7444 u28 28) u80 80),(R Z436 u77 77)⟩,⟨(R u126 Z1536 126),(R (R Z5383 u90 90) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2427 u63 63),(R Z6082 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3509,(R (R Z6801 u18 18) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R (R Z702 u77 77) u80 80),(R (R Z4707 u63 63) u127 127),Z7602,(R (R Z702 u77 77) u80 80)⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨Z2651,(R Z6264 u77 77),Z2651,Z2651⟩,⟨Z3719,Z6893,Z3719,Z3719⟩⟩,⟨⟨Z980,Z5045,(R (R (R Z7761 u28 28) u104 104) u116 116),Z980⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5759 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2945 57),Z6434,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z3939 u107 107),(R Z7051 u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37316 ok37316)
