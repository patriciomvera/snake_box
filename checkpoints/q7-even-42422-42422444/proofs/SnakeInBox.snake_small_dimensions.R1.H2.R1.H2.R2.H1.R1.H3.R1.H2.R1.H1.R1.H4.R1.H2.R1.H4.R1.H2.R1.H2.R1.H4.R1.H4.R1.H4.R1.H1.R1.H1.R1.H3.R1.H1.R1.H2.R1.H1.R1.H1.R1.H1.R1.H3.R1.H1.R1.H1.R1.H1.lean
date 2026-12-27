import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150422824656682041388) (lf 155653) (lf 155653)) (node (lf 129754184655012) (lf 131956025983066) (lf 129754184655012) (lf 129754184655012)) (node (lf 48384216547396) (lf 972881979022753834) (lf 48384216547396) (lf 48384216547396)) (lf 3277077)) (node (node (lf 95117487743109) (lf 8486457135990288580660) (lf 95117487743109) (lf 95117487743109)) (node (lf 134152768102578) (lf 16442900502) (lf 134152768102578) (lf 134152768102578)) (lf 123160269373646) (lf 981883680853491723)) (node (node (lf 100065759912070) (lf 119859250413626) (lf 100065759912070) (lf 100065759912070)) (node (lf 105565935550638) (lf 1130514570432561222) (lf 105565935550638) (lf 105565935550638)) (lf 131407546245347) (lf 810731500642664472)) (node (node (lf 1017911383462019235) (lf 9150539935839179931724) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 48383411126280) (lf 13153894420) (lf 48383411126280) (lf 48383411126280)) (lf 2007269) (lf 9150359765465805717532))) (node (node (node (lf 1335435) (lf 116559775957036) (lf 1335435) (lf 1335435)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 1071961177267748926) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 81605370723245044590002182) (lf 8634103146174271488052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 1130494776941264932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7181475939) (lf 128651921014856)) (node (node (lf 50031738724379) (lf 8265096213702441074752) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 6051207670890045292552) (lf 4765294659) (lf 4765294659)) (lf 8855504637150434525356) (lf 918817891968155672)) (node (node (lf 15369412773) (lf 9150639015030982262860) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 891813891356016662) (lf 129206509461699) (lf 129206509461699)) (lf 991320) (lf 7527136358968959959068))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 11216124835161333661712) (lf 1130512367248523272) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526963769417) (lf 108864402407486) (lf 66526963769417) (lf 66526963769417)) (lf 3309935)) (node (node (lf 1187981) (lf 7822338321638029361206) (lf 1187981) (lf 1187981)) (node (lf 12416622745) (lf 1130514568285077542) (lf 12416622745) (lf 12416622745)) (lf 6778552356) (lf 704523)) (node (node (lf 1946370060) (lf 128655746220096) (lf 1946370060) (lf 1946370060)) (node (lf 55531042086981) (lf 108860778528776) (lf 55531042086981) (lf 55531042086981)) (lf 1974385) (lf 8634031073187070640152)) (node (node (lf 8486322024707295297670) (lf 8634112170965712289876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871693) (lf 12349292570) (lf 130305886871693) (lf 130305886871693)) (lf 17249018081) (lf 116558702215196))) (node (node (node (lf 9740205138888510980100) (lf 954862082686779444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 16844668948) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 130856380121176) (lf 52232909840411) (lf 52232909840411)) (lf 810733704162213916)) (node (node (lf 29139004465171) (lf 9150611981338590085174) (lf 29139004465171) (lf 29139004465171)) (node (lf 137451705688242) (lf 16845766704) (lf 137451705688242) (lf 137451705688242)) (lf 9076870067985174806694) (lf 16644137080)) (node (node (lf 15101075613) (lf 1117015860944044104) (lf 15101075613) (lf 15101075613)) (node (lf 56630151028807) (lf 8191210129628363997196) (lf 56630151028807) (lf 56630151028807)) (lf 64877763379250) (lf 123155503644696)) (node (node (lf 828759099600830600) (lf 1117018059967332438) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 828759099599880230) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 126454307012636)))) (node (node (node (node (lf 286739) (lf 1026915279751938092) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 9150612004428334268512) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 999900284157935664) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 112710479093893) (lf 1035926877187522612) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680295) (lf 1130493676758532122) (lf 34638307680295) (lf 34638307680295)) (lf 14967062734) (lf 1008906381149601846)) (node (node (lf 48929945346069) (lf 126456320278586) (lf 48929945346069) (lf 48929945346069)) (node (lf 532542) (lf 1130534361642156102) (lf 532542) (lf 532542)) (lf 1126029664987136202) (lf 9150395792063801491480)) (node (node (lf 55528894275589) (lf 9150566957436944203852) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 14898937876) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 810733700605444124))) (node (node (node (lf 1597603) (lf 11543429164) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 128658296356966) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 972886383511928902) (lf 53332287348809) (lf 53332287348809)) (lf 3211569)) (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 1130507971080994852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369789635) (lf 1053954470104891403)) (node (node (lf 102814874558611) (lf 1008911876090413120) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 7305586267904576503816) (lf 14161584323) (lf 14161584323)) (lf 13503521126143398363182) (lf 1026904284635660312)) (node (node (lf 125905692565637) (lf 1035944469373567060) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 999900282413105174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16711884985) (lf 105563585773596))) (node (node (node (lf 882795696314450053) (lf 136350985551916) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12953460909) (lf 1130525561388253192) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930389) (lf 118760007204926) (lf 136904298930389) (lf 136904298930389)) (lf 83571943604235)) (node (node (lf 1450129) (lf 8412670160794827784246) (lf 1450129) (lf 1450129)) (node (lf 16711688377) (lf 1130534359494672422) (lf 16711688377) (lf 16711688377)) (lf 15369543845) (lf 14630469643)) (node (node (lf 10537353356) (lf 13690830920) (lf 10537353356) (lf 10537353356)) (node (lf 125908377247941) (lf 6051207673089068548108) (lf 125908377247941) (lf 125908377247941)) (lf 16175194349) (lf 1008889885857857560)) (node (node (lf 1450151) (lf 128657088397396) (lf 1450151) (lf 1450151)) (node (lf 129756131049612) (lf 828753601907441700) (lf 129756131049612) (lf 129756131049612)) (lf 17248821441) (lf 1053928081825906716))) (node (node (node (lf 221195) (lf 1116991671688036404) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 2007060) (lf 12148170899) (lf 12148170899)) (lf 50033282596890) (lf 10470088732)) (node (node (lf 46732801155093) (lf 128655075131446) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 138002266783818) (lf 1564735) (lf 1564735)) (lf 1974503) (lf 702645110525100056)) (node (node (lf 123155772539024) (lf 1080989262411497544) (lf 123155772539024) (lf 123155772539024)) (node (lf 98531217821735768159698950) (lf 10066509844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007219) (lf 9150611964845915668504)) (node (node (lf 1417261) (lf 15704342614) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 999900283486847014) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 136349911810076)))) (node (node (node (node (lf 1138821) (lf 8633995055385167888428) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 9150639026026098540640) (lf 7449485359) (lf 7449485359)) (node (lf 134154915848388) (lf 118759067680816) (lf 134154915848388) (lf 134154915848388)) (lf 3195173)) (node (node (lf 7526974222789667537028) (lf 8265123228703135580212) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091763) (lf 138001058578458) (lf 105015777091763) (lf 105015777091763)) (lf 794718) (lf 954868683179196480)) (node (node (lf 10268893321) (lf 131953878499386) (lf 10268893321) (lf 10268893321)) (node (lf 12953575609) (lf 16443441240) (lf 12953575609) (lf 12953575609)) (lf 15906726093) (lf 9150404799263056248856)) (node (node (lf 12148056227) (lf 123158993305676) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 828752501456273430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575) (lf 9150395794262824747036))) (node (node (node (lf 1409359877) (lf 8412724198492798189612) (lf 1409359877) (lf 1409359877)) (node (lf 35737416605713) (lf 136355146301546) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106505241) (lf 14899675230) (lf 48934106505241) (lf 48934106505241)) (lf 3227975)) (node (node (lf 1695879) (lf 136351522422836) (lf 1695879) (lf 1695879)) (node (lf 136901614297269) (lf 16845668388) (lf 136901614297269) (lf 136901614297269)) (lf 15772442819) (lf 1080980467862077524)) (node (node (lf 837755303000948874) (lf 8634085138372831739968) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235342531) (lf 96766150443016) (lf 15235342531) (lf 15235342531)) (lf 132507192090799) (lf 10201137176)) (node (node (lf 10846928735012479320070) (lf 14227783764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 8191210135125922136086) (lf 1679437) (lf 1679437)) (lf 2056379) (lf 7822338307344378200092))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (node (lf 132504104607917) (lf 1130500272888872972) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 8781650082664010203198) (lf 136354476007636) (lf 136354476007636)) (lf 83571944112152)) (node (node (lf 1812127763) (lf 1026920777310191670) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 138001997414442) (lf 1531963) (lf 1531963)) (lf 61029808365607) (lf 15435874315)) (node (node (lf 4228112407) (lf 1117009263874179144) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 693631311247785996) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 17248952497) (lf 1116976278525362200)) (node (node (lf 11879620745) (lf 1080983764853276758) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 855785095276511268) (lf 5302214727) (lf 5302214727)) (lf 3195139) (lf 8634085118581622439964))) (node (node (node (lf 1269899) (lf 8265060178308352278580) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 1130488178931875862) (lf 12550824099) (lf 12550824099)) (lf 1126021967331803290) (lf 1053936877918584843)) (node (node (lf 47832447000599) (lf 8633941019886220738618) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211743) (lf 1130511271360757822) (lf 35738356211743) (lf 35738356211743)) (lf 2040049) (lf 85772107743256)) (node (node (lf 2617548835) (lf 15435874376) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 11811553300) (lf 126457193447558) (lf 126457193447558)) (lf 2023603) (lf 9150638986443679940632)) (node (node (lf 26941055082509) (lf 8634103167064992415834) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 118758396592166) (lf 14698586323) (lf 14698586323)) (lf 3162383) (lf 8633886968994110799916)))) (node (node (node (node (lf 1204359) (lf 8265096202707324796972) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 8634112179761805312100) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 909831590682116158) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 139275) (lf 8634085131775761973300) (lf 139275) (lf 139275)) (node (lf 100617327796375) (lf 1130514567479771162) (lf 100617327796375) (lf 100617327796375)) (lf 17248821465) (lf 112159246352456)) (node (node (lf 14563877001) (lf 8633995066380284166208) (lf 14563877001) (lf 14563877001)) (node (lf 17248559289) (lf 5534653800828964536328) (lf 17248559289) (lf 17248559289)) (lf 16175177901) (lf 102264782405656)) (node (node (lf 12148121765) (lf 125358016593996) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 792716001010860054) (lf 120410282221763) (lf 120410282221763)) (lf 2039929) (lf 100066027552796))) (node (node (node (lf 2483134469) (lf 8634103141776224976940) (lf 2483134469) (lf 2483134469)) (node (lf 11215908654132681342992) (lf 1130493675550572552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 7305793463174249873470) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 1140957193) (lf 100061330079798) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 1130500274633703462) (lf 16711622839) (lf 16711622839)) (lf 55531981545509) (lf 125351037157387)) (node (node (lf 981886983751221386) (lf 9150611986836148224064) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505150531) (lf 999900281473581064) (lf 55530505150531) (lf 55530505150531)) (lf 1080995317913796782) (lf 8043735262827291246616)) (node (node (lf 11745419427) (lf 8634103163766457532500) (lf 11745419427) (lf 11745419427)) (node (lf 42336164282380) (lf 7969885235038023893014) (lf 42336164282380) (lf 42336164282380)) (lf 2105581) (lf 8043735265026314502172))) (node (node (node (lf 1368199) (lf 8412580087702768582708) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 16442818572) (lf 1466419) (lf 1466419)) (node (lf 136354476007576) (lf 118760544075846) (lf 136354476007576) (lf 136354476007576)) (lf 1116976279532273688)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 34088820293674) (lf 138004682096682) (lf 34088820293674) (lf 34088820293674)) (lf 531485236082262086) (lf 1117024658043895920)) (node (node (lf 12953297049) (lf 136347495612488) (lf 12953297049) (lf 12953297049)) (node (lf 1026937276964839556) (lf 12349177868) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974899) (lf 9150566928849641881624)) (node (node (lf 1351817) (lf 1117015860944044118) (lf 1351817) (lf 1351817)) (node (lf 7449731143) (lf 7231979450987862016036) (lf 7449731143) (lf 7449731143)) (lf 3260675) (lf 8634103132980131954716))) (node (node (node (lf 42334217805837) (lf 112162266251316) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557179428) (lf 1130500273559961622) (lf 3557179428) (lf 3557179428)) (lf 53332690034767) (lf 11543085067)) (node (node (lf 84023517546408279781031942) (lf 8412670162993851039802) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 1130525565012131902) (lf 106115691372719) (lf 106115691372719)) (lf 58830516477995) (lf 8486276976612030644248)) (node (node (lf 12013838499) (lf 16643981384) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 122058139484180) (lf 40136939708425) (lf 40136939708425)) (lf 1859763) (lf 774704902646890524)) (node (node (lf 97318390243469) (lf 126458467762266) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 118759604551722) (lf 14698569875) (lf 14698569875)) (lf 3293455) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 286725) (lf 9150449846254446313516) (lf 286725) (lf 286725)) (node (lf 129754184654988) (lf 136354072559706) (lf 129754184654988) (lf 129754184654988)) (node (lf 48384216547348) (lf 1071961172301299754) (lf 48384216547348) (lf 48384216547348)) (lf 3293461)) (node (node (lf 95118293082253) (lf 8634031088580233429044) (lf 95118293082253) (lf 95118293082253)) (node (lf 134152566751396) (lf 16845553686) (lf 134152566751396) (lf 134152566751396)) (lf 15034212570) (lf 1026919677798285323)) (node (node (lf 100065692762246) (lf 123157785346106) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015844192430) (lf 16443293766) (lf 105015844192430) (lf 105015844192430)) (lf 9224444023324234498250) (lf 810731501582188568)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 13288128532) (lf 1663051) (lf 1663051)) (lf 2007253) (lf 94568469331996))) (node (node (node (lf 1597579) (lf 981879282807259180) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603593) (lf 13154844740) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 1187979) (lf 9150611980239078457396) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 137999715483684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6778806339) (lf 1105992)) (node (node (lf 50031738740763) (lf 8412670166292385923136) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 6124994647185017716744) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 954846689523990552)) (node (node (lf 15369281669) (lf 128656551526476) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 909828289865531414) (lf 129207314800843) (lf 129207314800843)) (lf 16712130777) (lf 8265006121918684200988))) (node (node (node (lf 11074117765) (lf 9150638997438796218412) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 1130514566271811592) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 7969885257028256448574) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 11879456909) (lf 112162400469046) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 16443031590) (lf 16711622837) (lf 16711622837)) (lf 15369789637) (lf 1138774)) (node (node (lf 15944663597068) (lf 136352327729216) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289283) (lf 111059801817096) (lf 117111747289283) (lf 117111747289283)) (lf 925806) (lf 8855392002071987912728)) (node (node (lf 11879637157) (lf 9150621005030519259220) (lf 11879637157) (lf 11879637157)) (node (lf 130305886822541) (lf 972878684917268506) (lf 130305886822541) (lf 130305886822541)) (lf 17249018049) (lf 1008892084881113116))) (node (node (node (lf 9740205143286557491204) (lf 98961818452020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282405043) (lf 138001460477972) (lf 12282405043) (lf 12282405043)) (lf 50033349713947) (lf 918820090991050763)) (node (node (lf 46732801122323) (lf 125356540198966) (lf 46732801122323) (lf 46732801122323)) (node (lf 137451705688218) (lf 1130534360165761072) (lf 137451705688218) (lf 137451705688218)) (lf 16711999717) (lf 6862891440528599253016)) (node (node (lf 15101075609) (lf 15033172040) (lf 15101075609) (lf 15101075609)) (node (lf 56630687899719) (lf 8781505939988143390732) (lf 56630687899719) (lf 56630687899719)) (lf 2023669) (lf 8486529178191163850776)) (node (node (lf 58827831877675) (lf 15301640278) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 909828290939273254) (lf 14966972615) (lf 14966972615)) (lf 3227913) (lf 9150638988642703196188)))) (node (node (node (node (lf 548899) (lf 1053936877918814252) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 7231979457584931782704) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293463)) (node (node (lf 112711552835717) (lf 1053941275965440052) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 1130494776270176282) (lf 30239992635415) (lf 30239992635415)) (lf 1843297) (lf 981886979388424203)) (node (node (lf 48929945346057) (lf 9150639005135377612858) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362584112) (lf 16845979722) (lf 4362584112) (lf 4362584112)) (lf 1126030764498763978) (lf 98966247473176)) (node (node (lf 10773132750418740527108) (lf 119860458373196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 828747003898052630) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447) (lf 8043591149838238384156))) (node (node (node (lf 7158066364012550996100) (lf 8265123224305089069100) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 131956831289446) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 66526963769431) (lf 999907981276201030) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 1433739) (lf 9150639001836842729524) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1130512369127571492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789603) (lf 13690830859)) (node (node (lf 120407060603027) (lf 12885606464) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 82472499068936) (lf 15235326147) (lf 15235326147)) (lf 13503516619794991923246) (lf 1035911484024619032)) (node (node (lf 125906229436549) (lf 1053958868151484500) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478226456714) (lf 7305766419586253045782) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9445854497302812229816) (lf 954848888547246108))) (node (node (node (lf 1105927) (lf 819754093060210740) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 1130534357481406472) (lf 11879686289) (lf 11879686289)) (node (lf 123709622493337) (lf 130854635290686) (lf 123709622493337) (lf 123709622493337)) (lf 702645106632753163)) (node (node (lf 1204243) (lf 8634031089679745056822) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 138000520839210) (lf 136902151184537) (lf 136902151184537)) (lf 9003074083391570215076) (lf 15301640203)) (node (node (lf 2080595991) (lf 116554004594760) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 675616912738271244) (lf 117111747289221) (lf 117111747289221)) (lf 17248952559) (lf 1026904284635775000)) (node (node (lf 1515687) (lf 9150666041026793046100) (lf 1515687) (lf 1515687)) (node (lf 1062962225558880396) (lf 101166075953188) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1157561459784024256) (lf 10469687324))) (node (node (node (lf 352267) (lf 12080185396) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 2056212) (lf 12550856883) (lf 12550856883)) (lf 120410684874907) (lf 10469212171)) (node (node (lf 46732801187861) (lf 131953610063926) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 2007224) (lf 35738356244535) (lf 35738356244535)) (lf 2040039) (lf 8486204919017992585240)) (node (node (lf 123158188490904) (lf 1117018059967332424) (lf 123158188490904) (lf 123158188490904)) (node (lf 127007486173379) (lf 882795691481792532) (lf 127007486173379) (lf 127007486173379)) (lf 2056439) (lf 125354526933016)) (node (node (lf 26941055131685) (lf 16107044950) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7231979452087373643814) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 810742495758942252)))) (node (node (node (node (lf 1204357) (lf 9150503889449974857772) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 122057602613296) (lf 52232775721031) (lf 52232775721031)) (lf 3227941)) (node (node (lf 7527046280383705464964) (lf 9150566944242804670516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 1130507970409906202) (lf 105015777091751) (lf 105015777091751)) (lf 794712) (lf 1026926277217255488)) (node (node (lf 14563877015) (lf 136351925076026) (lf 14563877015) (lf 14563877015)) (node (lf 12953575601) (lf 16846143582) (lf 12953575601) (lf 12953575601)) (lf 15906726061) (lf 100065759117336)) (node (node (lf 15369281699) (lf 8486529206778466173004) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 90170020102166) (lf 113813212455107) (lf 113813212455107)) (lf 16712130791) (lf 98966515908636))) (node (node (node (lf 2483101701) (lf 8634085127377715462188) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446957) (lf 136355548954736) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 15973417070) (lf 66526426882073) (lf 66526426882073)) (lf 3293511)) (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (node (lf 12953526455) (lf 1130525563267301412) (lf 12953526455) (lf 12953526455)) (lf 15772442787) (lf 119855827861590)) (node (node (lf 981870491076804746) (lf 9150593972437638709312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161633475) (lf 855785093397463048) (lf 14161633475) (lf 14161633475)) (lf 131407411994831) (lf 7822338305145354944536)) (node (node (lf 10847144907794593103878) (lf 119860995244116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8781505945485701529622) (lf 42336231399437) (lf 42336231399437)) (lf 2105595) (lf 8633995046589074866204))) (node (node (node (lf 581639) (lf 7822257255745224917044) (lf 581639) (lf 581639)) (node (lf 132503030833297) (lf 138001058463756) (lf 132503030833297) (lf 132503030833297)) (node (lf 123159866671256) (lf 108864805060676) (lf 123159866671256) (lf 123159866671256)) (lf 981868287690473483)) (node (node (lf 10403111059) (lf 12214517814) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 138002265882666) (lf 34638576115755) (lf 34638576115755)) (lf 65428391780423) (lf 1080992560946429959)) (node (node (lf 6375596055) (lf 14227767368) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 828752500785184780) (lf 954875284410613892) (lf 954875284410613892)) (lf 1153054011731837104) (lf 10201251864)) (node (node (lf 1450149) (lf 1117012562409111638) (lf 1450149) (lf 1450149)) (node (lf 6375989323) (lf 12349374500) (lf 6375989323) (lf 6375989323)) (lf 3219847) (lf 9150593952646429409308))) (node (node (node (lf 1663115) (lf 8412634130898297126964) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 1130493676490096662) (lf 12550824083) (lf 12550824083)) (lf 1126020317460381850) (lf 1053936880133685292)) (node (node (lf 84022336846697872777953286) (lf 1026922976333332538) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1130512370872401982) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 136355549855972) (lf 774702703623634968)) (node (node (lf 2885984291) (lf 1117021358502264904) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 104465953177620) (lf 126457663250566) (lf 126457663250566)) (lf 2056419) (lf 128653061865496)) (node (node (lf 26391299309580) (lf 9150612001129799385178) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916739) (lf 122056931524646) (lf 14295916739) (lf 14295916739)) (lf 3211535) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335431) (lf 8412670155297269645356) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 8855473108646722584676) (lf 7449468967) (lf 7449468967)) (node (lf 4353854988144777773126) (lf 12752191550) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227943)) (node (node (lf 253969) (lf 9150593965840568942644) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 16845586458) (lf 105015642742935) (lf 105015642742935)) (lf 140752589668568) (lf 9060401224)) (node (node (lf 14564139161) (lf 9150503900445091135552) (lf 14564139161) (lf 14564139161)) (node (lf 17248559281) (lf 76974940848136) (lf 17248559281) (lf 17248559281)) (lf 15906676941) (lf 7822284261949826400280)) (node (node (lf 11611185285) (lf 8634112166567665778764) (lf 11611185285) (lf 11611185285)) (node (lf 129206375243971) (lf 855766396733571094) (lf 129206375243971) (lf 129206375243971)) (lf 8121139288) (lf 7822257242551085383708))) (node (node (node (lf 2483200005) (lf 9150611975841031946284) (lf 2483200005) (lf 2483200005)) (node (lf 11216124826914795126800) (lf 137997836435464) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865737) (lf 107764890763326) (lf 66526426865737) (lf 66526426865737)) (lf 3211631)) (node (node (lf 3288473613) (lf 981884780365283382) (lf 3288473613) (lf 3288473613)) (node (lf 136901614297241) (lf 138001058676774) (lf 136901614297241) (lf 136901614297241)) (lf 6778798148) (lf 131950455947350)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7231979435594699227144) (lf 46734412161093) (lf 46734412161093)) (lf 1080995317913600174) (lf 8265096191712208519192)) (node (node (lf 12282290339) (lf 8855464092651374805076) (lf 12282290339) (lf 12282290339)) (node (lf 5167939596) (lf 118757322850326) (lf 5167939596) (lf 5167939596)) (lf 2007277) (lf 8486457122796149047324))) (node (node (node (lf 1630343) (lf 8633941016587685855284) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 1130534357749841932) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554264) (lf 122059079008326) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 774704900767711243)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293658) (lf 138001058758704) (lf 34088820293658) (lf 34088820293658)) (lf 16040911047) (lf 16107044875)) (node (node (lf 15100780697) (lf 704584) (lf 15100780697) (lf 15100780697)) (node (lf 1630279) (lf 972878683977744396) (lf 1630279) (lf 1630279)) (lf 811091) (lf 119856968712216)) (node (node (lf 1515697) (lf 15033172054) (lf 1515697) (lf 1515697)) (node (lf 7449862223) (lf 108862657576996) (lf 7449862223) (lf 7449862223)) (lf 3293443) (lf 9150611967044938924060))) (node (node (node (lf 80999653353768227677749252) (lf 954862082821095476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557179412) (lf 1103489670912180246) (lf 3557179412) (lf 3557179412)) (lf 53332690034719) (lf 864790093561856052)) (node (node (lf 100615582834835) (lf 9150539925943575281722) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911309487) (lf 1130534361105285182) (lf 105015911309487) (lf 105015911309487)) (lf 60480320979018) (lf 9150359763266782461976)) (node (node (lf 15235063971) (lf 8486457149184428113996) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 12751192084) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 774704903586414620)) (node (node (lf 130304007577741) (lf 8855491117547673960538) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 122058139484202) (lf 1744981) (lf 1744981)) (lf 3178773) (lf 8264961094718503436332))))) (node (node (node (node (node (lf 548869) (lf 954857684640268332) (lf 548869) (lf 548869)) (node (lf 129753983254668) (lf 8634103170363527299168) (lf 129753983254668) (lf 129753983254668)) (node (lf 46734747664404) (lf 12349472816) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 112711552868493) (lf 9150539922645040398388) (lf 112711552868493) (lf 112711552868493)) (node (lf 134152768102564) (lf 1130525562327777302) (lf 134152768102564) (lf 134152768102564)) (lf 123160269373646) (lf 1053941275965161483)) (node (node (lf 1253401) (lf 9150611983537613340730) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 16845946950) (lf 1581121) (lf 1581121)) (lf 1126030764565946594) (lf 8043591147639215128600)) (node (node (lf 55528894275619) (lf 1080976068271849548) (lf 55528894275619) (lf 55528894275619)) (node (lf 50033081294923) (lf 972886377069330452) (lf 50033081294923) (lf 50033081294923)) (lf 2007221) (lf 810733699665920028))) (node (node (node (lf 1335443) (lf 1053936877918928940) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 972885284000301124) (lf 66526426882133) (lf 66526426882133)) (lf 3244331)) (node (node (lf 1187975) (lf 125356405981236) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1130500274499485732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7181492323) (lf 112159246434380)) (node (node (lf 85231410240267290920763402) (lf 9150539929242110165056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 6493929528659879837704) (lf 13356277955) (lf 13356277955)) (lf 62129856929895) (lf 83568655663128)) (node (node (lf 99517413499013) (lf 136353133035596) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314768067) (lf 12349259798) (lf 129207314768067) (lf 129207314768067)) (lf 17249018073) (lf 8412580074508629049372))) (node (node (node (lf 13221601413) (lf 128654404042796) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 16442785800) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 8191246185913173721150) (lf 66526963769369) (lf 66526963769369)) (lf 3187075)) (node (node (lf 1187977) (lf 954863182332723254) (lf 1187977) (lf 1187977)) (node (lf 136901614280857) (lf 16845684774) (lf 136901614280857) (lf 136901614280857)) (lf 15906676933) (lf 1008926169741606923)) (node (node (lf 1946320908) (lf 1035940071326974024) (lf 1946320908) (lf 1946320908)) (node (lf 125907840311491) (lf 118756383326216) (lf 125907840311491) (lf 125907840311491)) (lf 7584202800) (lf 9150539907251877609496)) (node (node (lf 12416508069) (lf 126458065109076) (lf 12416508069) (lf 12416508069)) (node (lf 129756131049668) (lf 999900282681540634) (lf 129756131049668) (lf 129756131049668)) (lf 17248952545) (lf 1026906483659030556))) (node (node (node (lf 684626317392527492) (lf 1035926877187407924) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550840499) (lf 138001997414420) (lf 12550840499) (lf 12550840499)) (lf 51683154083914) (lf 954848888546885643)) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451504287898) (lf 138001461477438) (lf 137451504287898) (lf 137451504287898)) (lf 1892581) (lf 702645109585575960)) (node (node (lf 15101075601) (lf 1035953265466703944) (lf 15101075601) (lf 15101075601)) (node (lf 56630687948871) (lf 108861046964236) (lf 56630687948871) (lf 56630687948871)) (lf 2056437) (lf 8634103130781108699160)) (node (node (lf 90067113590792198824411146) (lf 15435874390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 12349390886) (lf 16040714439) (lf 16040714439)) (lf 3260681) (lf 128653330300956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641525292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 8634112177562782056544) (lf 3288719399) (lf 3288719399)) (node (lf 134154915848402) (lf 104465416306736) (lf 134154915848402) (lf 134154915848402)) (lf 3195163)) (node (node (lf 112711552966797) (lf 1116991671688151092) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 137999044395034) (lf 34638307581975) (lf 34638307581975)) (lf 6510329944) (lf 1116994971498381370)) (node (node (lf 48929945329673) (lf 128655343566906) (lf 48929945329673) (lf 48929945329673)) (node (lf 532528) (lf 1130525565817438282) (lf 532528) (lf 532528)) (lf 16175177963) (lf 8412535036313332006936)) (node (node (lf 10773348923200854310916) (lf 8634085144969901506636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 738672805079711766) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679) (lf 8486313007608072929308))) (node (node (node (lf 1089541) (lf 8634058105779951190060) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 13557497930) (lf 53332287348761) (lf 53332287348761)) (lf 3309873)) (node (node (lf 1695883) (lf 128654940913716) (lf 1695883) (lf 1695883)) (node (lf 12416639157) (lf 1130514568150859812) (lf 12416639157) (lf 12416639157)) (lf 15772475619) (lf 116554004594699)) (node (node (lf 120409073885339) (lf 119859653066816) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 84671522357256) (lf 13624729795) (lf 13624729795)) (lf 132507192090855) (lf 1053925882802536472)) (node (node (lf 8412526040113556504708) (lf 1080980466318360660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058123378647646346) (lf 104463671476246) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056427) (lf 1053928081825792028))) (node (node (node (lf 73735) (lf 7822239241346715402292) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 1130493675819008012) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026649) (lf 8191327250706466537534) (lf 136903762026649) (lf 136903762026649)) (lf 83571943997464)) (node (node (lf 1543675923) (lf 116560447045686) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 16845832234) (lf 16711622809) (lf 16711622809)) (lf 1892455) (lf 1053968763756265479)) (node (node (lf 4228112411) (lf 1008922871206674504) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 6493929530858903093260) (lf 125907840311429) (lf 125907840311429)) (lf 16175194289) (lf 1035911484024733720)) (node (node (lf 1368201) (lf 131955623329876) (lf 1368201) (lf 1368201)) (node (lf 129756131000460) (lf 891802890870800420) (lf 129756131000460) (lf 129756131000460)) (lf 3162371) (lf 8634058096983858167836))) (node (node (node (lf 614411) (lf 7822338320538517733428) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 138003608223764) (lf 12282388643) (lf 12282388643)) (lf 1126021967331868874) (lf 918828887084204043)) (node (node (lf 83417800140907063963435012) (lf 136351656640566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738356244527) (lf 2056376) (lf 35738356244527) (lf 35738356244527)) (lf 1974501) (lf 8633778871607937433624)) (node (node (lf 123158188490896) (lf 15301640264) (lf 123158188490896) (lf 123158188490896)) (node (lf 113263053914246) (lf 11006148628) (lf 113263053914246) (lf 113263053914246)) (lf 2023651) (lf 9150620972045170425880)) (node (node (lf 26941055131661) (lf 16643981398) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 107763280150566) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 7527082324569524437036)))) (node (node (node (node (lf 1335429) (lf 112161729380396) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 131956428636256) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 882809992917844030) (lf 52232775720983) (lf 52232775720983)) (lf 3309861)) (node (node (lf 7527046286980976582794) (lf 119858847760436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015777091735) (lf 1130511268944838682) (lf 105015777091735) (lf 105015777091735)) (lf 15101321433) (lf 1116998269764829248)) (node (node (lf 119309428007063) (lf 12885491776) (lf 119309428007063) (lf 119309428007063)) (node (lf 17248559295) (lf 16846274670) (lf 17248559295) (lf 17248559295)) (lf 16175177957) (lf 7822257240352062128152)) (node (node (lf 125905692565667) (lf 8634103159368411021388) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 7010510428015306260502) (lf 120410416455883) (lf 120410416455883)) (lf 16712130743) (lf 819740899860201500))) (node (node (node (lf 4630585349) (lf 9150593961442522431532) (lf 4630585349) (lf 4630585349)) (node (lf 62125695672337) (lf 1103464381204840456) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332425) (lf 999917876880851032) (lf 53332287332425) (lf 53332287332425)) (lf 3162443)) (node (node (lf 927837190414745734) (lf 864791188845625398) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 136902151184567) (lf 1130534359360454692) (lf 136902151184567) (lf 136902151184567)) (lf 8634112179769926238370) (lf 119852807929867)) (node (node (lf 981886983818403978) (lf 123158187999296) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8338874188302428700867) (lf 12349145096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411994799) (lf 8412634115505134338072)) (node (node (lf 10847144912193109417990) (lf 9150593983432754987092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5167988804) (lf 107762206408726) (lf 5167988804) (lf 5167988804)) (lf 2056429) (lf 9150503880653881835548))) (node (node (node (lf 1122439) (lf 7527136372163099492404) (lf 1122439) (lf 1122439)) (node (lf 16174817457) (lf 1130507969470382092) (lf 16174817457) (lf 16174817457)) (node (lf 1117015867454554264) (lf 118760409858116) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 1008889888475185176)) (node (node (lf 12013723795) (lf 8634058111277509328950) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 2056234) (lf 34638576050203) (lf 34638576050203)) (lf 65428391780391) (lf 1117021359777448042)) (node (node (lf 6375858207) (lf 123151745466440) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 101164465340428) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974947) (lf 8412697165899917639704)) (node (node (lf 12416491657) (lf 14630469718) (lf 12416491657) (lf 12416491657)) (node (lf 7449731147) (lf 972878685588357156) (lf 7449731147) (lf 7449731147)) (lf 3227907) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 8633995059783214399540) (lf 1155085) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1130494776001740822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1826911) (lf 1116987274648551468)) (node (node (lf 84023517438318590189256710) (lf 12482838586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405495) (lf 1130514569895690302) (lf 106115691405495) (lf 106115691405495)) (lf 1925227) (lf 7822194189957278826520)) (node (node (lf 2886000675) (lf 15704342600) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1507348) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056371) (lf 136349643374616)) (node (node (lf 24741830492172) (lf 125358956118106) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916691) (lf 101166881308714) (lf 14295916691) (lf 14295916691)) (lf 3244303) (lf 98967589650476)))) (node (node (node (node (lf 1597575) (lf 8634031084182186917932) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (node (lf 4353854988144777773078) (lf 972881985465417790) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3260711)) (node (node (lf 253963) (lf 123157382692916) (lf 253963) (lf 253963)) (node (lf 135802505322663) (lf 1130525562596212762) (lf 135802505322663) (lf 135802505322663)) (lf 1859683) (lf 119855827861576)) (node (node (lf 972878684850667656) (lf 112163071557696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231119024) (lf 101164196724744) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676909) (lf 864774697110732824)) (node (node (lf 15369347237) (lf 9150621000632472748108) (lf 15369347237) (lf 15369347237)) (node (lf 129207314784459) (lf 96767089967126) (lf 129207314784459) (lf 129207314784459)) (lf 991350) (lf 9150422815860589019164))) (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (node (lf 91882494649641645491191824) (lf 138001058430984) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972287513) (lf 7969876249829001691198) (lf 48933972287513) (lf 48933972287513)) (lf 3244399)) (node (node (lf 3288473609) (lf 1053942375476953142) (lf 3288473609) (lf 3288473609)) (node (lf 12953526453) (lf 1130507971215212582) (lf 12953526453) (lf 12953526453)) (lf 6778798116) (lf 136348502523990)) (node (node (lf 15944730714125) (lf 8634112159970596012096) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 104462731952136) (lf 55530505183301) (lf 55530505183301)) (lf 1080995317645164718) (lf 8412670144302153367576)) (node (node (lf 12282355879) (lf 9150611997831264501844) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 909811792090578970) (lf 130305886871749) (lf 130305886871749)) (lf 140754267570412) (lf 8634031075386093895708))) (node (node (node (lf 1122313) (lf 9150449850652492824628) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 137998775795732) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 8191327255104513048646) (lf 1794139) (lf 1794139)) (lf 810733703893778460)) (node (node (lf 945853788618670227) (lf 8634103147273783115830) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 32438948806682) (lf 1130507971886301232) (lf 32438948806682) (lf 32438948806682)) (lf 16040911015) (lf 16643981319)) (node (node (lf 12953297041) (lf 1117012562409111624) (lf 12953297041) (lf 12953297041)) (node (lf 47833655337027) (lf 7231979437793722482700) (lf 47833655337027) (lf 47833655337027)) (lf 811059) (lf 8486511163792654336024)) (node (node (lf 1450121) (lf 1053967664244621398) (lf 1450121) (lf 1450121)) (node (lf 13893198023) (lf 118758262374436) (lf 13893198023) (lf 13893198023)) (lf 3318163) (lf 125354795368476))) (node (node (node (lf 81000833945388945089052676) (lf 8043735278220454035508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557064724) (lf 1130512368188047382) (lf 3557064724) (lf 3557064724)) (lf 52232909938767) (lf 918833285130780683)) (node (node (lf 83573018345606) (lf 116560715481146) (lf 83573018345606) (lf 83573018345606)) (node (lf 105565935583414) (lf 16443277380) (lf 105565935583414) (lf 105565935583414)) (lf 60480320978986) (lf 94568200896536)) (node (node (lf 12013854883) (lf 8634031101774372962380) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 999903577189629972) (lf 48933166948361) (lf 48933166948361)) (lf 9224480056518695862450) (lf 8486276978811053899804)) (node (node (lf 130303739076749) (lf 9150639022727563657306) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 882809985133166634) (lf 46734814781461) (lf 46734814781461)) (lf 3195157) (lf 8855256905078282829868))))) (node (node (node (node (node (lf 286731) (lf 94563771940908) (lf 286731) (lf 286731)) (node (lf 1062946280693858444) (lf 8855464099248444571744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48384216432660) (lf 972878686393663536) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1130534358420930582) (lf 1499191) (lf 1499191)) (lf 15034212558) (lf 12080701492)) (node (node (lf 13745439023113) (lf 125356808634426) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362584112) (lf 1130525565549002822) (lf 4362584112) (lf 4362584112)) (lf 1126030764565946570) (lf 8486313005409049673752)) (node (node (lf 55528894341157) (lf 13690912844) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 14496235540) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495) (lf 7527082315773431414812))) (node (node (node (lf 1597587) (lf 1080958476085805100) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 9150639029324633423974) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 13289062470) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 1433745) (lf 9150620987438333214772) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 138001058660388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15772459235) (lf 112155958018059)) (node (node (lf 85232590831888008332066826) (lf 116561118134336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 828744803935240200) (lf 13624713411) (lf 13624713411)) (lf 110620845065368920025317422) (lf 1008889885857742872)) (node (node (lf 125906229502117) (lf 1008922871206690900) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 972878684648833046) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17249018041) (lf 9150449837458353291292))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (node (lf 16174686383) (lf 16845438984) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 7969903271426765963326) (lf 66526426767385) (lf 66526426767385)) (lf 3219847)) (node (node (lf 11879456905) (lf 8265096208204882935862) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 1130525563401519142) (lf 12953526425) (lf 12953526425)) (lf 15906676901) (lf 1053962166686400519)) (node (node (lf 10537361549) (lf 1117004865827602504) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 122054918258696) (lf 125908377182403) (lf 125908377182403)) (lf 925744) (lf 116558433779736)) (node (node (lf 1368229) (lf 9150639019429028773972) (lf 1368229) (lf 1368229)) (node (lf 112713499443340) (lf 8191210137324945391642) (lf 112713499443340) (lf 112713499443340)) (lf 17248952513) (lf 1035913683047989276))) (node (node (node (lf 106507) (lf 1053941275965325364) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 138002265882644) (lf 12148170915) (lf 12148170915)) (lf 51683154083866) (lf 1026906486276390940)) (node (node (lf 46731190542357) (lf 9150639002936354357302) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 138001998348358) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16712081639) (lf 7822122132363240767512)) (node (node (lf 105563586494608) (lf 1053967664244621384) (lf 105563586494608) (lf 105563586494608)) (node (lf 98531217785703672605851654) (lf 101165136265236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007267) (lf 8855464059666025971736)) (node (node (lf 90068884478223274941366282) (lf 1117021358502264918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 972878685722574886) (lf 16040845519) (lf 16040845519)) (lf 3293449) (lf 9150666010240467468316)))) (node (node (node (node (lf 1106053) (lf 11543314476) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 126458870415456) (lf 4228259887) (lf 4228259887)) (node (lf 134154714497220) (lf 108863462883376) (lf 134154714497220) (lf 134154714497220)) (lf 3293467)) (node (node (lf 6346382602072256233604) (lf 12080300084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 1130500273828397082) (lf 65424633159703) (lf 65424633159703)) (lf 6510329944) (lf 12482723851)) (node (node (lf 48380189523988) (lf 9150666026733141884986) (lf 48380189523988) (lf 48380189523988)) (node (lf 106115691389105) (lf 1130534361910591562) (lf 106115691389105) (lf 106115691389105)) (lf 15906726117) (lf 8486322012608304431128)) (node (node (lf 11611185315) (lf 9150593979034708475980) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 6493992586751244533782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647) (lf 8633886960198017777692))) (node (node (node (lf 872488965) (lf 119858310889516) (lf 872488965) (lf 872488965)) (node (lf 62126769446959) (lf 131957099724906) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882121) (lf 14497022040) (lf 66526426882121) (lf 66526426882121)) (lf 3309887)) (node (node (lf 1433735) (lf 131953475846196) (lf 1433735) (lf 1433735)) (node (lf 101717107974297) (lf 16443015204) (lf 101717107974297) (lf 101717107974297)) (lf 15504007363) (lf 981901273039798283)) (node (node (lf 120409073868947) (lf 8412724209487914467392) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 91268592222216) (lf 14161600707) (lf 14161600707)) (lf 132507192090831) (lf 1116976278525247512)) (node (node (lf 1368103) (lf 1117009263874195540) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 7969849206241004863510) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056411) (lf 10469572636))) (node (node (node (lf 188423) (lf 8264961099116549947444) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 137998104870924) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930329) (lf 8781623061066245931070) (lf 136904298930329) (lf 136904298930329)) (lf 954846689523597323)) (node (node (lf 1812111379) (lf 1008906378532274230) (lf 1812111379) (lf 1812111379)) (node (lf 9150449853405433594008) (lf 138001460477994) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 61029808365639) (lf 1053968763756265483)) (node (node (lf 6375596059) (lf 1053958868151468104) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 82472767504396) (lf 125908377182341) (lf 125908377182341)) (lf 16175177905) (lf 1053925882802651160)) (node (node (lf 12416589989) (lf 136353669906516) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 828759099465662500) (lf 1695823) (lf 1695823)) (lf 3187075) (lf 119857237147676))) (node (node (node (lf 1155211) (lf 918833285802065972) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 138004682096660) (lf 12282388627) (lf 12282388627)) (lf 1126021967331868826) (lf 94567060389932)) (node (node (lf 83418980732527781374738436) (lf 864793387868880954) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356244511) (lf 138004682702958) (lf 35738356244511) (lf 35738356244511)) (lf 2040037) (lf 9150287705672744402968)) (node (node (lf 123158188458128) (lf 1117019159478976584) (lf 123158188458128) (lf 123158188458128)) (node (lf 1035941177349128326) (lf 11140382740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023635) (lf 126454038577176)) (node (node (lf 24741897609229) (lf 123159932829786) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 108862791794726) (lf 6107619411) (lf 6107619411)) (lf 3293453) (lf 8412526040109193527340)))) (node (node (node (node (lf 1597573) (lf 954857684774584364) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 136354475212896) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 891817192172601406) (lf 48934106488855) (lf 48934106488855)) (lf 3162407)) (node (node (lf 7527046286980775231620) (lf 8412724202890844700724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841255) (lf 1130512368456482842) (lf 105015642841255) (lf 105015642841255)) (lf 17248821471) (lf 12885426187)) (node (node (lf 12416393353) (lf 7822338327135587500096) (lf 12416393353) (lf 12416393353)) (node (lf 12953526449) (lf 1130534363252768862) (lf 12953526449) (lf 12953526449)) (lf 16175177933) (lf 9150422813661565763608)) (node (node (lf 125906229436579) (lf 9150611993433217990732) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 91269531746326) (lf 129206509478091) (lf 129206509478091)) (lf 16577781943) (lf 9150404801462079504412))) (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446929) (lf 1130485978969063432) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769429) (lf 1071975470918910040) (lf 66526963769429) (lf 66526963769429)) (lf 3195211)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 137999849701414) (lf 12416639129) (lf 12416639129)) (lf 1876069) (lf 123151745466379)) (node (node (lf 8043618171440365453450) (lf 8634103152771341254720) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 972878683709308936) (lf 1613893) (lf 1613893)) (lf 1080995317913796814) (lf 954846689658306584)) (node (node (lf 88859811120685952352403462) (lf 123159530176596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167988748) (lf 108861718052886) (lf 5167988748) (lf 5167988748)) (lf 2105589) (lf 112160655638556))) (node (node (node (lf 1237127) (lf 8265006135112823734324) (lf 1237127) (lf 1237127)) (node (lf 8855301943827497320592) (lf 1130514566540247052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136354006204568) (lf 122058944790596) (lf 136354006204568) (lf 136354006204568)) (lf 1035911486239457304)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 138003608223786) (lf 32439015923739) (lf 32439015923739)) (lf 61029808136231) (lf 15704342539)) (node (node (lf 10537345169) (lf 128649974693960) (lf 10537345169) (lf 10537345169)) (node (lf 1026937276495052932) (lf 828759097855049740) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974931) (lf 8486484142194890063896)) (node (node (lf 1515685) (lf 1053965465221333078) (lf 1515685) (lf 1515685)) (node (lf 6375989319) (lf 999900283352629284) (lf 6375989319) (lf 6375989319)) (lf 3252619) (lf 8486529180390187106332))) (node (node (node (lf 42333143932933) (lf 9150503893848021368884) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482805) (lf 137998775959574) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 1116987274916986924)) (node (node (lf 84023517546404981246148614) (lf 7822338323837052616762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691405487) (lf 16845881406) (lf 106115691405487) (lf 106115691405487)) (lf 61030076604459) (lf 774702704563159064)) (node (node (lf 11208532131) (lf 16107044936) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 118759604551700) (lf 48933166964805) (lf 48933166964805)) (lf 1859795) (lf 6641602571436743295004)) (node (node (lf 26391299260428) (lf 8634112174264247173210) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698569923) (lf 1507370) (lf 14698569923) (lf 14698569923)) (lf 3260687) (lf 819749695013699628)))) (node (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 11879702695) (lf 9150639028225121796196) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 999903583229689918) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 385055) (lf 8486529193584326639668) (lf 385055) (lf 385055)) (node (lf 135801968320663) (lf 1130534358689366042) (lf 135801968320663) (lf 135801968320663)) (lf 6913040483) (lf 123154362794056)) (node (node (lf 1269787) (lf 954868679890862144) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9126969352) (lf 1597507) (lf 1597507)) (lf 15906480301) (lf 105563317338136)) (node (node (lf 12148056197) (lf 126457528238156) (lf 12148056197) (lf 12148056197)) (node (lf 120410416439491) (lf 855785094336987158) (lf 120410416439491) (lf 120410416439491)) (lf 8121139288) (lf 102265050841116))) (node (node (node (lf 11074084997) (lf 9150620983040286703660) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333678096) (lf 1130507969201946632) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865689) (lf 8781532989073698357310) (lf 66526426865689) (lf 66526426865689)) (lf 3285391)) (node (node (lf 9731940489) (lf 12214403126) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184565) (lf 1130512369261789222) (lf 136902151184565) (lf 136902151184565)) (lf 55531914428452) (lf 1106006)) (node (node (lf 1946370068) (lf 126456722931776) (lf 1946370068) (lf 1946370068)) (node (lf 55531042054213) (lf 107761266884616) (lf 55531042054213) (lf 55531042054213)) (lf 1076488969238724782) (lf 8486457120597125791768)) (node (node (lf 15503646887) (lf 125358553464916) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 855785094605422618) (lf 112713566560397) (lf 112713566560397)) (lf 17249018097) (lf 9150539909450900865052))) (node (node (node (lf 9739988966106397196292) (lf 105565196386356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187603) (lf 137999849668628) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905995) (lf 122060286967896) (lf 52232909905995) (lf 52232909905995)) (lf 810733698323546123)) (node (node (lf 29138736029715) (lf 8855464076158700388406) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015911276699) (lf 16443113520) (lf 105015911276699) (lf 105015911276699)) (lf 15503777959) (lf 16643981323)) (node (node (lf 15100780689) (lf 14630469704) (lf 15100780689) (lf 15100780689)) (node (lf 47834058006599) (lf 104463000387596) (lf 47834058006599) (lf 47834058006599)) (lf 679987) (lf 9150593950447406153752)) (node (node (lf 1515657) (lf 1080989262411497558) (lf 1515657) (lf 1515657)) (node (lf 14966972619) (lf 122056797306916) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 8634112140179386712092))) (node (node (node (lf 81000834017446539126980612) (lf 8265096207105371308084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1098979476296319140) (lf 1130514567211335702) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 123710025195727) (lf 954862082686615563)) (node (node (lf 819738705199775878) (lf 12482953274) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565935583406) (lf 16845930564) (lf 105565935583406) (lf 105565935583406)) (lf 58830449360938) (lf 6862999526919656341528)) (node (node (lf 15235080355) (lf 8855392030659290234956) (lf 15235080355) (lf 15235080355)) (node (lf 48383411142724) (lf 891820483057057812) (lf 48383411142724) (lf 48383411142724)) (lf 2040053) (lf 8633850931400998748188)) (node (node (lf 96768634421388) (lf 128657491050586) (lf 96768634421388) (lf 96768634421388)) (node (lf 48933972254741) (lf 12751192106) (lf 48933972254741) (lf 48933972254741)) (lf 3227925) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p21662 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c23184f70c6e2b1c67d8abf09a6133c27b82d688c7026c1c884f70246135426882d78d8e118c2b082d718f91b1e2d785ad13fd18de2d785ad19fd0e4604f8ceb0246026c5708211052616c42d785ad156e2a3402884d715a2324c67d86cd15a62b5c1ea814f08c202842f885f30bea173c2e985d70c4e18dc30d839103620a1c17e8305047e14944ff43918b5a16bc26b8ad119262b4c1ea85b50b66002c1c885250aa628021c6c043011d048e04f809b15c2084414985af0b5a048c6498cfb0d8e2adc56b8a8d15a60f6c03686cd00a233ec56b85b1029e0e340508cc50bea0c142eb82fd0c360a1c0da46cd80ae02dc05e80bb14763404527438d99f62b5c230814f00da014404f81e9071a028405b80bd017628ec5278cfd0fad0e360f4806d00a216c42f985f50ba6175c30686370c3606d40d982870012002c65e8303024e0e34055813b076201e404a8a4e8d8f048c67d809f01362b8410882930d9a27dc27b8a4315161b1c5634a4380d601440ba8d0303ce18644fdc6470c451b1e04d829315c2048c36689f709ee0f5403582110b6a16bc2d6814f08c21b1c416820103ae07644fd80a10bea175c55d861b1a0527ee05e8a3c93ef01ac67d85ad0b5e324c04f805715322b04586814f02ea0f6c65880b7017a02ec5218d0114ad1b4e01e80648d9b01ac67d85ad0b5e324c04f82110d9a08d43698a9915822c340a780511a060f6c66346d38b5e16b427b8b130da6014468886c68da70f5427b86d30bae186c6818ac48da718f429546cd99f6027c1088d0f07aa13dc293863d0bae186c3668ac700a2340a366c5af0b5a1b4c27486cd1a2627da369c5af0b5a1b4c4fd8d139a0634462308a8a9a1f16b42d78d0d99262c2a67dc3e319f5048e14985730ad6138456a81231a1716b468581e31451048e04f8a9b0b6a2b54686820100d60a4c2b5857309c2026c57085af1a162b14582817507b207646608cb1024627e2686c2930ad615cc27088408faf01bc01e808e8efb1df43c681870fad342e2d8890899fb015c67e8d09807a0522677c3d507b22c022eec6170c3e173c2ee85df0c6633ba683c5f5014133be67780609a0b190c3184d0382ea06ca680c03d19f933fe23089fe99fb0444032409f80e2027a67dc5af091133e606580d119722a3267bca9719262a62000c05f000203ca11ec23d014133d603d82390bd6191c3144cf38c86181a678c6070c8617d211ec5f9047a18b62ee862c94e333c454e815314e133c60a5814f150933be002836699d701a40358a8c998302f45234293844a16c4181829315d929e66608ce503d62a3c0a58a7899cb2a340a58a76998329cc0a58a888c0b19143024ae380be028466085de83ab106407c409b8136337c571409b83aa026c2da8cd1845a0802658c20d00a216c40508cc50bea0c142eb82fd0c360a1c0d84a4b999a0c1414382fc852b334430b41d599d60a1c672809b03f22b8c0ea8a4b017a013456c820b0b6232c417f8225159229bc66680310c2e173c2ef805f15de041c14a8a8699db051c66d4ceb8b6232c417e41d583aa2bba674c6450c2d339604d8cdf19c9339e323860c99cb16d41014ce387be1222670c6470be5337e2d88cdd84420c4c17f409b81362bba66dc5b10b5e335e03881348137026c04e4ab58b9e177c02f409d8b620c4417f409b8b62027405380ab15b2026c1108ae303d62ad40f68a5b0086023c1128ac9050e0a54543814719ad3366304863f0c39335e54f80d10296014453781d51496041c01880bd19ab03cc02f8cd38c0a334632285de9977191c2fe409b813632c61888aee813716c417e8cb10b622b6417f822505fa026c2ba856b150e0a9c65d82b9056e212463886fc9977334406580d11975334602785b105fa0bfc1438209044a03e4564860b02ea06c4667c5dd0c3d332625084fa998f187c05085dd0bf1027e2d885af198d026e04d8a9f02962a1c57785b1052a027618882fc8137027404d85b10b5e01c409a813b028e29bc52d803700f617ac2e98629013e026c2d88cc905fe0c14189823915c533360ba81b0999316bc05580b31992332e2448b16999316c42d78153029e2a1c54f8cc781a604e2662c239198702843138cc18c8a17c265fc5af0b5a0f5c1e98b0919262c3a65ec5b1014e0c0a65dccb9153d32460d08c90997316c42d78cb780e204e265ac5870b3932ce217882899630a545774caf8b6208a417f417f82fa05fc2be4cad8b0e166a655c121027d098e2c28262995308b4183459f8856167a653c3eb080532962c683630835098e131828099470bfc0598486994316542bf85c3056a16aa64fc57f04ca0b1414042e38b620b8a64ecc9b0af915262a485bc9937009401384b4883b164421680f10839326628d83490789325e2118c9587d61002649c07307ba0cb41d74c918b0a0af413f4c8f8c8a189a172c5b105c93236054816886db016c1b64c8b8c7e1822644c0ad016200aa0bdc17902f615f2643c05b07ba0db2642c3e70169320e062811102d1320606280550232019263fc0a502d931f62d685b1121931ee111853c98f317242de436f80b60c941b74c778712119263ac51f0b7931ce1c4846898e31624219859e98df036c0994c6d8b16167a635c3f307ea00aa634c59f0ab209e2633c2330a8d319613082eb05b1318e23b83ef08c9) (q (ReplayFast.packedGroup 6 0x2bcc57c8c9308c22bd2526c10701e918a604e8629153d18be10a862e80c302842f886450bbe013401a837900c1292e20c80f8949333bc58483d1161d28ee2f880a094731b3c1078ace93ef16bc2d683d307ae33da10ec9f70436087455e49f79592086457d462189ae188249eccc703650e361c6861e91e30134019805e908f013457146cf842a082c56e45eb809a17aa366c03114bd08c62d785ad046118be10e8ad88c430de41b3453f89ba14fa305c04d000218e430f81b10012000c66a4001809a179c30580008bdf0f6c65f45eb956a17c2179c00d014233842e840fd80ae03f20a6c14d00d20bca2a6c2230a9a14ea179c2f3024a18bc31c860e8bd30b5c2f645db87de11dc233456584420bfa0f2c06b03c90e3631c85ee83f301bc06181f90719149e31c85da85a70fb421f8402826b097413d409d85a6149c04e813515350756274853e838b077c51f41358aca075456e85af0b6204d4676813b14aa298c03380bb006e01ec2f486450c4229540338add159e082c0f3817502e62af455481c515c9075604f85b30b6a075436686cf0bd60c7467681d7040d1b362ba856b0b6a0aac15281c504021b3a0eac5750ad616d436786cd0556075415246cd860a1b3463e47d78c42323c11c45eb8b5a16c42f546d384ba0b72339c2b3063917ae36688f08acb16d42d6806f040619ca04ec52705a6027454d41d5838a080204ec6c70aea15ac04f8565013a0a9c0ea8ada8a4f0b4c29386c70b5a16c4422824905fd149e63e85750ad617ac54986cf04921b340ed85268d9f16b442246cd8b5a1b3417589408d9b16b447445eb83b6027c2d685eb049221122f5c5ad128215d42b582a518fa16b457282eb11d10b4e1698c7c8acb16c4363830285a7159417482d305ba0984546809f0d99149e0e482a285a70b4c29381d71521149e54481eb151e076c54842d385a60ba42d686d305d625042f586cf062e33b42938a5103de2a92367cced14a607bc55345eb8b661b3c0c185ad0bd51b4e04f82e90d991b3e0e9831c8d9b15d42b585ad11d20a940e582aa8acb15942ba85ad05b6098412e88e9115a0ab414046c7845218de11081228bfb17f432385e08c532a3427b8a9884830fb42b0423d8b5a188a0eac22d024608a42d685b1195e0c141818287037e0a6c29c853f0a820f941f381c7039a330454182410c56190c2ea860703aa082c11e41d5809e2b5c5688cf902a6075211ec04f045216b429f83e707ca0f84035823d14e2054c65c8b0714922acc58680cb02e600cc191800c84630f5c1e982308c4714fc274853a847b16b429c853f0a820f3c11e460d84ba09e22f1c1e70142338431145278a4e1b3452745dd8b5e16b45698c9315a1175e321861a8ba729dc5308a3b0b9f041c079452783e207b455142d78c86178a145c0510d8d08c65608c93157d03e602780a119e203e2093c5af08321224563412385ae2bb40eb81270b5e16b468681df1562049c585809b15c2048c54182310b6a16cc14584d70a4a154c2da820115a207ac423428b95c233040b88051013608440d986170b9e177c1458a410066017c0838a6489ab0c9c1e6428b81360f6452380730b5e16b42ee837915fe027419380b3075d08c6093812301362b8410882930b6216bc2d685750ad608c417e82a709aa0a2c53a8a7f1926075c53e8a7309ae07ac521428b85ae0a4c2b585ad0b5e026c57081270b6208c417e82870aea048c15384d5009e149c649806b042205d466686190ba6188c0f381eb03da077c0eb8a4d155628e467683d9017a29e4145452780d608445608175199a18642e9862303ce07ac0eb8aac89ab29dc569804f0b620bf4143809b042216bc2d685730ad601cc64984e109aa02cc1d78ab715a2009c1ec84d7197224f436781b519ca186c2eb85f50c7a028411b852689ab16c417f423184620c445664231824e0c4457482930622026c5708abb0ad615cc2d685af192613841088ae709ae342c521412795da0c4426a8637024e05d404d84f700a201b457082110b6216b417e8287199a18642e9862303ce08c44a044d58136049c27b84d515da18dc1ea806d15c20844145814b0c1a07ac0f681d7151233b4526460d82ea01442d881e70c42188c2e785d30c4e18645258238851705d402882110b6216b465880a103d617d42eb861b199a0a1c14582fd0bd70af413c88ac824f026c570812300da0f5431b8aed09aa1f5c36985eb19f2014410885b1013a0c4405380b305fa0adc0b3813b024e33b452781f10c51049e03685af19ca2a3405085f30ba61834093846109122b5a369c0b7017a02ec51d8a4f00aa045c36945eb93ee17ac67249f7996205c4314c1d7154517ae5308cdb0276014410885b10b5a0c4467682fd149e0a1c01b807b0bd217ac2e785d30c2e18a40da823b0a4a21123ebcaed0b6a075c10044d595da026c0918ae114ee16d42d684f703ae29cc10084d48d9b07ac5264637852618dc55d46c78062017a31bc09b05262b8455b84f70b6a16b40eb8201154213560f5884489a716c42ba856b013a0a9c18144d19582135c580412382460b5a267c6470bd50e46661823a85af0a4c562412381360a4c09182d707222b842d785ad099e324c4fb81eb155a075c57444cf8136135c58244638b5e16b45458a9909ae324c54b42d7813e2a6c04d83910246) (ReplayFast.packedGroup 6 0x2c3202ec0010c5216bc07c81b7013e18bc026806d00ba02841e783d307aa332a02ec061013a017402685f10c8a177c09384f70bf22982093c5f10c8a177c02685f914dd01765288a868003017429f805d042a01742d7848901f2017411f809f036e08240268001156e1b3453a8a5f158e01ac083823115c5000607c805d024e08fc038809f036e16bc2d881390032009c1048289043e0dd411e817500d6013426686211a060f4c30f8a8514da18e414681070001087e53e821f14c90a26530821f14ed08fe10480610b5e2a64545848900c22a340ba809d09f201b454780bd009a16bc2d685b106062a744fb893d014218842fa85370c86150430d8391199a078c2c782891202117c2b0412780ba14fc02e85cf013e085407c81b70412049c560823d94fe299c10fc28d020e182a10ac0610b5e122418141b799da08f2093c32307a201b410485af0b6201c409c80cb013e013405085f10be617d432286470c86177c2e886070c3606dc10a8a7514be049c52642158b5e16c403881390196027c0268175001a00c452e828d199906de04f8a6114ee06dc55b405d8b6202cc05685af0b9e04e4012809f0162017426e8214843b1b3c51c8aca842b15d42b581c103960a9202ec5b1015a16bc07c85cf0272032c04f806107ce0c0c11f83cf009a082402e806b014217c432285df047e2b145418a6b036f041c14540f995ee08542d785b50b5a0b5407c821f0a9a18a403983ab075e2a4431b40f985aa01842d785ad0b6203e40db807319260ebc54b8027027106de07c8215043a0b542d785750ad618a404f854d055612242d785b100e204e4065809f00c20274026830306b60f642ee8ac114fe299c0ba828d020e22cc07981e30c121ffc31f82450c3a23ac29281b687b316bc2d880710272032c04f8061013a013403683d509ee2adc5308a77020e0a3407986090c7e17dc05080b906cf33b4527435b80c20c0c2d785b100e204e4065809f009a2b6458b85d300d617bc304863f0bee292c05040f985aa16bc244856b042a15cc1ad84e1043a0b54030804d0b5e16b418180f9070601cc1d78027063e0c9c65c8a95153e118c1bc83d906ce1b4431886430bea08fc05040f98ad608542b9835b09c20874030809d0aea29242e7809f0556185c03580f909ee1344586862714fd03e62d785b100e204e4065809f00c20c0c5438a5715920a3407c8a4b8172292a2a6c5af0b621532314c0610c510b560e482d48b9f018454d42d580c20b5418180ad042a16bc2d685b1043a298c54d809f0272032c2e78c931609173e11f85ce85ab018404e82d507be2c2c27b8ad494c715ac10a857306b613840308b1515362b1458984d7013e2a0c313c41913c9185e2b5857306b6138431386168b9f0f3c030809d009a017403580a10bea190c30385d309ee2b0453f85cf14cd174e0268a8714de173c564405d879e013402e8ad3156e29dc036828d014233c42e94a5b82a22a1c53f8a5189ee29da2e7c28d0b9d292e6768a5a8c4f2b6426b8ab68c2f2adc53b828d11c9085610a8af68a9b01c409c801914a1085611f854d00c20f9c18183e5079e02b456a821500d601342d785b1014217c42fa86450c86177c3038617153629c404f81391506032c311c419149a29aa30bc061009a2a5c04f8a7d14ca17e6018810700bd0c0e0a88155150a027c54e406180c208fe05e8ae103b62bb2030ca6300c2048c11f80610b5a0f3c114862285370adc151423f94c601840918061151216c4114830315aa082c11f828700d22b1414d853f150629e453880d10296292a11fca8915aa082c03085b104520c0c14382ff060a01a402685ad199a187c30b86390c8a17e431380a1047e053c2a08a710a752a265318ae094f30f945824a7187ce2c4a531ccdf00c129561098ccc80c32bdc03085af0b62298c4804a5380e60eaa528c0c90169094e12980b4861f03240b4406180c216bc187848892230a6c18145b380e60eba187c5b300c20f9c57b8123016616c42d98af705fe0c3c576463780b2087c05a45b38b5e018467185b28a9b16b42a6453f8b5a14fa310c04d14e116ce56a85b314aa2c2a29fc2270a7d16ce03085af09120b561f38b14848f0a343054209841e086455c406180c22c4a04dc5910ac1018603081cb15d9018656a8a7900c216cc123809b017a2bdc1108ae08137018453c8ad50b66091c03985af0b5a02cc1d78327063e08242f7814f00d2013405085f50c8618c431b8061013601345298abd0c422bc2123c5af0b5a324c17482d5045615ac2b984e10b5a16c45288909121a149412389108b6716cc54480bd15ee337c5704a8980c217bc034814f15aa16cc04d8217009a02842fa86430c3616b42d78a7919262c1410b804d0b622b1457b817509ae0c0c14381b68b67018453c8ad505aa2c542d885ad121a15ac2d78c930ae613844848525122216cc2da8a890aa52a4619380c307992a262d885ad0ad616bc649857309c2242454484d715892a260ed8ae694a3076c577409b81362bea030c061162508f605e80b914a1018611e8223041202cc0558461029e01a402685af0b5a2c2c64983af064e2b845828aff017a0f5c030423d847a29e62308b0a847b0f8411e4a73818202d2538c4cd1279298e16a8ad494af2c5c20c8a8694ab0b542d685b109ee2432529c5af0b5a))) (q (ReplayFast.packedGroup 6 0x192587c017003a008c0148c6b081524461128910961b0efc19383a69617035c0814b098242119a583c5b10b792c162ca82b9075d2c0619f8aff894212ea157c2af04c52bee19e84ba95f312f457bc5550b392bd624f84ba95e709a41414af18a4a129427d4aef8a3e02341014ae9808a025a30dc0730c352b9e037851d034e0812572c19905092b8e2e1844d075d2b8623b8ad895bb163c252856095b707c45aa4ad981e22ea256bc421091d24062c48900959b01cc308806f004600442888acc95ab0d0425d4ad38712318a568c4cb07b2143429e4acf81d209ea566c35707952b2e2c5859c956701bc1288ab2958f096c5634ac984b609ea563c0e504f50e1e0c3860c870b0e141c382f2958b01cc03783c8958310dc51e4abf871213ea55ec3eb084e100a55dc0eb04f52ae6037807102912ade1f6843901d2100a55ac1830c192ace28c820285bb078c16e42db84c20b6a558c4a109792ab62c285bc89bb05d426e42db82420b6a555c01f02052aa621b8c6c954f10dc1f68402954b2ddc5e1813d16b503ce66980f295470114049441b8aaa156c20d42d983c60b62550c05102e2137254fc17103152a761f28372807f00fc0324a9b87da119a54cc4a1097d2a5e0238616952b01c41724a9384660c1a548c3d90a220e9a2ecc5d90bd917a62f4807a951f02f402f4a8d82e607bc0f24a8b895e165c2be453b8152029c29d4a89810a080a543c0d3020529b61ee8a6c950b165415883ae95070ba41704a7f85ea29f613582e094f30fac210840294ef127c2b04a75893e12f2539c2c3050129c62e185bc858b0b141404a6f8a1a16f2536c32d047929ae2d785bc8b7f16fc2de435980ce01ac0fac18703e90d461a8801706b1299e2bc846294cb0fc42064a63866e0ee2530c26505c9297e1f8840e94bb069c1414a5b84ca0a0a52bc08d079929561a4840e94a306841424a4f8b92126a526c5c50b79292e1a484629493129c1e94a47825a11ba521c06900da149a520c55f05b928fe2e385bc947b100c2abc5570b3528ee19b84ba947312ac254802a946f0fc42364253848a094a4fbc15f016907ce11981f2927b03ac0a14901884a166a459c5890b351f5e2c185bc8da301b403383b68d9f01b403586328d9b092418e46c780d2019c0a04633894213fa293c3ed08d1001e02886331a0a333c683800701410f5603683d50a4d191e0378a728c8b011404844d594a613542d94643895a0f4a320c0d3026118fe0a8828d01e5184628786108c7304c466b80db08d90a2e259828a89031174240463788ba122231ac4b50af918c6198832f0af9134e14680cd09a6336407941c5838a3062317c31b0b790a560b888f1052a06c2314c5110995189e28b85bc8c4b0bfc311c3010c4309ac172461f8a7a14ec30dc4ad099514be29780b48c2f174c1ab461584523212309c3e306e5184625384ca8c1701ec076853f0bd9182605382fe8c0f07f42de4601864a0db22ffc02906a917e6114853c8bef132c25384b3035917d60bd81ac8be7174422f45f18a2216f22f7c02501aa0a040d645eb845202d22eec2e90611176616b805e8bab0c941ab41e780d607ac0b981e68ba70cac194857c8ba308a418045cf84b609e22a6c18b0a9a1892154c20d017600e40f885ce85430a842b882a883cf082c0f345cf80ce33d22e6c051127916ae1098a4280bf013402f4063809a018a092c069024906c602881b080ff019c03f407b80ce01ea1c7c06d071d0da60298368836b01440da40f5809e03d207bc04f01ed03ce02780f280fb019c03e45038c86140a2a6c6430c2514fe32185fe8a4f191451d44dd8c8a1372285c6450c69142631c86408a0f18e430a44f98c8e13e2282c6470c2100362ec800c8a07175400644f98ba2003226ec5cd0019134e0288a54874f01cc1d3409780de025a049c06f01250a0e2c28282875301cc1d443ad80e60eb2268c5ad0a09070602c81c0881b160c206446f8b5e11ba265c5ad0a1111c62d7847088e716bc239446d8b5e11b2081c057020502460378090811f01bc047409580de0252231c581099510462c184108817160c205440f8b06103a22fc5ad0a0d0f662d6850a87a716b428142818b0a0a02142c585050909fe2c2827e875f15fc2d542e78b620b9a170c5b105c10eae0388c6e826701c4099413180e204c209bc071026d0dc602d837086e7016c1b94375865a321a1adc041190100060008a408607000451b42d5800228fa0f3c7d703cd0aae28d85bc852712a419a428b896200aa07fc05701fd0a2605e828a8203015c080423f893216f211ec05b06e908c62d48458843f1254243421d991a121a10ac0a9090d08262898202838b2f8c1468ba2836f054430541b380ce02ec0f8803900f504e600685270c3d049e0008a3c81f300040e240cb95da077c04f40a180a206ca032c05500c9027e0008a46813b0fbc63b406187d6158202ec63f0c01000600082930002173c363809f09a6000657b80f900c216bc000821d00ba16b42d78c93160a16b42d78073009a16c404e85cf027206dc01380cb075e0f3c1ef8127014201ac0338366824f01342fa86430c0e2a0c3118b12813b027c2e7405d99c60c0a000c061013a0004314809f14b6000431485af01f206dc04f862f009a017453f8a6715a600c4083806b0bd602841e785ef0912) (q (ReplayFast.packedGroup 6 0x153e36786a88a0f1b44283453988920eba29bc40b0ade0eba283c67d0a36144434286cf0d050ef654884d0871b15ec153438184ca0b9a1b4c34115310d4e53a84bd0942266a18bc9710a4a25d2147c971067a267a017c02f051d0c460b8821903610c0e1f8846e852b171c2a9428f817217a402f42898a2212c41cd83d284771714663423580622a3a118c231124210944994231884210ac49240f58a6e02cc29c40ef8a0a186205fc045011d01f6213842d086626d202ac04100c9003e12d8560800f135c05f400180ae0004003800f190e0dec5dd404b8b8216f2007c05700aa001c181804b0002029402c801d001e03bc07a8a351646046c1478c8502d201f4182831702762c940eb8b210b7a0aa42628ce3163103d602b805506060074007837901ea08c403e8355051e323a118c379046203d402b8055060601f41e182948463015c0528059172e2d3c08d81d7190a05a40ed8b93060a04ec1548b9c81eb015c6618a7a81df107c02b8055000e012c000801d001e01f407785a903b62c9407a84c506aa0f0c28f81d716322c840f8867481eb015c00380550606000403e8cc3047d03be000800700fa012c1b480310b52015c02c8b971986007400781d709322e4c0b881db173a02f410680ef18de13141aa84f307620f0c2668b4f01420e345c440ef80ae015418185bc80fb015c64383791769001e00080ef00fa001c1bc80f5092a08c462b40f581de00040038369020e03d4144423186d2001c083800101ea1af2003c07d01ea03bc0258001046216a406584570b06103c1f880068033051c0484007892a02c402a801d00322d1c59f815307ae106419086b3000e1a941d38b4308c20ecc5968cd91635001e11d8055047e145c0ed851b0a3e1aec59884f30cde133411a800685130c4422c407d877a012c07780f500020da40eb8381020e33041a981070c9200c40668059092a01f41ae841917e62f7c55085df0512076c609438181de0cdc20f8380877b0ef4077841f066e0da40838380877b03d4326800086a7107c249865486231af458a42958b7a0a3e18c8c848477016402a8b2e81eb03bc08d804a81df0004077837b06d2012c65f805917e2041c06680bd051208342ef860519d2075c31f8bdd18920a540b8831116f103be0778001082e1afa077c0551689012e1b4804b00aa015c0778a67164d03be02a804b06d201fe0838b34809701540258b3480fb112c328405b8896059a025c04b017a301402a812715d6016c2a785510b79016e36c805b1962012c05c8b5906d2015c5d280cd00b22f94575803100aa049c05780a503a62f4c0b8807d078618bc12b808d047e31fa03ec0a5003a003c1aa809316ca12dc0f486030a0e0632025c3690062017c2ef86050bc200041b4805900ae08ec36c8ba517ca033431f8c1b009601f424a80f5186101f61b48057174a03346618cbb099e00c400e8019001e01f41a9835516ca0fec2628b5901de334c09d807e80fb00641d883bd077e2d6403e813b027a01fe63f8bc1062a01fa025c3690002015c5d280cd00b22f942f08031009630b41918cdf17ed03d60a9841901e908ee657800080ff2c1c098400180b6309c02d81db181e1964661836919aa00c402d80550002007400780bd176e041c066807f17de083414485df0bc2179c6748cbb0a0a18b40eb8bdb02e20a54050828f099a2d941e1823b06ae12dc0c685bd0632169c27686910b361a5211dcb65014a003c1fd834901de04ec04781e9047208ec182854102ce0b342794b65814a0074007809106a604ec670407f976e041c05e803100b62fbc14485e1099e14140eb8bdb16ca05c400e800f00fe07c41d8818d096e0d5203fc05b00fe2e240f68bcc99c70f0c1aa4689883e168232cccd500b60da467185a902362edc0838659083e1a22672c1d70505338e62c837d18a5091e0a8824699c30fec0774cdf80d605d427c4cd9828e04ca66ac05500b62d02669c037027a03ba667c517149933362bb840e990f015c02a8b2a971307c403f46bd883219421b4cc8716ea16a41b48b89083e015c5b484190b421af2665c171036131960f18c64990f016c6438b8306f62e1a36cc05b1996309c1bd8c2e8b9b05d42e646b1830e09f2348c691087613bc34a46918d2208cc35846958db208cc34a4bb780b6015c5db4ccb80aa2cd2663c5190b79330e00e800f0b0616041ab45598ab209ea5f7c05b00b22fba1b4c3691713016c5c14689916619421b4cc8706d22e241bd80a500b2015c5b48b7516de2e1c661816f06220acc5bd828d0d11330e1638c849713321c1bd8b89092a2e1a660c01d001e13941ab4c8780aa2c7a1b4c48b190d001e0038368848f08641234cbf83b630425bcc0a1050e2de265ec5c7160d321e58a8c87091932160528c848ceb168433a4cb988821682658cc27195f0de461145d98bb201f2647c4c50b79321e22084290d79295e28f8a56990b046c0b74c8187da100263ec187098131be00e800f0a2e13141aa4c1984b62b725f1c33f080d2e8e28e85bc962f03a42034b15962a0b3458b4b7980b6015c5dd8c59051a135c62485d118c12c5e58b8b39814a05ba58bc2c9162b30c4589c0b1090d299e0838ba48caf2ce45d4810716f117f62fe805e8c9b195c32683630ca1086e533827e800f083400340bf8436028201ec03d017e) (ReplayFast.packedGroup 6 0x200e3f887828dcb03a437247c38b6216fc51246d989fe1b642e2868909351b6632685a1084a10dc3e144ff827e21c427f86d910aa200c0c3899a900713c442146d981d62a7c51e841f084a2ed44eb429584aa0a5227fc13f10e203ac48c84ff0db21ac40758ac90ffd1b6627f80eb1592238a27fc0eb07061b6453f84ff0d6213c440144ff84d613fc27888488db303ac49089290db21e82494c4f1127124861358383124213fe075827d04f6157427f81ef03d624f4183811f05d20b9a490c4f110752466438889781d61562438c871115921d644e84370d4921c6452885b960221aa42cc18704f1215e2c7859c90ab13c450f44fb8a4613ea412c043012d204641089bf0fe3061c55847df830e0d043f887e3097e127c27387de8fe312fc2ad8b4f08011f4e0c385ce8fa3061c35885a107fe2a621b4c3410c660ee40f783688f4b204441c8341080a0fac41247a381d61ac4510454d8d62266203bc6330682332410b83b906d201e403b81730a9a2a323d0c26b05ea0b9a2b4c7f1114221d41a08079077107560218090827f13c4326813f0f822484326813f03aa221c4938231828a096413c8183176e080209fc9210c9a1f4409f856904621f922b4c9210c9a075442d8919126217146618581126e0d044e5849a84630e0c1188cc30ad2160417082e90f4203ac4388a1f19be26823d0c8a110ea0d041268cba8463284444c80eb16f228f209fc7d1124219340ea813f04621e843d18cc30b02338c3d242318462330c2b482f78bba0b82118c2f70fa504fe490864d03aa04fc1188cc30c92160408f889710a908c609f87d1124219340ea8857126603ac51e8231125104fe490813f198619242b48581023e0b841748859112f24f403a856290e3171463f8a3c90b30e0c670413f924219340ea813e8fa3248432681d5091604fe3e8813e83ab171c1288cc10402080c0218091014e07523e8c24d0c45051617282e1023e0ba40a0830b00ea08b4101413f924219341c1813f028a28143e8898d11320d043dac0eb0d6505160a28a0910b2263a0a2c14505ef0bdc2d04145828a03ac13e827b0306096410282e500ea047c49e4145912e2164438413f9242193409f8b43143e22ac4d087e301d60d0451a8406827f24843268383168604fc3ed88590f6904fe09f893910b2246a09fccd901d604fc0a2811f00ea0b8c1018ca985d232a266cc8a310ee21661a083b919b22a6242ac85910aa338e2508ad499c321e44528cdf868232a465d4cd9830601d41024cd586d2334e12681830401331e0c18278998717145834cc187c2154a65fc3f9025e11ba65dc3b900ea081c658c18309811ace359840498ff107c24d49e193c22822607c3eb15130d0420049218c9a029627680a48c4706741004253864e2482122c1330c45029605280b100e609142e28b070ad20b84643825294cf0fbc2b042f7884a1f0a122c5b10b7e029417b8a8905c60b941358301048a08040c18a6713922ac44df4a6794ce2ac453d4a89814a303c17bc5b10b8e09441008203162a181c2d98569004e02be09982e4814b01cc1ca82f7014a31fc0574563849a080a057c073072a19240978399147d02962e2849b160e15a42b182e104a6015c02c80a5015e059c180811b054d094e1298a890452154a647c2530056022c1014a3f84a60804101808b031e00aa17bc3950b6228fc2b482e105ee07560ea8a489513094c54480b4990f0f845914aa18b862a824b9c771086225ca642c4e109e531be2c588d298af16942de4c1398d61032328c0730ca200aa607c16d026602a401385b297e7282c4f18c6313e92fbe1a5840e97bf0acc1504bdd885631b2592c9ff07062c92354c6a911552f6e2788a24979b32dc0a442d385a61dca058c01d0161012e2bf804a976f08b41864bb58b8a126a169c0e905a5278621089e0973b047c2934b978b7e28c25c9c33715fd02c605885b28da704843694b8981d604d25bcc42513ad2d9623b848e969f10943e44b43886e16822acc5590b392cc663189ea965b0fb42024b259426318c4f44aa18afe2c1a378c7e513922a844f446bd81d603a4378443988721af2591c24d0aa52c86215844112952c6e0238356963303ac0a245bf8afe16fa58ac3e1052929c62bf8a7095f314944e2459f8b12167a26cc36309b12b8e2cd8589111d2b0619f8c96955309241034aa181d629e254fc0eb15812a4602383cc951f03ac5644a7b944a282c55488e294cf28c45098aa911d11a8e00086a29397107c203840101d60fac3e447e78fce03ac4e54a4984a20a5251ac42113cd266e075827c9243067423146d9823e04fa367c33f15311afe21a84370842256235ec43508421c9235dc4030d67157c13d46a989fe128445146a598da214234ac435086e21a2348c33d15e9134e0a884d28d0b144c100468380722e2233ec033153d0b2e1658ae28ceb099417046718a1e2922301c091008a180a337c5190a1a145c33780a9012a024c3268017075919be28c850d0a2e294c1d4864d002e025a336c04303591966274823c8cab294c1d483f10ca30c9c207464d825a1926237862d8af60b92302c06900d61b4a301c01714be0eb22f3c18715f10d661ac85068a9f04b418143598da20d6428d86aa86b31b2c1ac85e70a26147c2a745e78cda14442f345e981d22af22f3c6cf0ce1)))) (q (q (ReplayFast.packedGroup 6 0x154431d81450c060e0c32e8835131e01e41dc833d12c119761f884e68c77180c5124141823e0e0c0a087f289f7145c25085c509f6126a0a0c79111461aa40a081ef0c1f091454c44fb8896059c06484fb0aa5180e03b83f10d1210322a8c551075200a400e80170ca115a6225840c8aa31714054805b0935153603c85098772091619b840e846321cc03c87ee828b09141ca839900ee32fc2a78145046214642c18b070a12154428c84fe8a5309ac17d82e08a1314640398693147d08c61ca8399197e153c03982310a3219a451f42318a3208c20a2c3950732146403981450cf628fa0a2c3950732146403981450cba28fa27fc20103062ac20a2c395073201cc28c8687191e09c40a242458a3201dc2c18cc3048a0fc450b84e7881a0da620f8492848b091403b836909ce146445b825b19a609e2273c51900ee160c661854f196a139c2748a0e89cf08c43cc8c6d08561f2a1b4c3690a3224ec6698ab086d314642a7836888cb107c206436984d60b841748307045a080c30180a90ca9091603b854f04890b4e1f88295808e103a122c5191162217c3c9814504d613a44288857115101de2788076842f15fc2d8826b0b2a15f2052c519149101de03b80a5139d079618082e0814b01dc052413f87de26ba052c4e9196a271203bc13f014a146433785150a2e01dc169881103ca0eb400b8029035a22b41d68c9309ce0c9c1c18217048a061c14a811f02921af413e4295852a0d042938b6b01d21d6a14ac527131509163bf80e90ed5085e41e881510521bf4420880f06820d8c0748b7e83cb04fc052807705a6079428b83ad002e294c40885b90a3202cc0148515035a19bc1c1849b083e085c12283ed0fb20a540b086bd0f65079628b85150b72126c20f81e485a7029409f80770a3214541b488ad108a1e8c1694369827e029428c85170b7201dc33785150936107c1c181e50936107c10b824507da0a540c38c690f790a565448814842f27d41f684030a4e03ac08f81490fb9079643c88a5112a05ce1a08c8080ef029428b851500ee139c0f2813f014a01dc28b85190a2a0e0c27f8a5309ce02cc1c18217048a0fb43ec8a7f02e60da44618c19133d085e3db8a0a80ef04fc05285170a2a085c09f80a50a32145428b854100ed038e250800f0ff501de1c184ff14a602cc1d6802700ee0b443d28a7f14f6091414a80e30f790a5641b8369132109164178369131501de168813b048a01dc2a687bc80ef21e403b88a4814b13c405241e59442268c514869112e9029609f8295014a0794169c9ff115a28c43f2815b05a5079605281e509da2884456884514621fb4509421793fe085c51041e589da04fc0528a2103ca27fc10bca311426268c1f684371511029627880a482e7203c420869110290296276813f02e6029423285c50936107c10b44d5867e100223dc7810fe21f6a10bc4e9042e1e3c512447990061f72232c1730b8a04fc24d841f114a22541f68401067e21aa052c1730b8a04fc2328b2307c2135404680a488cb17146438a5287b7047c17242178706085c2cd85870b1615a44724217995a27e20b9c4ed02e5049619d84351901038e21b83ed199218cc10b8cad0806119429380e308f211ec294812519ce18ea0b9c173052a04fc1c187df10720f6c5128849030e173c293885b11d90f6e1f6854105a221d466486330ab2085c07184650a4e0f6c0a781250c1e142465a852890eb282c21b859b0b16149c471885b823e188241cc9ef140627d441787ed886e061c63447df912a22c443a856984d615a23d2ca5301660e0c3d287d98a4e047c31282e28f7b2894424836913491e964c589f506d220ba27fc4ff0fe905ce09f87a502e6079620280a482e70e0c52983cf02e6289466a89a482e715041688173141626444f783ed0db22a220b9c7b703d210dc3198cc9042e32b4294863b13f607940b98c688f6f27d44cc83ed18ee11dc4f147a5852a04fc3c988a5112a22c444e83ed086e2a2443c8405849a2bba14ac4ed052a10143d288ac8f67061c5b647a581d628843588844880b13b409f813b014a0a544ff8a21115a268c1f680eb068210123bfc99913c628744b6836306762dfa2a6c0eb0a9a2b2435888e313ea2e743d0454d905e2a9c41b429589da1dfc09d8295014a15345ed8ab11602061c407478f8fe22122047c0c1011d1dfe44b854c852b04fc52983ad07c2009c14a80b3027609123bbc0e70e1515a65ce82e48a9b216c2a64245826609122a6c4ed1149091612282e2827f153409f85170a3219342b4897d0f7a207403c8649023e05022b4c5690a9a04fc28a89bf0fe214644104569910e153609f85170a2a14641c1864d0a9a15a43ec878f0efe1f7c3d945698a2e145428c87770ad203ac35880eb0f491dde4ca88a10f6e20e22a6c3830fda15341b48776902316e4227849a8eef04fc28a864d0fba15343bb87ed0f6f01e458c454d827e19342a685170f6d15363bb87ed027e145c28a80eb0a991fb609f87ed19c6145c28c88148fdb145428c883c8eef2044326813f0a320e0c16885150a2e1ddc3f780770fd921c62ca82b5054520461c1813f0a2e145427fc87906d2229209fc4ed027e13fc4438811139113fe27684fe90ab165c15347c3886a10844ad46d9884a10ec4aa44ff8db216c45cb86d909fe04fc3e1864d0f26) (q (ReplayFast.packedGroup 6 0x4b42a787a10de1153e2a7869d003a19340a089cf08ea123434fc42113d91a762a78a1687530f7c1d446958676325a2a7c54f168613b449a883718ce28522a7c14109da20844938c67139900762a7801d0d29155e2ab84008d2b050434a869d0d3e280c4d2812512f11a7e21b8c6d11ae10dc6368c8111860cec45f469d82821a541a6c34d142d1a564db89cf164231b4466454f803a153c34a469b81d21cba34ac141139e09ac34a82e48d33052406080928d2b047c34a898912ba0cec64b89d28d2b149c4d283891461153e0a083930b410e565a1834d92c627bc1a6843b19010d364c8833b12c5016634a844110c1007628d801d02821934096848700b20e5423983e9066e0e4c2d08401139d01661ca83c4803b02c42b18319003a132455c85810a3602c41a683450ac616c40ac862f02ba0c5403281e100b206de3ec82e080fb06dc35f84450e8a01f44d74393836e1afc59089ce836f06dc36c8a16836f269c4da842f129902c62b184ed0b9501de10c828d020e02f40db401d890601dc05885630b96146c0ae8315078a146c254846309ca03d40e981c7003a008c1c9822b0169138e2c5858711c902c624180770ac6172c28d83cd00de022405887d9062a0b82263c0fd054102c605883c480ef050428d8077078905062638347069e153c0a08265193e0a0455c8283057e065c59c87ec8283131c2718141113a200c248454f898e138c1a783470692153c1328ab90506065c3f680010d321a8434f869d0712318c34d454f898e20d4271c3f10a9e04b423983df09c520d60a0889d10061234416c82d088210a4446482d90d210ac431481187de107227ec4a50a4a13f2263c4ef098d200e44a8477111d131e208845909da103c2bd88030822107c0a084c70506168445848038b0216c42de81590b951fbe03882e2888b111421584410e491fb63ec802b0fcb04a417247df8fbe10cc22389548fbf1c9c21787488fb309c4139802a8f7b1ef42cd47c9829203040b747bd8b12162c467414182820fc42a7812d0f4b11cc349c3df090d138e1a4832707510506349814109c6257c3d1c9d50aa310a424944e38aa21e8c1a4833709c611dc1f7842918ee25223d1c975085227a22a8c3370aa22d94271c7a30692261a0a0c7a50282138c50189d50d0e1ede3ad8515885a124a271c6ed0a2a15445b28987071227b44f58af109c6279228ac5b10a2a2694518838918c627b20a0c14119311ece2778a028f4b1e3c2d047a387120ed23c7c42b0882256a2a8c55109191dfe22184928ddb107c2084693942627bc0a085b10d12285c28a8a15193226441c48af10d251aa629285428a2b14542df4689876e276a31dc3e9081505060a083df0909050613b81408ac7160428d8b0682831aa42a7863b02820e0c3bf81410c761aa4344854f0706158c6318a0317ba235a2b1c54f02820e0c4f58af10ac6146c1a486ed08c6060c2e784e511c91a262a783830d121dfe271877f15e227e463189e48eff2cc4500468994fe1a22354c1410c761aa453f83830efe138c50a8af1141d1dfe50b86f195962362376c57714a91aa62a784ef0d111a4e2718a0e8d1316042d885cb0b7a146c2b14687889a1042337c3ff0b4118ee509866f0c761bc233dc2330a8919be3268b248ca3061c53a463b964a0fc431d840f066e288463e88448c772c941c1863b0ca20cdc1da89a28ca3297c592463b87e229522a8c47713d10eb619383ac8a9b20b44f887d311a9139e3448410876f16242ce414180ee050405884e7076d050603b83b70b8a0504224849a828301dc2c183b70b8a19442a781410aa22994225854d0fc61f2463886ec8a9b18ec2a6455180ee160c1db85c507e232fc2a785b10c4e15421dbc4f1076d15361f883831346153442246518a322c1a1dbc141076e284a307c7d311cd1426215844112ad13ee63e8842876f28c465c8974828313c403b814101620edc273c4e7075a00a40138017066619421dbc1410c1e13ec1db889b0282224c1c18c6311190ede1db840500ee13ec0a085090af60fa41c183db08d2280a334c187109114262768a250942212423dc18704890ede03b84fb028211ec3c78509076e103a31dc5830a2e32f227dc14109f6183e03b8563875a0c9c199840e89f713ec03b81410942158c301ca3b081d158e1c183e90af60b9408f84690b3a16244ea45098af60fd405744fb80ee11ec273c5170b06330a23dc141070613b45f944798b0e16244f243b985d20b8a1dbc517077e158a0a2c57905c1050603b858307060fc42a78141197a146428b8145076e1e4443b854d0fe50ede0a2807707e205042c18cbd0a2a14642a783b70f021f6c0c3860e876f051403b8141076e160c65e851910910ede03b8141028a1fc41db4245848a12fa1dbc583197a145c28a85191076265c03c899707060eda118c0e50285051603b854f028a1e4c0a2814100ee0fc42c18cbd0a2e145428c83830462145c43c84a115f621aa118c2310a1221ca0a2c14100ee05142c18cbd0a2a14642a78478828b050403b83f10b0632f428b85150a320e0c1dc8a7f094205143f88afb101d0ee64cc854d1079051656588c2828313b403b854f028a0fc42378603028218ec1dc83830a9e0fc427d84e7106a061c1f8860e877301dc2a7814507e211bc301814108f601dc1f8854f197e) (ReplayFast.packedGroup 6 0x741c0c5c116090b2e00e85c104420b9424d812d091202cc0f24241814e0c02119c22503c10886030801d08920494518801d089205020fbc381108505061ed8848827f0c941b8412584ca0492071c221060101862d0806081370d0409f406181c60184135826508390186120806104d6099423d809b03ee05042a641f78772007204dc26b04ca026a0a0c3ed0281026e44583eb0281018600e826b04ca09640fb83b900c2026c11982ca80c3128444a83ff104601843fc43ff830e1b3c0c385cf11750ee62d8804b0af604b423983c102910b2e1f684a119020cfc40388670fed026e1f684a10e4e218c04d884a857f149426c41f784ca155c410414188020cfc3bf40e383ee09044e7814101c605cc4d24241803a16c43f6804a83ef07dc4f689cf07d613544bc41f7803a058412081f71392320419f897483ef16c442b824103ee0afc393897683ef0afc172811f1602203c58083ed122a11a40fb8183030e0a0c43542bf8b62215c4e682e5023e208449389b107de11a40fb8183030e221c161827e848300740b085b110ae090453e82e9028224b44178a93140109060a089ff094205042a78a73112904fe19f894681c70afc4e9400f8942003a02cc3ed027d007602c801d14160ee402c801d0b3e278a02cc50904b2099402c80e31132216441940e38a1215ec071846507720164284826b0f79038e120884507720164284826b07fe0b2c40c87fb1056162c1f680e2859709f416542418772128402c850904d6099412c884f10fe162c1ff824111210166284857b00b21194220405980b2142413582650772110421b847b9106232c3e9881c8883142413583b900b231b4474442b830e2a62119c25910b1016602c83b909421424135857b046611ec34e842b0882201a119c3b90a1209ac1328233105a1a9202cc0590772142413587f10ffe1a7202cc3b90a1209ac132823300b219d432643ff87fe142640885090d1120461198509142d18ee19b863a8c1f0d0c20745098c1e0ee428488448c1f0ee44228441085620443078807083e061c426c7d1153121162d083b8902320440928233105920461dc812515c51ffe2158437102d1076458841d10911f4619b84108ee706440cf802a8d3b31b43ff460f877205045a1860e8ceb1a9463687d10ffd183e4d982e5023e176c4d845578fe2221a1dcc233003a0ee4512441d8fa623b21dcc233077221221ffc57b10710ee61198a3104660ee41edc7f111610ee61dc8265057a0a02058c26501610ee6119867505d20c244a143818c1e22aa13ec18715320ffc13e42bf981e2622158c2b1050108ce15f8233003a282a15fc233142608cc1c08a7f07720afc1c0c84d04660e0420e826b13de276c4c883ef07120f6a20ec2330aae0ee21c0c2330aae21341dc826b0b62215c49a89ef106e276c1c083ef07b70f6c23443b9906e23643e9889c8703227450a818703ed0b2e3e988c6846708cc53f801d07720e0442689e313ea288445288e307de11dc12d8add143a10742c9876b15ae0b2c4df43b9877208cc53f884d10220c2c42289ff13d223a434e8772908b1284422887307de219c3f887fe90e720a43e988d2908b20bc3e988d6902329fc40889ff13d2272423b8ad690231284422854f02b220441f68ab70ea61c4c433c25b013520464d888cd10221d1a422c4a10a9e11dc3f888288a9f275446b89b300c3096c2c88060877308cc53f83b9111e213444a83ef02b2153a1dcc233057f099415f8280870308cc53f801d193e0afc5308381025a120c4fa89e311c62b843b54381950e03fc13982e486170b2c2b7885a8467213400e830b046627d44cc8a2115a6278a119c30b0466155c1c083b88f6f0cfc4c143818f6e0e0442284f1145d21161c48c630fe2223a3dbc879130e20540c385db0b9e047c31088c28aaf099453943b9846621342788a0084670c2c42688670466319c2ab4233909a08cc1dc882e84670c2c4268867193e0c2c42687b70466155e40a8381908a2b4c41442338a82155c08f823307011ede3db89d490cf2474495892d15a6250242fc0e90d7508ce1748a9283ef0e0c11981f700ea2a6419b83c6877322543f889fe86170c2c08f85b110ae213442f85570771217e41485db105d155e6338a010bb627aa1dcc92d0bb624aa185c30b003a16c442b893b1446319c41e430b8f92327c2d88857109a0c2c1dc855690b7113420645578c420c2445b892d1256155c4a047f589421582185c8af10be1fd411983b90615215e28b85be909b04b43168839825a1e94523455f85760eba233c4670abe09e241ac187101709e42ae84bc8fdb13c4290477f917a202c3e988668e4f0cfc64046f181d22b2236cc5d306a91afe29085bc8aaf128412d83ef0135153e447870b10a2200c20e43958d7e252c2168722803b00742a7434d8db225542138726803b00741328141825a0b92092cce5050102c61568280803b13bc00e8265192213bc0588141024a26dc09284ef069904960a084ef003a1bc427781251316280c4af833b0882155a092c4ef0efe04941ca89a48eff0e544bc46f1939e254c220877f18da1d1c15788cc8db3108c21e87488d7f10a422187368d431a6434fc04502911a761f784770839153e277854e8c9b21345ee887a8a9f05042a78a17139e1a7c249454f803a193423a8491003a))) (q (ReplayFast.packedGroup 6 0x1922abc32f081d035606a85568363044c07e4009801206c22e6c06b0b9925ce0f585aa924b31541bc8b4492131464126825e90bb24fc48482eb11c91c7e471893b05d6241a21cc71308721c7a3dfc7bf03de07ac5a647bf969207b45c747bb924a1e9c075885c8f271af43a3478d808a1efa375c6eb0f7603a43c646bd8d7a1ddc3c94485890a01c405a495d81b204c24abc8cd11fa0bac49348ff91fe234c175892a802b00544aac02906ad252e2528abe8e37146c1a483ca80172acc54a801d0af2002c4994071815a01cc038871a928f144c30d461f8c3e117a4a0c10716e524e60558a9505fd24de03980710ade11ca499c0ad015601cc568493194da0f2213ac029004e09d22dfc5190b7d208e1a48ccd104524b601383f7125304c4239412f894e009c13983110c220b941f0812f074d030e039861081231a1410280c30121248625581951045097e0cc820081c3097c070827a923f08a426845f987c217e248ec0c5007d24662bf858308ae058c22848d5817a2b7a07bc0cd01ed15762ae8278919f2bdc25d48cb83920c72463c37d15f923160b888c3841a028245ec9e113791efe2c085830ba91db63df80e90f211cde44680e90ea11c0e3b680e9114d1ba638186e901d61cda21bc4370ec122ee16486cc91730bac668830689ff08b427f48b7854e167c07e42b1856231522ffc0150bfd14b605e88f0894703140b443398692102a0c6c3e707be190a010c04d009e014c594401b8052008400d8015036d002e256852c800b07c400580050c32133c2828683031a128c19c84ba854715bc15148ab80460d52451c45d026522861058cc491371324433458b8b16162445c48998262224e0098892912f01ac0348b509127009c1aa48918052009c13a85d2911701ac10581eb1989220e06980fc90ff03140b743a9864e0ea243dc5b9040121d628c820090e711fc24d4867808e06b2431c5ad0a2229c242cc0470d49215e5f3828d1839213e1768306909b12b4188484b87060f4a422c1210bb520ce0c18a74905b15e42b682a69057147466684628623144c268413982e204e4188452d8a1a14b2411c51b14951a0e05d8682903b16542e082bb10390e1603683848007017c00180a0858b099c162481d889e0eba408c2690501100e07384028fff2ddc59b8107174d0aa66038bd516b60aa45f343cb80de01cc1e540fb81f60a9a3fdc071015618943f742a58af215b415247f983760602212c42512b519363ec864c8a9b0d3c2a647f787e20fd465b464d98d6193401547f184de32da344c68912851fb61b189ec8fbf0d1c3dec3f3081d14b629684d08eff18240b7472597ea2b6c5e5471d97f2301c0f68b5a8d4b01cc35242af82560aba38dc48708e11bd611184d08de7099414046cf81a603fa352c327005505de20784110ade15ec1fa8c6b089605dc34ec0fd054d1a2648982eb11d919a61d484728c9b304c09480dd02261f22324c267050118562cb84fb0af9111622287de8b3f0a9c2abc0d70af9099e1338269005515361a3847a89f709b4137802a891311dc4d8447b95e60a0c133802a88cb02341e4443f966e00bc5ad42a38af60a8a21cc2eb0e310e5621c8394886f1d6c213c4770ea50f6e2ca83b8879b02a40b743b984de0a8a0abc15701690ac62d48c22855f0fe4237425388f21672127c4a70a2613441278253025a0b8c114862484fb0cec21a8c54849f129c28984d1099601cc2c0827d049e094e1298513011a081426483cc84a7129c28984cb09a20f8412983a6849f093c096864905c62c4c30a427d8a2616b463c424f8106093c10140b184fa02c421e84230ea509f64d887470862254a092c59f084a167c21f871c8163256c213873080c30184058855700c2107c09280b104fa09ac15783b91156104419b84fa855f0ac4157897313cd02c6030812507b602c421b846487b7018420f812507b60ee442444378fe215321edc437024a0f6c3348060886f02c4092427d80c2007413e84371462056c244427d80c2049423d864d04fa2084212882884fb19d4212827d111d19d61db89b08c9b0184092864d109219a620f83b88c9b049403084370c9912262448425087e1d3a326c3db08f70abc284847a8b3f247c219871a886f018420f83b902490ffe1ff843688f7107c00e847b055e0b2a23dc5c115091196659880e824b0184092846508f6155e4ba842f13d1153e5c984108a9b21ac217888e8a1314242a6843b088e1cda2a6c50912a610fc3924509884a10bc4a944d989b2109421f86f689b3205c21986f4891326ac219874088830edc56588c483ef060c0a0c337098104960928441028207da220c061083e1104232848909ab15bc2064489803a107c2e083af1052203c21882cd0df911962208061003a20840ad846488830494030841f088211ec208833718fa22b223dc4a1083e28ec2084441803a0494030844108f6056c1ff447b88821fc44358423111d11062ab847a87ff11043a784230e590b2e1ff841d0595119623286f708461bca232c43d084e201a220c43d084e255a21bc9ab0e8210c44a7441d887a109c4ad43ff935e1d14218895085971cbc211875080c300740b085a100c108861f9804706a901861658a3100c20b2c0928221116219a442642cb8442018416583ed8af61032165c01d0b82088458282ca8773) (q (ReplayFast.packedGroup 6 0x59a02dc05b02d925ae532840d07ea2f321d9cb59185a0ecc611496194ca103420883f507e632dc4b0449188ee1242110c64108220884206489191220d524b0c69f06a9256644187c88dcb127425d46d98db20362351c7010dc9036635180d881331a8c04c47f98d461fe2384c6a30e1125163518a0887bf1a8c1ef452f8d4614ba4a0c6a31369216635188588bd71a8c2f548ab8d46274a30ac6a30c2912163518484836f1a8c0db42c58d460b12324c6a30c91055e35181568c9b1a8c32646a58d461a920bbc6a302ed099e35182668a9b1a8c2a6447b8d4611ea27dc6a309f51dce35187728fb31a8c3ec46478d46191a442c6a313ed02d635180b480571a8c01548578d4631aa380c0eb01ce1c02390c3410e41214e145831090331c1462a48038b0a14c23dcc0eb194d1ea628f8a708f3f161463a45458a3e023410244ff89fe1512337c66f0ab105160a289e08e5f0f9c243470592a2026c4b5428b8d460a2a216c42d0f51129628985bc81ab035407e42bf894a0afa2cdc313054111e623c859a87db0fb4140464187da0a0a305c45d074d17f6141857b081d17ee28e87d6819f033c5d845ed811a1ee22f2c51d0095174642b8ba68b27103c2bd82808abf127c19f84ba8a7f164c1d744dd819e2eba269c2e505c615e413585d1062110661f883aa87f3071c64241f98b2a157a0f5c803113907465ac80bb180905e60f58b5281db162463740d998d6103a067c0cf0832105462140cf988a105c626409987f20fdc015408f93c20f84188406392822cca02fc94512f60cfc4c9405d8e0a1e7a02bc47712b500de1ba84e0801b076459a400196ea000437980630c822f0402b827704c60a141408aab04d2017c60281f903862d645fb8be5006e04f40ba8051001a0c7c3b9400d819e01a4006805d131e03b202fc2850332098c140826900c603fc082828516ea000437986411782033c13b805f16b22fdc01b813d017607b4305406380c60a140cc805e80c70a145ba8ba50de6018c60281c317ee2f940478cdd09a6306a047c1d100fd01ee2e4831c80c72d645ba80010de609dc5fb8063027a2f0409880d90501018e0f680bb16ea00dc5d280cd00f617b429f80ed020a247403f405f8002010e021808e80030a140ec828104d20a1409d8b7504ee2cd4026803102f22e9403f80cd01da17ec02e85e500be018c11a8099017200046028b59038601bc5fb8be509ba1dca0bcc263150e0a041348263131e098c555805716ea2f040678069006201341408269050a05e409d827701da17ec2fe80b9017a2d646028043038600ac5f28bf709bb0c7c26e45fd96ea09dc018813b1782033c2fe80ec885b11144b0842d0e5d205e40b88188ff315ec1f983f50ee60a0a3d4c4450ea2256422189d88827104c20a8baa8f270f2405f83c48f1712cc3fc476d88520fbc23b8ca480230044455473987c20e9a35ec6bd0f261f0407288868bab011c26485d48e13063c0cd802a8e0b29cc3d446ff8f161ce407587048dc71c2437186fe8e13039407388528ddf1bbc3b680e701ca2212377c7450dde03ac3844a7385d61e62537c43509251e6e12e8ace8e2b257464e81308dc71c543cd80e90dc51c5607580e50e2929864498928948f18240b6413781b204da508c41f1165180e2508602916722cc637859a8c4f160c31349558b2223b2496ca4712a915ce1cc892c80c312dc03045678ace15ca49cc5ad1421002e0b0800a912f0b0457246458b8624e2128c25110e917be03388968b3f09bc2cf4509802617ba165c509059518fe28b8b148aaf0c942ab40c18182191200cc0c10031002667985d7001218fa52ac045064e0efc1aa438d8ade0e32492ca55124a0dec1bb8b3e94ab3164629837d1681294e2248a3d8b82126a2b9c56d0af215cc31845558b36155457d49a78a321f5a4aac6190039157e226855e929b1124206473b96161032311c1bf17bd186628f8b068a0b16045d1440387d6100a27cc51f0fad0e5628c8c7883e3160c52641b38a3a0924311418b92aa06b201cca2d14661494518400582e201440f8803900ce186400284cf0a0a13e40d980e103150d361ca834d129a1cec21889a68bc701ac2f147bf947a1efc5a54a4b819205ba087c0f1021d08960f082250381292613f8571075d291e2888b06931b143c4c64817901e10d42148816947f2f245e8828d172128f603a87bf171a07c45cc473f80ea07b43924707814e059a375c6eb0e7e039c07587068e7f1cfc0728880812b030404a4a3b808a185a51cc2eb122928d6051816c89fb078c27e4a2f825e093c0574a118a2629c2504ca39034e27c2087c0e5021d18c63188370940b171429849fb899608141f08b0c90fb0b0414248718a260812298c5ad14dd14be298852e8f73147c103478b8f161ee4072887c8f17039c074878a87bf01cc1ef80b480ff2e9403f8b748fe309ac3f847ff8ffe21c45b3810d164d21c6085810916390e462e188cb10e1082e033820b03da0e422e6c2130b9927c628e846293d7116420649e18a26132a4ebc39d0c5106960d2828293a700ac635860e9397144428f801c88cb147c2324139819a0a3409c49b5808a1a924d5c0f50a7a0f8426549a3872e267e28886429337136c54e45498a9615224c7c10501fd0a660be82990381263625384629313144c1034987802e) (ReplayFast.packedGroup 6 0x237a038c555063a13bc09b835100c60af44088285033e1924056836d00e21eb2408c31d00c61554277813706a20af425884eb12161eb41d283f706691eb617e841f0f5a04644ee47ad92c6015c2464555826e0c7427782bd0c861c7c27588c084c324144708a1f04c215523a0c027074a0264494457395ae15cc00f864887ff30f41ff8c00863b0af414281a1116a04dc0cf819105fa03b434487410f5a0a04344825904d20c7415f47ad86a230ec5ff83ff87fe1cb43b487ac8e830af40768689050a068445a813705fa018c3b983510e82312461d872d11791dce0cf89950a2218a42588ac50c911da619d833f132d1cb619e833f13010c7656b872d06391d0609b84508aab241416c883a857f0afc40f439f8aaa156c4c14137857a0bf40318285050215ec134874110b61a2451a877307220e7c412813713fa120c5e38b7d16c204f43f4439f87222aac494839f0ca91d0650883ec8e5732b442e40639356018a383c7df184113de0ec827e80c71bcc0318ae3050215c427b85c1075d13de15e876900c60bf416580ed0d1230721f5cc47180213dc62742bf938e0b6447d4063883e1da415e82fd15c6059c3838495050a0a040c181a1033e15ec134813108de204422b84eb09e20dcc29e872b066e255403182fd15ce239c1f58741057d1cae27582850342060c39540638c861f7c398806317651cae3af807f0e551d2e0768688857f0afc3a545f18b5a17c247bc71f1183217424f84bb0d220cfc47b88c105d6245a579c68900723082578c5c114911da61f68ae3057a107c22482850502164c0c181a104d20cdc07f82fd0b421a2447387688e83156c558874095cf130438f4ae3857a05aa063c03f007a031c0ff4ae183b2249256ec50901fd2aae0138aaa95b715e452e826695af15cc038802a86a72ac4260835314ea0d044e04ad186260782555c3a512512aa60a98bc48e231ffc388409381262f32504c483141111e6241847914112a9e2588765191214f252ec39b0c51293625883d89457149450e47a58f4a11ba504cc3513fb285c501847713d9239e0318b9e863b0c7447349fb974a306c1468be491f323e45f849e788b62aac14149dd98760de659e83791881136626c881f087a1bea4ecc02706ad19a655c86689033264c1a8424b8496206215ec2bd000126ae062803e8ed313043b4490b86ea242a338c375153a19c24d0c4590ea330bc216c751085914fe2e1853e8ea311143a8499580e60e6c47e497d834213ca395c72b14ea1ca2461c483118525561a88357064e253e28884b1099525162b383d89243144c554490b953a0f6247ccb2f06fa2fb246fc9ab09a1230e02b8c348fc71d9463d89ab096232223b2c4d108be01cc145474f983e2ea41468be887ff271c19d89a087d70ffc3a7874107d61d9218ec7e312160b6c4fe4169814e05a210dc51b068a086a16bc36b0169000e05e820d047218ac16b85d70005015e4af805712c505ce4a9896d129205cc4af4225844a0c7201fc03f050921060ec82848ebf309c6578b348cd30d0c33447518ebe110c21487508ebf1d7c21889d8903730cc61684f717ed1fbe0b8800511851f7e18b89768f9b15e419a47ad91f2078c40d4767869a30ba3b1c1e3103d1cb65808a248e0300e438047279582279a2adc33f080310042ad84ba8d2b15c41404403932a277434a896687d70fac393840308020cfc39647278f5a1c9c3e6463b9456319c42042bf8ece0afc3b1430387e20c0c1938472825704ac01544e389c616722b0c823069224840d480d886731c6c4908a090671069e25084bb0c7615820d2cae7034e069452e87df069e099a334c7ef05010c0e1f88669060507de0fb828491bb295c35284648f0b27044be8691129d1c0607a8c368d471c04351878491b71c1c32348d18b0a29322c6c9b5081d065e0d08196834b2bcc2c689f10af2069245dc8df11b6237415f88d08fdf15ec553454d8b1225520cbc54d1572065a307c5c311750e461f9860e840b16d410242b593f61342105c2b5072104e60288138817702ec105473f845a1cfa048c513012116365738944836f1fbc0db42bf8b1a0afa408c81101fd153655c854c83e314640f84acf83b617b255fc33d12f903be0838438814303bc0504733867e0cf439947f98ff2183c54c48f7867e0cf447b4ab7811201220fbc1f70b251d0e21d84470e851096212842f087626c2559c19f05092aae2bd860f154d1dce3b98284954f2fbc13348fd85821922076c0ed0b3906ae4e488fd124e319441041978bfa103c0d58196937303fc1fa840c92470b0437948c991f223244dc881b18ca248a54fc0e90e252a66142819f0c912a365468200832f065c42b487d834221f2546c1d504052a1e23b8a0e9133297c44c8302950b215c2be4a7b8fba20f403c899888330b9400e841894e7160c2d783f10af928ee0908c7285f70bec05a4a39881a282642b834b082127de1e28a3b0791274e223895a85a70fc416940fb84de03ea169c5830b5e0b4c2fa49b595721fe24c9cab90ff210324c7c961011a25aa45ac24b12f1109621289528ddb14cc29a80b48c87190c37688b491df0bf445f8c1d0ddb190c51c88ee8c8723d417588be806f00dc321458b866e1bb2125c58b0b39037606e8bef0055090e121824b016905060a080d892f7029c0b641678152))))) (q (q (q (ReplayFast.packedGroup 6 0x2660cc854480bf00fc27282bd00220a2407682fd09d622d4344805f005e0c942c9839308a228941f58c3d067e271a02fc2bd00c600fc07684eb0d120bf402f866907261144624405f89d612bc00b80230052164c02f8335013204da02fc4eb073204da01fc063002200fc192859300be0af417e8223032e13bc10d8555018e225c277859308a625b462489bf087a1daa063c2bd00c600fc19285930022017c111819709de086c44b855505fa066406381e9051e29242dc820103921c1c19282fd189623e4038833f16022ff457a85aa851f155417e841f0e0e0bf4625855b00e1086e01f83250b26017c111821b057a0bf40318011032e13bc2c98555050a060c1a9896d1416232421a8c488437018c008803f064a164c02f8223032e13bc29080cb0435088e198890a80bf0af417e84eb0726114416d403f819600fc00880630b0a017c0cb84ef044620642d28ae50d7d09fe2bd87cc8447018c008803f00be065c2c984ef057a0bf42aa81ed05fa1eb20cbc2bd01da0bf434484f30072065c43e845b00fa313a02fc4af00be071c14241ed9082277201fc011007e293202fc69509c100fe0f684eb064e00fc11188410b262494142818300bd088e4208327007e07b420f84eb0b260e9415e82fd0aaa27740b941ed80c60c9c01f801109e60c9c258859309ca07b41fc828483db15c413f845106390046031801101272ae454c40118022024c1f284eb06e5024e00883250b260cbc01782bd05fa03b43448093026d00fe0d0898c805f01cc1968a9880230044065802f0a2e0a3a017c03f0022018c01781ed09d603d20f6c4ef03da2acc3348357065618a20f6c51107962a642588a5c805f0af417e803f0196018c008813b0b0a172c3cf85f1155a03b429d868904460b141e182d5020a0a140ec8bff181a2d7c59e81ed005d0b5615e816e858b018c140857b0af22ae419a8a98807f004401f8585050215d42a4428f8a962ab201fc06300e62a641cd80ed0732009c07a828f09d60af417e86890b9600fc556428f87822f3201fc57509ee0b52008c01109e200fa049c72f08d900fe00884ef0126018c01f8ab3050215ec2bc885b06a20cd455c82c4843f240c49a82eb11b100fe572801109de024c03182bd007e2acc1a88819112626d410f8698807f004427784eb097a00fc07a8093073e0b6413f892503060a3c4b644bd814e02a429e421f879a32dc10f846c888303d4145850101562a9a1cfc57b0af20e7a008c011019616142a4431d90320c721cfc33512662a62008c06308820a1415e85cb112e21f4065858509e60e7c00885bd0a4214cc29a81568447088c12b444180c611644c9807d057a10ee17e82db8e963122049c43b05b6018c44b84f100e62a6400b802707c213ac29e80f5014e0e94049443b850a01cc54c8327063a01cc54c83270b2611421cfc8b503b21d7a18ecae111690b6e0398a9905b60c9c2c982bd069a23bc4d5892485b701cc54c832705b3164c2294071939a2be44e4405f92a625b42608a750682017a031c0711246018a125c351049501c65728070857f0cfc130c71f15ea217210dc5a51559064638f89570c86157c42e413788a20e4c24189fd1899026e38f895706da2f8a04bc72d0ed226f2038c09b09e213b404d80710b0a025c0658cce812f0af40318ab300e204dc10d88b506a2025c17e826101da0644344872d16ba0e7c396827f17b2096415f8bfd03de2c04421426180e2026c2c28a04843713a404d419181da1a24130409b80c601c415e8ab301360b6c076819109de068410d868904fe23f412c86d50d1a0b6433b419180c601c404d82db026e0af40c8831d089e2bc40c1843b088225944b388f3101213f44b44441917624ec510890718ca20f221dcab1098212f44ba833f093e270218ec2bd01da00e44248a330cf6250a16dc13715662654566894f11f9064627582bd00c6026c0c880ed00e21a24130813701da22d4142818315621c9c4e341919566265425686288137294403180711566026c21d85c1089e2bc41d7819105b617042c28a6b126e0c7429042db857a1c7c47187dd120e0b6c4fa443b8136289456588e2873f060c1a9431d8e8223f204dc09b073e01c418e8af103060a3a1f6ccb105090e7e0318071089e0c7604d84f2826f112c1f6409b863a0fb427588b5050a060c09b839f0876026c260439f919a2b2c4e7436d8d1210ec220431d80c601c422788b50896107c1428183026f0e7c39684c080e30c74278831d09de01c409b8a2309d609f62a18a2b144104de0388137063a0af413e84eb01ea0bf414281830322067c2b9848306da190c201c0570fbe31421b6ca75138a2c0451441ab8356233213ec31d09de01c409b82bd05fa0d44142818306da13c427580f50aaa100c50588c9133209f43d6440388062ac44ba4403897a29d42508a0d14de1e121b6c31d09e20c7420f8071050a20940c184ef026e0af417e877306da03d43248a2311922874201852514f62d8a324c0f50ee60bf432487ad8fbe312a3b9c6430e3e192625e84a10982156c55f455591ee190a1b6c4eb063901c603180710ee60a12038c31d00e213ac1b683710aaa0a121b6c31d00e213ac258890b06da15560c1831d09d613bc09b8351051e2b844b6428f898229d4147436d857a12c418e807109e213ac52485b912f6) (q (ReplayFast.packedGroup 6 0x233c2c585a084cf1cd439e833b0e5104de399813680130a3400442618b0617c212fccdb0e29092e2bd841881bb0e4406e4139800217d201dc03b0271086609d86e2815f04ec37f400984320022048c091023a004c00b8a5f047e15e4057423f93c2023c1d3402387e2008c52f422b8a260c4437688de84470d0419e89528443150c1da85231095086e10d8433085e1cc210dc9d30ea5081e31d893e83ef139412941e38f1e078c4b141a187e2068453941ed80262f320f1c42f13b507163f2802a8357092409141a192ba1e920cfcaa50551066647f864306c6217208ec091008a21c2081c1030239065e0b88005000d04962e98124812f025c6124037895a00da0bdc99713e60e2450f412582f618d207cc3830c21039e2bb83d2818f1fb44bc40a1935e270c1b18950812f025c3824011837a237a000c0110001026e0638a1e80c715dc2588355081d017e0de82fe80b710bc4ea4011855a016c27682bd00be018c02d801105861a24160843909d222d4223872a80bf017c15e806305fa016c00880a10a32026a050c05b00be171415e806300220b0c40180e6813703e4468407d888a1682031c01103ae296a02dc011058603b451982bd00220b0c03180ed0136016c0d080e70a3a01f204dc12500c603b400882c3014200e433d809b1091049615e80ed00220b0c4a140a189ca016a031c0110586065c15e80a10022076c16181250d12250c54980631091065e519812580b6139427140a180b6068452d409b8332296a03ec913128622e4476405b80220b0c02d84f280c7144c12f405d8166070202dc01103be016c03e8199050609a415e80110586296c17e805d0582076c2f6835112c2107c07f88b30d12018c5d6407d80b6004416082c3057a075c52d807d1326107c2d088491466319c4a1407d85fa03b4344809a80bb0af400882c300ba066452d88b505fa016c0f4858d099a09dc0ed81cb0bda03b4344809716762f645f58c0b0cfa05c410680a080bb016c02f82bd00fa163400882c10586076c0eb81cb0b0a296c141857501da1a2445a82fd1572277426d822b00ba2adc133836b1109017645a8521047e017203ec05b0b1a004416082c3057a075c52d88b508ae249426d8375133e017617e805d0d12025c61d405d85fa01741b685a080bb31243a1812518ce136202dc01105820af40eb81cb00ba01f40cb819f0a76016a0cfc5fd050615c42bc84e102ce18020cbc2bd0022075c52d82c3033e01f40e581db099a0b0427a85fd066e06ac44980ff032e144c1038075077626920cbc68905fa2ba4031819683570e44288834b0c3611ea0cfca1100b901f600882c30582115c02e406393da01f43ba405d8022075c15e82c30582190452d88b500ba0bf4031407d81e223b202fc01105860af416081d7033e017c52d807d08b610ea02fc16b1326017c4f3419f80220b0c160819f00fa116c1a8824b0b42025c62a4023804629820cfc01105860b040cf8011057a0b040b5419f88b2264a0cbcb950f7e16ac5cd4191946e10da09bc7230e421ca2049c4b30125039e076884901da28c4489894318ca23b204dc45700c70b2c624405d80ba255c031809a818f24140f1883a812711043b2406381ce10e2011c3ad07522262008c6f3002216140118063199e15d414040638022018c2c28023140a0a140d0819902b62b740cf82bd09e20bf407686890126164c11082810d320d6c12c811f11ce1c5c3b882dd0df5024e1a888b508ae0b2c1ff40238de6018c04980c70022161409b84ef0b82008c1fb8a6b15ca0a04290857107320ebc24a846c80470044031815b002204dc2778027018e0af417e802300c603fc572828505022f340c1857b0aea00f44a6804b038e14840c883c1078609fc3098cb711ce1c4c5df81c50e9e11843aa8a750ead04de01180c701ea0af407682fd15e5031e1408063004615e44998a99002e15ec00882850342031c56d83a5026e25344858351073d04de011897d0509031e0cc826915b632dc34c40238de60a04031801109d6056c0118a9900bf03b4370402389d609a415e82fd01fe008c19284df0b260b2c22b85d1007f03b4476402384d203fc01184eb09ca15e42b882bd05fa00440318ae5050a07640e383f9007e03b402f80c70ff20b2c22b85d10e21031e2c2852114d6126418e405f857a018c076868915ca09a407f8017004622d417e8cb70d321fe41bc88e705961d146408758807f008c2998535110900be059830080231bcc0318093005e13c427484ed01da004419b8a2515ea28b2008c02f032e145c48482bd0022017c076803f09da13c445a84e905fa164c51280c7139e0cfc1e2832d1872277409b84d7039a2faa063cc3f18060cfc0634197805e004402f80ed09da13c445a84e9032e0d440fb8a24832f03b42c98a250e5a2bd409bcaff144d017e00b80270a1a1d9201fc2bd09e21d2a017c03f00220a2402f802f068a0264017833707d9031e4e3876311f500be031803f00220a2402f819709de00bc04cc27d144500be06382bd05fa305409b832f00c600bc008805f007e0a242c980c701320af417e861308da06ac19f8402826f04dc13f8280826f004402f803f0512031c1cc8011057a0bf424181ed0805031e02f82bd01da1a2427780c7066e0982063c2bd01da1a2432184ef0e3e017c2c982bf12ad) (ReplayFast.packedGroup 6 0x13b438084a70a1e237a03dc249033a17b2024c0030112058400181b30376072403d8297053a16040e38823012a0124261834f1509012602480d880f70acc001807b011306fc27782b308b210b45328478808700146654039890630d421b81eb01d226cc24489b6806f15bc1b5402384a600e2010cba7166e0a1c3ff8b77046a03340794003812e06fc06a82f502460224159830502c205941898003007a24740328055002603f4098838d081e115c165819e8007035417c812302ca02d418982b3012e165c16081bf099a022418281e1008607a40108023071a10343ff82cb166e301c0018be680470bd42e482b3110603f406b8873081a0b2c5e18b770256086409080ae80430acc06a8313012e165c16081bf0246059404484cd03c2010c01b819b03d20be405a83cf02c20bd42e4830508ae125448c84f90c0e07440118cd70bde026c42a814f04de0b140108bf70b9a22845f0409b8362224c0bb40438566058417a8043035a226c00980fd02620e34207845705962a94095409781aa0be40918089056605840b28313016a026c27980a5007a01940208013063a03f4134838d081e115c1658096814b048c06a82f902ca02d404482b30626026c27981e1017605d405283e7176905d618982b303c20be40b284f302c2010c52783310c260a143af841105961c741a540bb89e6172422b89190c4e0e5414280bb071a103a05dc5090361026e0e6808909e6094406a82f505f2048c2e4831302ca02240b080bb09e60ea405a8a4f06620f7c23f826919ae0b7404d40bb81aa0bd414e82970626048c0b281610b9202241598457092a246431884f30a82333c2988395012a008c0e88cd70175035615982c30112035412a84f281ab048c2e4867281770acc18281bd038e02d413483cf02ea035405d8bcf16ae07bc42440d5853e035205dc021029e02ea0bac725109102ee44580bb16a504ae1598be7060a0a1c1898c07041a06d42eb862b025600f448e82a882572f9c603820d166e078405e823903d219b438e4123811202de15989a081331af45bb40898112058415983db0d7a2dd2044c2b30b2a13ac10585c3194215fc22983ad01120db405b87d702ba037409180d5054e09bc095824903c2060c0fe8bcd14be0cdc0ba84f109d62bfc04c4175915a1834486414180a205d2095c2b31942114c0ae80dd041607b41cc41239942114c159820b0a2607b456840b781120eb417c8ca108a6107c159859504160d0c05b8249191a191c1fc814103fd02de1d683130112128c05b40dd80aa103a05bc2b31942114c16981e081130eb465084530566165416084f109d6082c2e1857f052e07340e381c90c6202dc3eb80dd01ea02240d581ff010e1b62044c7d702561484044857d072212d206ec2b305f2057405a8ca108a6107c105830509ea218c28980dd074628dc23a84031942114c2ca82b30771037624183c10ebe015c604828d02f502de64685950afe13ac1d681c9038e0734105891105f2328422980b70246191c0ff80dc82470fc409140dd89e20eb41058911039a071c0e485950afe13ac05b82b30582328422985c319ae037435f40b789ea0be405a80b7090e3284159859504160c140bd845310c6068403f8436875b0acc1d6417b98122fec0f38bd681371f6c48289f302f6026c0908bbc842711442e585fa82eb05d410985e2885f16bc3d44419869220aa1fcc3f90807123c505432f8c2629b41b8832f08d90f16536813f07890f6e2ca83da86a70f7426542a58986333202fc353054a017c41642d38b2a0b041b68867081d07b62ca82d3058206b433681ec87ff1f7445280eb137d0fe60f584370fba03943ee8907195627d21fac6f50fc50fb61f4856887d7207c075878087b7170429c434b900e1de43f587b910090c7631f83c6825729ac095852084bf1a6c43441ab8c1e06ac3d440d581aa326c07e412384be0c7206ec39101ea0be42c18313191a191c09185b3078e0f6c1a5840909f603721edc1b119360352105c26b05ea082a0d0c1a1063a04c4009806286870d0c0d043c191262a8c5e643b98b5a160c00084b707e2297c1698353066e0d6c1cc82970dca15f21d6c5c311960e6a1d4c50d016a14bc660845e865b09b419643a78d3e103a1cfc15d01690e6e1ed84c6868715dc41688830f4902261fa8409011104ae1f88bef14be1e941a1812a811303640448bcc8733166c0f043798ea61cc4560874686db16542bf836b8aee15ec45b435391060c721a2c13715e90cd611187b68663145c05a863f0f250cb60c7878a85d7031c51642dd85d60b741758a75065a204c19e880c85d70bac57a883e865b061c25c887715f621a218ec3f10f490bfe1a58ab685d731f457a88a685bb25bc19e899c85b70e5c22f42d98ab621aa13fc5ad04fd0b5e2d684a48283060c0c7819b02810b560ee81d90bd90b1616b8708858706fc2cb8623077203f201bc513128e1bb401b4251838e0942160c02504da06ec34e42bf81122a42156c957182d0a3e10481d310e1053e0a78aa91715053e0a5814f17510a3605e8b3485131b3c07f827305cd0a162ff886684fb07dc4f1426983ee09a41db89e284d309a4000827d119e0a14144855901d6260a144c86d120221ba142c7870cde1ec2141c2e119521a1213fc4ad0c2909f6467833709ce233c1a0867484d3))) (q (ReplayFast.packedGroup 6 0x2c42e1888f10d603fc1d7856d114a058c44e84290d221aa443c88ad13ae07ac2418c5e80af02c408180570a7e3284447886b020a03c41b18431004e2e1207fc001115e02c6278812b00ae040c0a580b112ee26b427789df067e127c59686b113a22b54413842f130902c609584f10b8625dc277814b0162040c1d7856d0356058c4db80ff036906ae081812b09e225dc277855f09e204ac511414b8296170c29b40b18296170c1d7856f081602c402b8b76829713c40a5812b09de288a0a5c12b00ae32840a584f103561ac43fe41ab896e170c1d7856b0f52170c1d7856f081a0d42095c14b09de3284095833702062bd4471412b8b860ebc2b78ca10296234c09588e3117e2b040d5412b8296170c65088d30a82040c1d7856f0a7e22fc1b1812b084606ae20588cc825730a454e8671025630da0a5c057159101761b8837300520172081c1030a7e2794507855112e1040e2e183af0ade1034081853f13ca27142f481630edd040e000853f1151015e2e183af0ae20a0402b853f0296219402b85c3075e15c4140853f035a052c4408103084613bc2ad889e829706b402b853f029605643f080eb1389052e0d680570a7e1dbc07489c48207015c2e183af0ade14fc081840d1351040e2e183af0ae20a0429f8057111203ac07487c702b21d3202bc5c300ae052c1d7856f081a26c202bc5c309e2052c1d7856d0ade06c402b840d136e254c07fc9cd0d5227243b689d71365015e277814b00ae06e44a940579942170c29f83af0ade06ac27781b101fe0564532840b090604fc4498103190606fc1b180571186105c5d441bf985230ac20a8ba081ff1d9c532840b027e224c07f81bf06c6120c6148c2b086210da0dfc4830e62015c56c41b9937e1a444c141b592fe1a444dd41b18b860ebc2b7840d02c215c414081630d79052e0d880eb01d2052c3e581590ea5052e1fd81b101d203ac2e183af0ae20a0427781b502b2052a0dac3fb0f5e2b041ff41b18b860ebc2b88281111e13bc4358ac1114906b62e184d5075d06ae2e183af0ae20a0465088510ade06ac3cc80eb081a23320d5c5c3075e15c41408ca110a215bc2068159153e23320d4c3b703ee109420f89e90a9e278a0d1c001115d0686023813882fb03a4359417782ee051c0b3412f8a2605f2008c2b900020042061c0c3025d02be19480ae833f1c6c2b0419d8a66268a049c4ad0125065603e896c83272a540e2407d89de01f204dc09b12f101f64bc84e500f905f657d833d093a0882097c12f013105ee5ba85a9170d05de0a388da81431fcc40f80a10d65035606a86eb06c61ba20bacabd162e0cec4ad41658952118a0a7c6ed1099052e1bc876a826311ac1d5412f894e27840ca81a9025e0e94015412b91d6239429288e88247021c101411d820a0d3205cc0b90bb103e61ce846481e704b426940d58d461c8c3d580e510c101ee27780d505aa01ea06ac19d159d01ee06a815b09da041403d808d027607a40798419024e084c1c9843e81e7132452b40d5833a023406a8a57069216042f682050556179424c82cb03b630ba06ac4ed00f6160427785cb019631d2067c0f908d102ee07a822711bd02de26483508087010c26e402786e2009c07f8bba816b06e40be81e4815f10241ab40a588ba120a050c3eb0fe5026e2ce858912b5026628e84a7049e263415a89d70239025e15c83da812b2a0c549408985220b3a03ec59d0b0e25c2031c1a9032a00aa02fc20d1995012629284fe8087104c067404192da088c4a440138026276201cc37306e202a44c340378aae0dc2008c07d002100861068042802300dc00884eb0ea1004601b8011000600842168049141100861b6887f081a0d345bb8039008225640108839054215946034041869a026201bc45909d600dc008800308b2114c1b68595058215fc207804100ca16941cd860904d6085c34e85d3096a17c444940378006004422c8453006e1654160836d0afe103c4ac82a1105a0a9c10b859f0f92328c2b287f1146e21640f040118022166422c8445185d004600884f1085a116450481bf00930cbc6148a6501422ddc12f870306c61cda008c01100be06fc2798003039a07240e3816b0092114c1a68021180d01262bf89590092299452f85a503fe0b5c0a38302809301fc024405f800607240e385ed02d5004600181cd03920044229834d180e05ac010cb7712b200e45d38021029605445e18c1d025a1dfa008c1bf09e616540e381cd0b0606f40dd8003002215dc2bd83f307e2215c318803705fe017c00e83cd0a7a0ef202fc3f10092120c3fb86a10ebe015c4ac8656802306fc27980030022085c24e840d081e107c19b80888093120c21b8c30802302540df8003006e00442c184f30a42315c2064011837e13cc2ca806314be017c19b80110b720ebc20f804915ea081a031c1bb037e103c4498bcd1546250402284bd00c60f6204ac1bb037e13cc2ca858317de0254455826f193902560df84f3037628e42d28260811312ec024c493125e281c6338830806f05ac001c00303ee0acc001809509de00dc22b82cb02c21bbc5bb40378566000c2c08049006e0254044816501b9025627780b68113000c02480890326068c26480d881130acc0f08581006e103c262862e8093073400184ef00920b2c2d084ef0596115c0df81bd0566) (q (ReplayFast.packedGroup 6 0x12c50b42818096273a13fc04b100109f6025890e84e3012c3d3426980961e72130c04b0fd1097e025879084ab012c3cb4061809601842b18a2484a7012c518406b809601aa128c551008108fe248865d004d08ee02588488473012c458405b855e009a024c05b0091086e1f88026840f115410d41c58b5a0714103423594be009a0a5c0cb029508c61e580d8845f11b40134227845e213a111c4230081088627583708437249402042198f8a1e543e9877a842f2bd437c41a18c1a060c2a2407d80fa0682109c07d112103fe03e80fe824b01f4092420780fa09fa102c07d05ad080e03e89f683ef01f431841f580fa08ea0f9c07d125907be03e8a0483db01f430b41eb80fa31e20f1c07d160d05fe03e817e838b01f454541bf80fa181a0d3c07d0c5d065603e85d2832701f42de417d80fa15f20b9c335008104e603e8295027104ce3af80408237110c0204115867a0102007c3ed001d041e19f804081e301f430c409b88a6015a012c4b3004a03b44eb8132812f333425484ab069e064a03ecaeb03be01f404d8041148a0dec581407d812e01f42db85bb1336154a04dc57f0b062bac588811b08ad025e0208a4501e2026c03e85810afe23545618115118e2c4427984cd15d6075c04b8aaf1502231467485df11e2041c5344115822a2c0c1bd8b1102e6075c57541738b0215fc27984cd01362b0c03e88d501e2160c55788c519d2177c478810508ad04562c0858306a2026c56180f10b760c943c68b1b1262296455784cd0fdd03c603e8ade8137072c57540978afe160c08a845680fb076c575405b944214945114049943228ac50d40038002000a020c1bf12e20654020897502fa025c04d84f1009225da020c17d02e624540d3804104d60a0c03e883312d901060b9800110d601f44b6817d11ea097453a8af503060cdc078854500b60102078c00110d6026c3d780f115761cc43438952834f22fc000886b04b6163c03e896d15ea29dc564833707fa0fa4207895282e7026c02b841f0b8601f42d680970afe069c53587d702e5069e431809a82fb01f44b681c5000221aa04bc00110d6065404b8835101d025e04d85b50b7e025c289896312b605f428a873082fb25dc04d82cd09d603d418b8c32812f026c28f81a7103a1cc44a4809702f9069e28f89490136069c224844f0e6222fc3788952834f078c25088bf034e088c25d41a784b6256c2c881a682fb254c111817c83c7144c4ba41c58ca2203a0dfc4eb013505e61ba84cb095a159a076c27105c90266392809902f22d5a025c04b01d903ee15d80fa82cb0d1c0b241a987e60a4a025c5a1084a00042ce8589111e012c41486c30b4206a420f821b03c6056c134832d1471012e2ce85890bce09f201dc04b007506e60258846836b012c17941758096341a07cc04b0a0503c648a87af01ca09ec09a8259050623d2067c121019d030e224805680b706c4207402792be03e450180f101f2280c27589f9004e03e450182cd00b6030c4d9844d13aa0d8c0588c28804f009c50180f980b61682013c0271366030c078c4ef13e9009e013844901f1009e07c84eb070227544fc83630eb6016c46b80f1004d03e63d189ee80b703e44fa805b0f6503e607c875b0862275207cc0f900b6280c40e89ef0852275207cc0f9083e13ac06189f9136604be3e88af481f303b450140c38186280c48089d4818713c406180011129030e500895f067e13040c18187105e03e4061898b160204bc4ff40f98f6a1f3a061c5ed045a151a04cc7250e7e07bc5e7406d8aba12fa035ca7509d228b2034c36106ca256a025c04b0b3a162436040678132060c13c8259033e030c517404b8d8e19ac36f8175009601a434b867900ce01ac27881f30db501a607c806d00d103e60dc8149036a06e40df8aef01c603e452541bf803604a40da89cb11ba0afc2a240f980ce01ac15d8b5480db06d403d80f900da01ac36586330dad01a6364806900da01ac2348a410d1d03ce04989e08053020c043808d01e604a4342814f0052024c1fa41b9811a06d636886aa8097019c035804b06ce33aa025c001009505d60da8161036a1b7c15e81bf03d605d42838a7082eb07ac0dc8057057a113c20f85c903da1ea40ba81c483db01a4033893d0cb507ae66d8cea82eb15fc1ac8a6b02ea290c329417581d205d20e2c06900ce24f433141bf836a1b7c02b844f08920af403480670cfe06fc32741b980ae0af4224844f00d2019c0dc867f0c9e05840dfc2310cc906e602b82bd089e06e40df81610cbd06fe02b844f057a06e40df81610c9506fe033806b03ea06fa025c359009506fe02b841f01d2290c2bf85c902ea2af435a86b90d4e146c53541b980d2019c49e8777028506d60dc81b50dbe00040df806d18c61b020dfc6b50d02071434081bf0ca617a435785c30b620d643eb41bf837e1b220e2c6050d1506fe02b844d00d201b42938c630d5906e60da86c50d6e0fbc034806d08d106d636f800106b216bc5384145828a295442c8870828b144c2f98144836315dc1f883f3047d009e22489b9004e2ee20d6c073015602b430f412b86b601fa014c0290a2612cc09541ab8fb20b920a5c5c7134d04ae26887390995040e2a689ec80af0b2402b40ff89922a5a058c371027e2c3a02bc4f1000202c465088510162015c38584ef0206) (ReplayFast.packedGroup 6 0x20742ca817d032a07b414d80af03f20c2c3228709049625ac523401b950e279200cc06b001f003c00c820910e2073c00780190412009429488710a2606b400d80c90456070c416401b801e0064438802504d60b9400d80d30336016a00cc00f004a29f4289801b00ea00fc1318019011602040488a8d045a050a00cc01b001e009413582e50a5229f428981ad00ce16c402d80db038a237c2b68019010a0bec1cb817702da15a4101405b84d60b942948513035a0a2c07988df0262071201fc02504d60b9415b8176804b006c0078025000208e416e8260804b144c0d6803f0af209cc265805b05c60a3c012808111460bcc3ec405b807e15e428984cb04820a3c012c513004a024201fc51303ca0b8405380e304522a34104802508bd003e01f8103001d00fe1358072801f016c129803f00020a1400d826100ce012c11c8ac70596003c11f828280e70bdc14f405b8002019c025801b04720a0402d81070d65019e276800104720a7c13b806704d60bda033c073003608e41308281007e096c142806704a6099c2e783470306067c1658293010602741f78389093a31cc4f8813d14c5020e2d8821b0a0a15a42e54073803608e416b826080b70d84140405996b22f0409e8b74805305fc0f0400b8b6200a40f5805900160a0402d811f00e500a60148083053e319c14e402989da023a00ec2231929002e04780290306006c04a8463069e208c34c85b10036023c014818302ca002c04a8463069e208c02c8129011a00740f5802b0fb202d40c040958af2025a014c0010b6202540f5805b023e01641548467113a00a41554095811e13b40418239053e0a742e7803f04d60252051c1870461023e000835d010502363b284cb01130f8430540618b72006c28880608107006c11d407385522a6a02cc12d00b1016e039801b0b62064c04187a1060a007402d80ed00b204ec168831502b2069c18c82e7051215e41e9853307ce07041548ba91812307c5e2874f01a2083c0a64083803600741d083dd062a056417381b70af61a7c68483a7040d01ce00d801d00b60e7c005c5b10ff607ac00581ad003901662d8805900e6028c05580ad0ff60d0c0f5848480b316c40c980590c5a125c01340598b62064c00d801d00b6016417a834305fe0f9c073405b85ca0b8c2bc891e80b30e7c2e5801b003a0e7c02c8157010603b4044802b090e016a044c69f1a121964103408385d60bcc17f4059957204b410d82ff01da0e9c179864c8053047c2ed812c8037020c0b0829f0bba0224096808d0106058402c808902521fec2d881f500c6012c170801b0af6096413581030fea094c0148145052a036202cc2e1011204b402c82650472022412c812d023e023c129827918e6060c2a28292811f020c132823904b202240b085b103ea331c014c5130ff600a4438408981120b8a046c3ef050902262d880830c5a02342b4816100020524206803d0932078c0df81fb05ca18940448232811b023c0468148811f0ba40418161011e0b54041806302c2012c1a082a0811f1884041816102be1fec031804b05ca00bc2bc85eb06220932041c08f0106093c1498283050a048c17f8693004d048e031804b07d2086c14084211511023e12782830366023c129409d850a040c533408f85260e2463182848107048c159809d095a053c04780830486082204ec12d049e0a4c12982a9013a0a12127c40503e6172c0f9831b15dd048e035829d0246008c2a141b380d6048e159829d04e2144c2a185470a4608b4091885280c7018c276824f04a601ec27283570589018e27681b30b62018c28284970b9506ae19f8c2c80c704b41a1805b004e01cc2bb83330a3a06ac031869f08c50d0e096830284bf147c1e4416382c6095612f834b02c20954165834314fe2b1c01f434384be0d2c1af425f869608c212ac34b0002097c1a1836304d229fc12a4363868604d21afc343026a0a42133cac9007d09565648254826f04dc133434b8686015c20f817a868705841a5834306be000435e4361847203ac130435f889e015a1aec04b06b320d411c43578046252c149434d95fe012a1a5c0c306870584000823902c60d0c165434784720d0e0728260867f30c42308bc0867b086c20642a9850611dc14242a7854e20d4154433b822a012a19ac115077508be10d822e80830dfc020433186ba0102197c35f00810cb61bd804086530df4020432586ee010218ec43100810c5e1b18040860f10a4020402788de009a181c471004d0bfe239802685f30e7401342f58746009a179c3a5004d04b6096802685d70fdc01342db8b5e009a0a7c947029d06ee28882da83530d1c0d440fb8b2a03ea05ac1bb016904de25b813685bb0a0416bca8f007d0ad62b482ca8463000411c41d58d220102048c1d501210096012808b077e08c2138c2730fc9050e174826b05ca0c1c08f8271056a050a16ac309124d0a8618482a0849b2bfc129406b849a21d4276818300d6012a169c2910343068411c42cf89ca012e0258a248597012c3ba41038096040a050c04b01410b160258a2c8587012c17542bf80961f9a063c04b018d0ad602587ba80b3012c02c42b380961b82157c04b0db90aae025888c8553012c40942a7809621da150c04b12350a7e0258942853b012c519429380962692148c04b12250a1602589ec8507)))) (q (q (ReplayFast.packedGroup 6 0xe005802300ae0af422680370b2a082c27782c11136000c3858719070e1daa001c03f001613bc02b801b089a107c576817b17a6000c07281870ccd00fe00580570046006c15e844d15da04ac001888300b2198201bc00b09de002c02b80370b460af401184eb027e102400d80c3083e00fc5768c2702722f4c3be831704321e2201fc03f008f03945ba403f8926227201bc0370016015c2268023066e0af4385834918fa1daa01bc00b00ae113400d84eb00461024061816906b6027c2d184ef00fa17fc0e0830f03c100a6277800a8047002c02b844d0046006c06184a28047002c27580570b5200a200dc00b0b86015c2758023089a030c0ae8037007a03740ee81d9039a019401c83f3043634243fb81f3001607fc06184eb00ae16a404c8be5007e02246198c27014a135c00d8c30807f0ecc40a40378016015c01185a909d600a601b81328047002c02b844d004629c42d4815d00aa049a011c00b098a13ac02b85a30b5216d455c8409066e0af4226815d0006015408080290e1600fc011824903920c4c023876b030e085a023ca3f0e1a29d4387403f8016015c22685b51572000c26284eb0b4616a420482bd0b8604e40cd81fd127213e4366821302920b7c09240298016015c22685a90b6a2ae4001810102ba015403f40238016170c0148224803b109c3b0401989d6002a007cc5b18be0cb45a3400b807e0a0c000800b008e008c00e800f00320984148823900a60b2c225833900960a4a029c0230472007400c8291008e0d1c09a404b8016003c04883e9043628ec0678252808f00fc011800b00c601ec14982910506003c0058023034a08e40318ab51056032c19b85fb077601d424c896a807f094414240238126016c276800b8016008c01f82a900a6012c25d828505060c1c20d400b8016023201fc001007e002c02582a7022a022c260403f8046002c025800f052604540ea8aff076a0b1412983830a26020a011c00f004600fc06581f0807f008c0f7823b04a608c4005804b052604542154023803a008c00c805b0125008e00082390046056c165800b00a6012c1428293063a045402040238016024c025800f04c20384157829305220a7408a860d061202441138067030a0624177821b070a0ed2005c02300160a14130801d0032011c01f8283108a0a4201fc00f008e012c01f806104a5011e118806b008e002c011829d003a006404981e9010a0984033828507de01cc584829080e70554025880b030a0fbc23e82af0522048436982ed010211a41c585e280d7008c007800104720074005801904360a440488260808f01ac011400b801608c201fc03f008e0f9c0dd405380f2023c118802300a609dc1694053858613a400e80530046012c2e5820504a60a14149828315a601ca029c00f00f2056c04b82c30096103c19b828506620cbc063801d053e0b2c118809500a613a414e860d030a062409a80df01f218f41848aff0a860bb42954097801e01e40478023131e102452b800f0046012c14981b1022a093204ac079011e0a42049c01d053d0246007825d04f6039415a405b80b60a72046c33b0525022e11d80a3009501e60118079010b0074184829e80f300740298001047201e414f828505860984197833109d2020617682ef00960a7440581850312019c07081b480f3007400c829080e7003c030c21b0c0500760b18285003a0aa40308282803b007400780730102094c03c833706920d3203cc235001d01ce0428079003a13940394085801e086c0ac89ea810708bc0c6848680f300741678079052604541dd84c100ea2bfc0c1892104a501e616d801d001e13e403c8081833a011a03cc00f0436094c25082450306092443d407380960a4c11d826100f20cd2030c3070919008e025823b00020d6200ec00f003a052c11d802309da0072011c00100960b143288238803b058c00e806101ea008c22c842d18c1018600e802301ea0b1c6194047890e00fe17c822e803b00741b8803f058e0b141428317184d00fe12a8459085a0b0c62c401d89620074265800f003a12c402381a9007d011e338837306a600fe28684f2803b0c9c3de800f801e058c14182810f86124a007c01d008e068c030803f003a011c15f8135001e09f2036c7c3020e1002023c29f007e0a04023823104c22e241484067846e0c32023c01d001e016a01fc03f008e0a7c00e82810526016c00c8291000208e43cd860d0596060c033822d00da094c102815b0b9501b6671804b0a3a0802033c30d053d011e0238061807e0a7c02dcc670475002e023804b0016061c11d400b8c1a002a023c0010342002e0058290807f007414e400b80c2002a00ec03f003a0a0414184ed0f861004025401d850200fc0008047003a0aaa023c03f008e1ed409a826101d2056c165404789da012c01f805b011e019c023827e80cf13b402585c5040a0932023c4ed008d016e01f80010f6a01b4134818700320282023cc7d009500fe14084ed020e012a012c4c9007e13ac012403f808e00042dc851f03f2062a012c4c9038e03ec02382bb024e165401285770af2024c0924025857613240e380fb024e009401f80470002165403e85f70eca17e4151403f838e03ec0c788590791009601284c9038e03ec13688590b2a0aec093857b04be01f2012c1c701f6132402382bb024e) (q (ReplayFast.packedGroup 6 0x1240254005822e0012018c0310009013e0eb8004804f009c002404d8396001200ac0150009008e0118004807f00fc3e0402f805e18da025cb3d18820cb4624404983be0012023c477008d01161f1823d06de2c3a001c0030331002e51e800a805f000c01740418006087a01ec00311fd00ee529800a8073000c21c403580060902019c003079900c62d3800a805b000c495402b80060bf2013c5a900150096226800a804311240054017800a077c00580050b52002c001801f16e22c7c05e800505720b345c3810116d2042c0e584eb16de005c123802f16f5007e0ed8004802f002c0bd8329065a2e041b78b82802b0b34005401380821b9a003c00b000600142d4817b000e31240778bba802331246088bf1170e2d1403b8bba801b000c0b74009821a2caa003c00b000a16a45a2400580162bb40008017000a11340038009001a13c400f81330b4a13bc05b801510ce06fc012400d800e0034005802b180a00840098be5041a001c00b8005089a004427585d506e6184c61183cf186200d40dc8005002e054c0134009800e0764005802b0012001c00b8005089a2bb400085a50b4613ac2778373026602dc07f80151636219c07882748057074c003400980060f3c6028009005e306a004c02100262f941068051000a005c008802b02ea0024013402b800a005c0a8802782262e92010c005002e04641464013838e001e00584f10016000c00b8005089a004c0d7801f03c213ac277802113360dcc09f8c33016602a400340218016000c00981af003e00145e98b350066078400b844f089a04cc064802102d9001e6118257000e144c0bc401f800a046400b401397ca07340058bd3002e00142268011166a01342d181c909d613bc602828d0a5a177c2f0850b099e007c613813300260d4400a83b10d062d64037804514aa0f0c0158c2d063e0cac1e8838f0176206a00fcaed153a0dd402e81f7186630b40de8299052e08441ea8ba502a2306a002c00b09d6002c00280b109e2007c0168c33027e308c2778027000d00b61f2853c804f29b44a2401f81660dca003c049020e01c2002c00b185e005c613832d064a2cd461181dd180a001427781cd03b229545f28bd3185a007c0038c1b045230cc5fb881b09ae25ca00fc003185e0cb459a8017003e0a1c088830113f5007e617832d166a07746028be5002e017c30e8c8b002204445d28b75082e03da003c32302222e9401d8b74800b002c617832d166a13c40ee81d116b2301400b81d917a602640e68be5041a05c43f780051996001c0348c3301ea13d400f822917ee306c0a082f103cd007e00182870a7a00bc08889fa802f002c00b8c2f0032007c613832d064a2cd4611803d00aa07745ac84f1039a076425e8c0517ca2f4c0cb8c32803f006400f80391669007e00c8017185e0ca409f8c22802f000c008800116ea005c00f816700320dcc06a8c26803f002c277800b0022005c0138c23026e13ac00f813303b200b200fca6d0c26007c1e3402d804e004400b8c23026e295c01e81dd01321bf2013c01716ea0d6c59a80310043002c1ad8b3502762bb400885a509de0d441d8802101722d62010c3c30325007e0a3801e802f002c00c8017184e112420f801100420c5c249875c804300442498748802f002c1ba84490022184c0c88c308023005c008807e803f06ac18140118016005c59a8aed020a220c07e810116ea007c06b826f0b2a04340be8c2f0042112415280108043002c2ca8aed04de05f400b810508a6125401381ab06ea04cc2618012802f005c1438105123a00f40e681dd17a62d645f280211809005e00580c5020a012c080891d007a019402a8ba517a62dd400b802d1846013c08480cd185e1254618815300a60884613405386420f5c0e681dd17ca30140e88171041a06d2025c003020a21fa023c00b09e2000444e80291416202c0258047066e00a45058a15113a31f441b818300a6021c2a3822d1312015a029c047066e00a4505889d0096014c63e88370bfe224c1aa86a50656278402bcaff1425014e19b84c10306061c2a28836808f000c50a8935008e319c41b4047801600a4505804b00a61a1c0238a57132204541584053805226dc5058107001613ac57a8a0e809722743ea804b008203ac35d822313b5012e025800302d5012e00584eb141e13bc005844d025e282a023c0470ea60c1c3b04047863a046c4ed4041936200fc12889b6807f00fc4d8800b0002221c466804109de0b344df84eb138a0c5c3e98821008e07544c140478016000c2e080f10a3e0f1417e82ac80831d1c18e810e807f002c000803f103a0ae444380470e8d00fe4db82511361008e15c800a8007002c0018163004626dc1b480568047002c02b8163083e00a401f8c95020e008c505403f82c6276c03689e28047000c011800100520ffc53c89e2806f041c57a4023801605840ac80030135006e08384068007002c164800b0046006c0618003006e2ba405f83c3077e2a8410a8639035608ba01bc00b0006008c00d85c3019613e406040038016015c011801b089a030c2e180031272032c27c85051126323410e8655045e228c0d540038016000c27580370016008c19b8057089a107c01f86f90dee0c5c020403f8016015c011844d020204aa01bc00b0006006c02b844d16ea1bf401f80e50f05) (ReplayFast.packedGroup 3 0x2a400a80231372013400f80490902001c01a8004800f012401380190162003c00a801c80070054006803b0006009c206857b067a008c01782e0800b005c00881090011000e01180050916005401984870202000c00c802b06e6001c0138042800f000c184802c80070014245803d0032000c1838021004a02c419e80a5000d0086002803d09160c1c00c80030066121c1b98027067a001e0238c5c800b011402080210e7600c424d833d082218dc0548005002a00f40158039063a001a022c02b008a276c015804b008b008400c803109360114028404b8056009c00c873b082202c4021804b042a0016002805480a3))) (q (ReplayFast.packedGroup 2 0xdc0048493136d002600180090fa62332002c007000a107401b800b805200543b54005800600a44df8651000600a44df804f003e0054004811d102e00142f683448013000c01f88210bda05cc57a400780060054014870b114a221c20e82d8800b004c001c027067a000c05480050c6e002a002c027067a) (q (ReplayFast.packedGroup 1 0x1c0028002800f00540038005143a00243b7400380062712004c0e9083a006a002c005009e007c00380090006001c01489bf10be002a004c0030046) (ReplayFast.packedGroup 0 0x80290032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21662 : (runProg 6 (evenMask 217) (s21662,get4 s21662 0) p21662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5233,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R Z5836 u63 63) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7656 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3417⟩,⟨⟨Z285,Z5377,Z285,Z285⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z6214 u40 40) u104 104),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,(R (R Z2449 u79 79) u107 107),Z4283⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z5565 u63 63) u127 127),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6632,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2746,(R Z4787 u100 100)⟩,⟨⟨(R Z859 u85 85),Z5715,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z7147 u40 40) u74 74) u104 104),(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,(R u126 (R u121 Z2996 121) 126),Z4935⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5276 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),(R (R Z5859 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R Z7740 u28 28),Z2243,Z2243⟩,Z3517⟩,⟨⟨(R u7 Z317 7),Z5404,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,Z6352,Z1388,Z1388⟩,(R u57 Z2512 57),(R Z4498 u100 100)⟩,⟨⟨Z609,Z5610,Z609,Z609⟩,⟨(R u1 Z1663 1),Z6750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2821,(R Z4838 u100 100)⟩,⟨⟨(R u84 Z905 84),Z5748,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,(R Z7250 u28 28),Z1909,Z1909⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z4980⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5306 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1208 u20 20),Z6004,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2259,(R (R Z7777 u40 40) u104 104),Z2259,Z2259⟩,Z3824⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5454,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1434 84),Z6428,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5649 u63 63) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1729,(R (R Z6864 u40 40) u104 104),Z1729,Z1729⟩,Z2878,Z4864⟩,⟨⟨Z969,Z5779,Z969,Z969⟩,⟨Z1960,(R (R (R Z7357 u28 28) u40 40) u104 104),Z1960,Z1960⟩,(R u126 Z3302 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5353 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R (R Z6124 u74 74) u85 85),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R (R Z7845 u40 40) u104 104),Z2310,Z2310⟩,Z4060⟩,⟨⟨Z446,Z5497,Z446,Z446⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6516 u40 40) u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2665,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u80 Z800 80),(R Z5691 u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1771,Z7006,Z1771,Z1771⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z5805 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R Z7578 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5252 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z5841,Z1129,Z1129⟩,⟨Z2164,(R Z7694 u28 28),Z2164,Z2164⟩,Z3427⟩,⟨⟨Z291,(R Z5385 u107 107),Z291,Z291⟩,⟨Z1352,Z6240,Z1352,Z1352⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z4342⟩,⟨⟨Z550,(R (R Z5580 u63 63) u127 127),Z550,Z550⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6652,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R Z2770 u85 85),Z4797⟩,⟨⟨Z884,Z5730,Z884,Z884⟩,⟨Z1879,(R (R (R Z7164 u40 40) u74 74) u104 104),Z1879,Z1879⟩,(R u57 Z3021 57),(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),(R (R Z5865 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z7750 u28 28),Z2247,Z2247⟩,Z3546⟩,⟨⟨(R u71 Z322 71),(R (R Z5411 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z6368,Z1392,Z1392⟩,(R u121 Z2541 121),Z4539⟩,⟨⟨Z631,(R Z5618 u107 107),Z631,Z631⟩,⟨(R u65 Z1694 65),Z6757,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2850 u63 63),(R Z4843 u100 100)⟩,⟨⟨Z909,(R Z5756 u107 107),Z909,Z909⟩,⟨Z1920,(R Z7254 u28 28),Z1920,Z1920⟩,(R u116 Z3117 116),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5312 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1219 84),Z6020,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2280,(R (R Z7787 u40 40) u104 104),Z2280,Z2280⟩,Z3895⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5467,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1438 84),Z6448,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 Z2602 116),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1755,Z6903,Z1755,Z1755⟩,(R u116 Z2905 116),(R Z4869 u107 107)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5785 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7491 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3306 126),(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5361 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z6150 u40 40) u74 74) u104 104),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z456,(R (R Z5505 u63 63) u127 127),Z456,Z456⟩,⟨Z1553,(R Z6548 u28 28),Z1553,Z1553⟩,(R u116 (R u84 Z2699 84) 116),(R Z4742 u107 107)⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5695 u100 100),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1791,(R (R (R Z7048 u40 40) u74 74) u104 104),Z1791,Z1791⟩,(R u121 Z2953 121),Z4892⟩,⟨⟨Z1076,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1076,Z1076⟩,⟨Z2083,(R Z7594 u28 28),Z2083,Z2083⟩,Z3372,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5264,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),Z5848,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7723 u40 40) u104 104),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3489⟩,⟨⟨Z295,Z5390,Z295,Z295⟩,⟨Z1368,(R Z6256 u28 28),Z1368,Z1368⟩,(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),Z4430⟩,⟨⟨(R u80 Z577 80),(R (R Z5585 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u80 Z1638 80),(R (R Z6674 u40 40) u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u126 Z2806 126),Z4811⟩,⟨⟨(R u84 Z892 84),(R (R Z5737 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R Z7205 u28 28),Z1897,Z1897⟩,(R u57 Z3034 57),Z4950⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5292,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1196,(R (R Z5871 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2251,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2251,Z2251⟩,Z3645⟩,⟨⟨(R u71 Z329 71),(R (R Z5417 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1424,(R (R Z6384 u40 40) u104 104),Z1424,Z1424⟩,(R u121 Z2550 121),Z4578⟩,⟨⟨(R Z646 u79 79),Z5634,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z6834 u40 40) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2855,(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z7262,Z1924,Z1924⟩,(R u126 (R u121 Z3157 121) 126),Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5326 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1223,Z6060,Z1223,Z1223⟩,⟨(R (R Z2289 u100 100) u107 107),Z7795,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u1 Z398 1),(R Z5475 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z6468 u85 85),Z1447,Z1447⟩,Z2626,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5670 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R Z6920 u85 85),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2922 116),(R Z4874 u107 107)⟩,⟨⟨(R u84 Z1008 84),(R Z5793 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z7522 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319,Z5038⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5366,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),Z6172,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2345 u110 110),Z4239⟩,⟨⟨Z503,Z5517,Z503,Z503⟩,⟨Z1559,Z6572,Z1559,Z1559⟩,(R u116 (R u84 Z2710 84) 116),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z7123 u40 40) u74 74) u104 104),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2957 121),Z4899⟩,⟨⟨Z1088,Z5824,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R Z7623 u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),Z5853,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z7735 u28 28),Z2207,Z2207⟩,Z3500⟩,⟨⟨(R u7 Z302 7),Z5399,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1381,Z6272,Z1381,Z1381⟩,(R u80 Z2499 80),(R Z4470 u100 100)⟩,⟨⟨(R u80 Z590 80),Z5604,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u80 Z1651 80),Z6714,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u126 Z2813 126),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),(R (R Z5742 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R Z7227 u85 85),Z1902,Z1902⟩,Z3071,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5299,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1203 u20 20),Z5976,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2255,Z7769,Z2255,Z2255⟩,Z3756⟩,⟨⟨(R u7 Z335 7),(R (R Z5445 u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1429 84),Z6408,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2570,(R Z4599 u107 107)⟩,⟨⟨(R Z651 u79 79),Z5641,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1718,(R Z6845 u28 28),Z1718,Z1718⟩,(R Z2873 u127 127),Z4860⟩,⟨⟨(R u84 Z944 84),Z5775,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7274,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126),Z5013⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5346,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R (R Z6082 u40 40) u104 104),Z1235,Z1235⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z7823 u40 40) u104 104),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z4042⟩,⟨⟨(R u65 Z430 65),(R (R Z5493 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6492 u85 85),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2634 u52 52) u179 179),Z4722⟩,⟨⟨(R u80 Z796 80),(R (R Z5678 u100 100) u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1764 u100 100),(R (R (R Z6996 u28 28) u40 40) u104 104),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2941 57),Z4881⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5800 u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1996 7),Z7531,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3323,Z5043⟩⟩,⟨⟨⟨Z267,(R (R Z5372 u63 63) u127 127),Z267,Z267⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6192,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2403,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z519,Z5545,Z519,Z519⟩,⟨Z1584,Z6592,Z1584,Z1584⟩,Z2738,Z4779⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R (R Z7134 u28 28) u74 74),Z1822,Z1822⟩,(R u121 Z2962 121),(R Z4925 u100 100)⟩,⟨⟨Z1114,(R (R Z5831 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R (R Z7648 u28 28) u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388,Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5245,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5837 u63 63) u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7659 u85 85),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨Z287,Z5378,Z287,Z287⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z6216 u40 40) u104 104),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z4291⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5571 u63 63) u127 127),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z6634 u40 40) u104 104),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,Z2766,(R Z4790 u107 107)⟩,⟨⟨Z864,(R (R Z5716 u63 63) u127 127),Z864,Z864⟩,⟨Z1871,(R (R (R Z7153 u40 40) u74 74) u104 104),Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5277 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R (R Z5861 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2244,(R (R (R Z7743 u28 28) u40 40) u104 104),Z2244,Z2244⟩,Z3519⟩,⟨⟨(R u71 Z318 71),Z5406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z6356 u85 85),Z1389,Z1389⟩,(R u57 Z2515 57),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨Z615,Z5611,Z615,Z615⟩,⟨(R u1 Z1672 1),Z6751,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,(R Z4839 u100 100)⟩,⟨⟨(R u84 Z906 84),(R (R Z5749 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,(R Z7251 u28 28),Z1911,Z1911⟩,(R u116 Z3105 116),Z4984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5308,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1209 84),Z6008,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,Z7778,Z2260,Z2260⟩,Z3854⟩,⟨⟨(R u71 Z363 71),(R (R Z5463 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1435 84),(R (R Z6430 u40 40) u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u116 Z2589 116),(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5652 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1743,(R (R Z6869 u40 40) u104 104),Z1743,Z1743⟩,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),Z4865⟩,⟨⟨(R u84 Z997 84),Z5781,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1969,(R Z7358 u28 28),Z1969,Z1969⟩,(R u126 Z3303 126),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5354 u100 100) u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 Z1265 121),(R Z6136 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2313,Z4079⟩,⟨⟨Z450,(R (R Z5498 u63 63) u127 127),Z450,Z450⟩,⟨(R (R Z1497 u85 85) u94 94),Z6532,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u116 Z2694 116),Z4737⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1773,Z7008,Z1773,Z1773⟩,(R u121 Z2949 121),Z4889⟩,⟨⟨Z1032,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨(R u71 Z2021 71),(R Z7591 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5254 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),Z7697,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3428⟩,⟨⟨Z292,(R Z5386 u107 107),Z292,Z292⟩,⟨Z1355,Z6244,Z1355,Z1355⟩,Z2454,Z4391⟩,⟨⟨Z555,Z5582,Z555,Z555⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R Z6656 u40 40) u104 104),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,(R Z2771 u85 85),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5731 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R Z7178 u28 28),Z1888,Z1888⟩,(R u57 Z3022 57),Z4944⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5285,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1177 u85 85),(R (R Z5867 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2248,(R Z7751 u28 28),Z2248,Z2248⟩,Z3547⟩,⟨⟨(R u71 Z325 71),Z5413,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,Z6376,Z1393,Z1393⟩,(R u121 Z2542 121),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z632,(R (R (R Z5624 u63 63) u107 107) u127 127),Z632,Z632⟩,⟨(R u65 Z1695 65),(R (R Z6759 u40 40) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2851 u63 63),(R Z4844 u100 100)⟩,⟨⟨Z910,(R Z5757 u107 107),Z910,Z910⟩,⟨Z1921,Z7258,Z1921,Z1921⟩,Z3120,(R Z4992 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5315 u100 100),Z88,Z88⟩,⟨(R u84 Z1220 84),Z6028,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2281,(R (R Z7790 u40 40) u104 104),Z2281,Z2281⟩,Z3975⟩,⟨⟨Z387,Z5469,Z387,Z387⟩,⟨Z1439,(R Z6452 u85 85),Z1439,Z1439⟩,Z2611,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z5663 u100 100) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z6905 u85 85),Z1756,Z1756⟩,(R u116 Z2909 116),(R Z4870 u107 107)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5786,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1975 u110 110),(R (R Z7502 u28 28) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3315 u127 127),(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z6152 u40 40) u74 74) u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2339,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z459,(R (R Z5507 u63 63) u127 127),Z459,Z459⟩,⟨Z1554,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1554,Z1554⟩,(R u116 (R u84 Z2701 84) 116),Z4746⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z5696 u100 100),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1803,(R Z7087 u74 74),Z1803,Z1803⟩,(R u121 Z2954 121),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z1077,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z7597,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R (R Z7724 u40 40) u104 104),Z2194,Z2194⟩,Z3491⟩,⟨⟨Z296,Z5395,Z296,Z296⟩,⟨Z1372,Z6260,Z1372,Z1372⟩,(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),Z4446⟩,⟨⟨(R u80 Z579 80),(R (R Z5586 u63 63) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u80 Z1640 80),(R (R Z6680 u40 40) u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u126 Z2807 126),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),Z5738,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R (R Z7210 u40 40) u104 104),Z1898,Z1898⟩,(R u121 Z3046 121),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1197,(R (R Z5872 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2252,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2252,Z2252⟩,Z3649⟩,⟨⟨(R u71 Z332 71),(R (R Z5430 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1425 84),Z6392,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2551 121),(R Z4590 u107 107)⟩,⟨⟨(R Z647 u79 79),Z5636,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1703 65),(R Z6839 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2863,Z4849⟩,⟨⟨(R Z940 u20 20),(R (R Z5767 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z7264,Z1931,Z1931⟩,(R u126 Z3195 126),Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1224,(R Z6064 u28 28),Z1224,Z1224⟩,⟨(R (R Z2290 u100 100) u107 107),(R (R Z7798 u40 40) u104 104),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z4019⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z6472 u85 85),Z1458,Z1458⟩,Z2630,Z4709⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R Z6949 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2928 u104 104),(R (R (R Z4875 u63 63) u107 107) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5794 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1992 7),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5367,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z6180,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2346 u110 110),Z4240⟩,⟨⟨Z514,(R Z5526 u100 100),Z514,Z514⟩,⟨Z1574,Z6576,Z1574,Z1574⟩,(R u116 (R Z2713 u100 100) 116),(R Z4772 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5703 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z7128 u28 28) u74 74),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2958 121),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5826,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),(R (R Z7624 u40 40) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5271,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),Z5854,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u171 171),(R (R (R Z7736 u28 28) u40 40) u104 104),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3501⟩,⟨⟨(R u7 Z304 7),Z5401,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R (R Z6276 u40 40) u104 104),Z1384,Z1384⟩,(R (R Z2501 u104 104) u110 110),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u80 Z591 80),Z5606,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u80 Z1652 80),(R (R Z6726 u40 40) u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u126 Z2815 126),Z4828⟩,⟨⟨(R u84 Z902 84),Z5743,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1903,(R Z7229 u85 85),Z1903,Z1903⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z4969⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5301,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1205 u20 20),(R Z5984 u85 85),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2256,(R (R Z7771 u40 40) u104 104),Z2256,Z2256⟩,Z3820⟩,⟨⟨(R u7 Z337 7),(R Z5446 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1430,(R Z6412 u28 28),Z1430,Z1430⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4610 u107 107)⟩,⟨⟨Z652,(R (R Z5642 u63 63) u127 127),Z652,Z652⟩,⟨Z1723,Z6848,Z1723,Z1723⟩,(R Z2875 u127 127),Z4861⟩,⟨⟨(R u84 Z945 84),Z5776,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z7283 u40 40) u104 104),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126),Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5348,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z6100,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2294 u100 100),(R (R Z7824 u40 40) u104 104),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z4055⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6496 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u116 Z2645 116),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u80 Z797 80),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1765,(R Z6997 u28 28),Z1765,Z1765⟩,(R u57 Z2945 57),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1997 7),(R (R Z7547 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325,Z5045⟩⟩,⟨⟨⟨Z268,(R Z5373 u107 107),Z268,Z268⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6202,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2405,Z4262⟩,⟨⟨Z522,Z5549,Z522,Z522⟩,⟨Z1590,Z6600,Z1590,Z1590⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4782⟩,⟨⟨(R u65 Z847 65),Z5712,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R (R (R Z7140 u40 40) u74 74) u104 104),Z1827,Z1827⟩,(R u121 Z2963 121),(R Z4928 u107 107)⟩,⟨⟨Z1118,Z5832,Z1118,Z1118⟩,⟨Z2136,(R (R Z7649 u28 28) u85 85),Z2136,Z2136⟩,Z3412,Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5248 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1127 u85 85) u94 94),Z5839,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨Z289,Z5380,Z289,Z289⟩,⟨(R (R Z1340 u74 74) u94 94),Z6224,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,(R (R Z2451 u79 79) u127 127),Z4299⟩,⟨⟨Z546,Z5575,Z546,Z546⟩,⟨Z1606,(R (R Z6636 u40 40) u104 104),Z1606,Z1606⟩,(R Z2767 u85 85),Z4791⟩,⟨⟨Z873,(R Z5722 u107 107),Z873,Z873⟩,⟨Z1873,(R Z7154 u74 74),Z1873,Z1873⟩,(R u126 (R u121 Z2998 121) 126),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5281 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R Z7744 u28 28),Z2245,Z2245⟩,Z3521⟩,⟨⟨(R u71 Z319 71),(R (R Z5407 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,Z6360,Z1390,Z1390⟩,(R u57 Z2518 57),(R Z4518 u107 107)⟩,⟨⟨Z620,Z5615,Z620,Z620⟩,⟨(R u65 Z1689 65),Z6753,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2826,(R (R Z4840 u100 100) u107 107)⟩,⟨⟨Z907,(R (R Z5752 u63 63) u127 127),Z907,Z907⟩,⟨Z1914,(R (R (R Z7252 u28 28) u40 40) u104 104),Z1914,Z1914⟩,(R u116 Z3114 116),Z4985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5309 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,(R (R Z6010 u40 40) u104 104),Z1212,Z1212⟩,⟨Z2261,Z7779,Z2261,Z2261⟩,Z3866⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5464 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1436,(R (R Z6432 u40 40) u104 104),Z1436,Z1436⟩,(R u116 Z2598 116),Z4623⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5658 u100 100),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1744,(R (R Z6874 u40 40) u104 104),Z1744,Z1744⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4866⟩,⟨⟨(R u84 Z998 84),(R (R Z5782 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7359 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 Z3304 126),(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5358 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u121 Z1268 121),(R Z6144 u74 74),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4083⟩,⟨⟨Z452,(R (R Z5502 u63 63) u127 127),Z452,Z452⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6536 u28 28),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4739 u100 100)⟩,⟨⟨(R u80 Z804 80),(R Z5693 u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1782,(R (R Z7017 u40 40) u104 104),Z1782,Z1782⟩,(R u121 Z2950 121),Z4890⟩,⟨⟨Z1044,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355,(R (R Z5053 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5256 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z5843,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7700 u40 40) u104 104),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3443⟩,⟨⟨Z293,(R Z5388 u107 107),Z293,Z293⟩,⟨Z1358,(R Z6248 u85 85),Z1358,Z1358⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4416⟩,⟨⟨Z561,(R (R Z5583 u63 63) u127 127),Z561,Z561⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6664,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2800 126),Z4807⟩,⟨⟨(R Z887 u20 20),Z5734,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z7203 u85 85),Z1893,Z1893⟩,(R u57 Z3032 57),Z4947⟩⟩,⟨⟨⟨Z35,Z5288,Z35,Z35⟩,⟨Z1182,(R (R Z5868 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2249,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2249,Z2249⟩,Z3550⟩,⟨⟨(R u71 Z326 71),(R (R Z5414 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1422 84),Z6380,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2544 121),(R Z4555 u107 107)⟩,⟨⟨Z635,(R (R Z5631 u63 63) u127 127),Z635,Z635⟩,⟨(R u65 Z1698 65),(R (R Z6774 u40 40) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2852,(R Z4845 u100 100)⟩,⟨⟨Z915,(R Z5758 u107 107),Z915,Z915⟩,⟨Z1922,(R (R Z7260 u40 40) u104 104),Z1922,Z1922⟩,(R u126 (R u121 Z3155 121) 126),(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1221 84),Z6048,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2284,Z7791,Z2284,Z2284⟩,(R Z4002 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R Z5472 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1440 84),(R (R Z6456 u28 28) u85 85),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2613,Z4693⟩,⟨⟨(R u7 Z719 7),(R Z5665 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6906,Z1757,Z1757⟩,(R u116 Z2911 116),(R Z4871 u107 107)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5787 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7505 u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3317,Z5032⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5363,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6160 u74 74),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2342 u110 110),Z4211⟩,⟨⟨Z461,(R (R Z5508 u63 63) u127 127),Z461,Z461⟩,⟨Z1555,(R (R (R Z6552 u28 28) u40 40) u104 104),Z1555,Z1555⟩,(R u116 (R u84 Z2705 84) 116),Z4747⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z7090 u40 40) u74 74) u104 104),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2955 121),Z4896⟩,⟨⟨Z1079,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R (R Z7607 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5267 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z7733 u28 28),Z2196,Z2196⟩,Z3495⟩,⟨⟨Z297,(R (R Z5396 u63 63) u127 127),Z297,Z297⟩,⟨Z1373,Z6264,Z1373,Z1373⟩,(R u80 Z2487 80),Z4462⟩,⟨⟨Z582,(R (R (R Z5597 u63 63) u100 100) u127 127),Z582,Z582⟩,⟨(R u80 Z1642 80),(R (R Z6688 u40 40) u104 104),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u126 Z2809 126),Z4816⟩,⟨⟨Z897,Z5739,Z897,Z897⟩,⟨Z1899,Z7218,Z1899,Z1899⟩,(R u121 Z3048 121),(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1198,Z5962,Z1198,Z1198⟩,⟨Z2253,(R Z7763 u28 28),Z2253,Z2253⟩,Z3661⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5431 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1427,Z6400,Z1427,Z1427⟩,Z2556,(R Z4591 u107 107)⟩,⟨⟨(R Z649 u79 79),(R (R Z5637 u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1706,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1706,Z1706⟩,Z2864,Z4853⟩,⟨⟨(R Z942 u20 20),Z5772,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z7267 u40 40) u104 104),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3197 126),Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1226 84),Z6068,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2291 u107 107),(R (R Z7808 u40 40) u104 104),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z4022⟩,⟨⟨(R u65 Z427 65),Z5484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z6476 u40 40) u85 85) u104 104),Z1461,Z1461⟩,Z2631,Z4716⟩,⟨⟨(R u7 Z725 7),(R (R Z5673 u100 100) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R Z6972 u28 28) u85 85),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2939 57),Z4877⟩,⟨⟨(R u84 Z1010 84),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1993 7),(R Z7527 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z5369,Z247,Z247⟩,⟨Z1282,Z6184,Z1282,Z1282⟩,Z2401,Z4246⟩,⟨⟨Z515,(R (R (R Z5531 u63 63) u100 100) u127 127),Z515,Z515⟩,⟨Z1580,Z6580,Z1580,Z1580⟩,Z2719,Z4774⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R (R (R Z7132 u28 28) u40 40) u74 74) u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2960 121),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5827 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),(R (R Z7633 u28 28) u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385,(R (R Z5207 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5273,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1149 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u171 171),(R Z7737 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3503⟩,⟨⟨(R u7 Z308 7),(R (R Z5402 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1385,Z6284,Z1385,Z1385⟩,Z2507,(R Z4482 u100 100)⟩,⟨⟨(R Z596 u74 74),(R (R Z5607 u63 63) u127 127),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R Z1654 u94 94),(R (R Z6738 u28 28) u74 74),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u126 Z2816 126),(R Z4829 u107 107)⟩,⟨⟨(R u84 Z903 84),Z5745,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1905,(R (R Z7243 u40 40) u104 104),Z1905,Z1905⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z4977⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5302 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1206,(R Z5992 u28 28),Z1206,Z1206⟩,⟨Z2257,Z7772,Z2257,Z2257⟩,Z3821⟩,⟨⟨(R u7 Z340 7),(R Z5450 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1431 84),Z6416,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4614 u107 107)⟩,⟨⟨Z657,Z5643,Z657,Z657⟩,⟨Z1724,(R (R Z6851 u40 40) u104 104),Z1724,Z1724⟩,(R Z2876 u127 127),Z4862⟩,⟨⟨(R u84 Z948 84),Z5777,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1956,(R Z7337 u85 85),Z1956,Z1956⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5017⟩⟩,⟨⟨⟨Z141,Z5350,Z141,Z141⟩,⟨(R u57 Z1242 57),(R Z6104 u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z7827,Z2295,Z2295⟩,Z4058⟩,⟨⟨(R Z436 u74 74),Z5495,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6500,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u116 Z2646 116),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u80 Z798 80),(R Z5685 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1767,Z7001,Z1767,Z1767⟩,(R u57 Z2946 57),Z4884⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5803 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2016 71),(R (R Z7557 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5374,Z269,Z269⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6208,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2412,Z4271⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5550 u63 63) u127 127),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z6610 u40 40) u104 104),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5713,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z7142 u74 74),Z1833,Z1833⟩,(R u121 Z2964 121),Z4932⟩,⟨⟨Z1121,Z5833,Z1121,Z1121⟩,⟨Z2145,(R Z7652 u85 85),Z2145,Z2145⟩,Z3413,Z5219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5249 u100 100) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1128 u94 94),Z5840,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7693 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z290,(R (R Z5381 u63 63) u127 127),Z290,Z290⟩,⟨Z1341,Z6232,Z1341,Z1341⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z548,(R (R Z5576 u63 63) u127 127),Z548,Z548⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6644,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2769 u85 85),Z4794⟩,⟨⟨Z882,(R (R (R Z5724 u63 63) u107 107) u127 127),Z882,Z882⟩,⟨Z1876,(R (R (R Z7163 u40 40) u74 74) u104 104),Z1876,Z1876⟩,(R u57 Z3020 57),Z4941⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5282 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z5864,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2246,Z2246⟩,Z3545⟩,⟨⟨(R u71 Z321 71),Z5410,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z6364 u28 28),Z1391,Z1391⟩,(R u121 Z2538 121),(R Z4519 u107 107)⟩,⟨⟨Z621,(R (R Z5616 u63 63) u127 127),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z6754 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2848,(R Z4842 u100 100)⟩,⟨⟨Z908,(R Z5754 u107 107),Z908,Z908⟩,⟨Z1919,(R Z7253 u28 28),Z1919,Z1919⟩,(R u116 Z3115 116),Z4989⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5311 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1215 84),(R (R Z6012 u40 40) u104 104),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2262,Z7783,Z2262,Z2262⟩,Z3868⟩,⟨⟨(R u71 Z366 71),Z5466,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1437 84),Z6440,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 Z2599 116),Z4633⟩,⟨⟨(R u80 Z680 80),(R Z5661 u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1746,(R (R Z6875 u40 40) u104 104),Z1746,Z1746⟩,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5784,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7367,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 Z3305 126),(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5359 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z6148 u74 74),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4100⟩,⟨⟨Z453,Z5504,Z453,Z453⟩,⟨(R Z1499 u85 85),(R Z6544 u28 28),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u116 Z2697 116),Z4741⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R Z5694 u100 100),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1788,(R (R Z7043 u28 28) u74 74),Z1788,Z1788⟩,(R u121 Z2951 121),Z4891⟩,⟨⟨Z1046,(R Z5812 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z7593 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1137 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7713 u40 40) u104 104),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3447⟩,⟨⟨Z294,(R (R (R Z5389 u63 63) u107 107) u127 127),Z294,Z294⟩,⟨Z1361,Z6252,Z1361,Z1361⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z5584,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1637,Z6672,Z1637,Z1637⟩,(R u126 Z2803 126),Z4808⟩,⟨⟨(R u84 Z891 84),Z5736,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z7204,Z1894,Z1894⟩,(R u57 Z3033 57),Z4948⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5291 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,(R (R Z5870 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2250,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2250,Z2250⟩,Z3611⟩,⟨⟨(R u71 Z328 71),(R (R Z5416 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1423,(R (R Z6382 u40 40) u104 104),Z1423,Z1423⟩,(R u121 Z2547 121),Z4559⟩,⟨⟨Z644,Z5632,Z644,Z644⟩,⟨(R u65 Z1700 65),(R (R Z6813 u40 40) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2854,(R Z4847 u100 100)⟩,⟨⟨Z917,(R Z5759 u107 107),Z917,Z917⟩,⟨Z1923,Z7261,Z1923,Z1923⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R Z6056 u85 85),Z1222,Z1222⟩,⟨Z2287,Z7793,Z2287,Z2287⟩,Z4011⟩,⟨⟨(R u1 Z392 1),(R Z5474 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1443,(R Z6460 u85 85),Z1443,Z1443⟩,Z2625,Z4695⟩,⟨⟨(R u7 Z720 7),(R Z5668 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z6912 u40 40) u104 104),Z1758,Z1758⟩,(R u116 Z2917 116),(R Z4872 u107 107)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5788 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,(R Z7512 u28 28),Z1977,Z1977⟩,Z3318,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5364 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),(R Z6168 u74 74),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2344 u110 110),(R Z4218 u107 107)⟩,⟨⟨Z462,(R Z5509 u100 100),Z462,Z462⟩,⟨Z1556,(R Z6568 u28 28),Z1556,Z1556⟩,(R u116 (R u84 Z2707 84) 116),Z4749⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5700 u100 100),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R Z1814 u100 100),(R (R (R Z7102 u40 40) u74 74) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2956 121),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z1082,(R (R Z5822 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R (R Z7613 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5268 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z7734 u28 28),Z2198,Z2198⟩,Z3498⟩,⟨⟨Z298,Z5397,Z298,Z298⟩,⟨Z1378,Z6268,Z1378,Z1378⟩,(R u80 Z2490 80),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u80 Z589 80),Z5598,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u80 Z1649 80),Z6708,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u126 Z2812 126),Z4824⟩,⟨⟨Z899,Z5741,Z899,Z899⟩,⟨Z1900,(R (R Z7222 u40 40) u104 104),Z1900,Z1900⟩,(R u121 Z3059 121),Z4964⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5297 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1202,Z5964,Z1202,Z1202⟩,⟨Z2254,(R Z7765 u28 28),Z2254,Z2254⟩,Z3663⟩,⟨⟨Z334,(R (R Z5442 u63 63) u127 127),Z334,Z334⟩,⟨(R u84 Z1428 84),(R Z6404 u85 85),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2560,(R Z4595 u107 107)⟩,⟨⟨Z650,Z5639,Z650,Z650⟩,⟨Z1712,(R Z6844 u28 28),Z1712,Z1712⟩,(R Z2872 u127 127),(R Z4859 u107 107)⟩,⟨⟨Z943,(R (R Z5773 u63 63) u127 127),Z943,Z943⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z7273 u40 40) u104 104),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3200 126),(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5345,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1232,Z6080,Z1232,Z1232⟩,⟨(R (R Z2292 u100 100) u107 107),(R (R Z7809 u40 40) u104 104),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z4030⟩,⟨⟨(R u65 Z428 65),(R (R Z5487 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R Z6484 u85 85),Z1464,Z1464⟩,Z2632,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R u80 Z795 80),(R (R Z5676 u100 100) u107 107),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1762 u100 100),(R Z6982 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2940 57),Z4878⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5798 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1995 7),(R Z7528 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3322,Z5042⟩⟩,⟨⟨⟨Z265,Z5371,Z265,Z265⟩,⟨Z1288,(R Z6188 u85 85),Z1288,Z1288⟩,Z2402,Z4248⟩,⟨⟨Z517,Z5532,Z517,Z517⟩,⟨Z1581,(R (R Z6584 u40 40) u104 104),Z1581,Z1581⟩,Z2735,(R Z4775 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z7133 u28 28) u74 74),Z1820,Z1820⟩,(R u121 Z2961 121),Z4921⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5828,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R (R (R (R Z7647 u28 28) u40 40) u85 85) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386,(R Z5210 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5275,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1161 71),Z5858,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z7738 u28 28),Z2242,Z2242⟩,Z3505⟩,⟨⟨(R u7 Z314 7),Z5403,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1387,Z6292,Z1387,Z1387⟩,(R u57 Z2509 57),(R Z4486 u100 100)⟩,⟨⟨Z599,(R Z5608 u107 107),Z599,Z599⟩,⟨Z1659,(R (R (R Z6743 u40 40) u74 74) u104 104),Z1659,Z1659⟩,(R u126 Z2818 126),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z5746 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1908,(R Z7248 u28 28),Z1908,Z1908⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5305,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1207 u20 20),Z5996,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2258,Z7775,Z2258,Z2258⟩,Z3823⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1433,Z6424,Z1433,Z1433⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5646 u63 63) u127 127),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1726,(R (R Z6858 u40 40) u104 104),Z1726,Z1726⟩,(R Z2877 u127 127),Z4863⟩,⟨⟨(R u84 Z952 84),(R (R Z5778 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,(R Z7353 u28 28),Z1957,Z1957⟩,(R u126 Z3301 126),Z5019⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5351 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1245 57),(R Z6120 u74 74),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2306,(R (R Z7843 u40 40) u104 104),Z2306,Z2306⟩,Z4059⟩,⟨⟨Z443,Z5496,Z443,Z443⟩,⟨Z1485,(R (R Z6514 u40 40) u104 104),Z1485,Z1485⟩,(R u116 Z2649 116),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1770,(R (R Z7004 u40 40) u104 104),Z1770,Z1770⟩,(R u57 Z2947 57),Z4887⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5804 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2018 71),(R (R Z7558 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,Z5047⟩⟩,⟨⟨⟨Z270,Z5375,Z270,Z270⟩,⟨(R Z1336 u94 94),Z6212,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2429,Z4275⟩,⟨⟨(R Z543 u107 107),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z6612 u40 40) u104 104),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4785⟩,⟨⟨(R u65 Z853 65),Z5714,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),(R Z7145 u74 74),(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,(R u126 (R u121 Z2992 121) 126),Z4933⟩,⟨⟨(R (R Z1123 u85 85) u94 94),(R (R Z5834 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z2151,(R (R (R Z7655 u40 40) u85 85) u104 104),Z2151,Z2151⟩,Z3415,(R (R Z5221 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21662 ok21662)
