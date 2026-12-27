import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s27075 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523944) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 136347495612456) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 134701181108260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 87971265839130) (lf 2023543) (lf 2023543))) (node (node (lf 79791760605869320014209030) (lf 9060728922) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709976289488437388) (lf 105560230428736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307530437) (lf 6272568599774962565128) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 8191327236412815376420) (lf 3195157) (lf 3195157))) (node (node (lf 14026940553) (lf 5771984920) (lf 14026940553) (lf 14026940553)) (node (lf 12752076954) (lf 116556688949324) (lf 12752076954) (lf 12752076954)) (node (lf 1827022) (lf 891787499989942280) (lf 1827022) (lf 1827022)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397517) (lf 954848890023739420) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571875973) (lf 1035953267077333092) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273269289) (lf 7453223277486374420500) (lf 57731273269289) (lf 57731273269289)) (lf 3408249))) (node (node (node (lf 1335431) (lf 954873081225707592) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 864785691555921964) (lf 15503581351) (lf 15503581351)) (node (lf 12249124496039062568972) (lf 1103503966308384816) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905708437720) (lf 101166211137574) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 136348502573176) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1035933474257322048) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 693629116385280008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3391773) (lf 1071957877524906022) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 126450683002904) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1117019159478976588) (lf 1564847) (lf 1564847)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 7453376422963449479230) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 85770363551772) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 1103486371437723656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 972865490509299734) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 136347495530503) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1116987273641558060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1103503967650562116) (lf 16040730831) (lf 16040730831)) (node (lf 14093884496544902529118) (lf 107762877792324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 385031) (lf 116553870016536) (lf 385031) (lf 385031)) (node (lf 12953460909) (lf 109958276939848) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 8191093033839028895752) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 101166479114282) (lf 3244331) (lf 3244331))) (node (node (lf 1237015) (lf 900805692213231644) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 1026937270387376212) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7453178237092054122508) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408225) (lf 8191264204709729747014) (lf 3408225) (lf 3408225))) (node (node (lf 106113677910173) (lf 1026926274868150312) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 1103503963892465676) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 7305703369191469744150) (lf 16040911055) (lf 16040911055)) (lf 9328754712))) (node (node (node (lf 188423) (lf 126450683002891) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 94566456442924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 720652915320127496) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 105558888153112) (lf 1695903) (lf 1695903)) (node (lf 12819161239) (lf 109959619231816) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 8191147077034557440008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 8781541988576371720240) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 864776898818342940) (lf 1269787) (lf 1269787)) (node (lf 55530505150531) (lf 125352782102614) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526567) (lf 7969903243938975268876) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309929) (lf 8781623067663315697738) (lf 3309929) (lf 3309929))) (node (node (lf 15235063971) (lf 125351037075496) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 134700241584150) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007699) (lf 7674755344256643710998) (lf 1007699) (lf 1007699)) (lf 85771235835932)))) (node (node (node (node (lf 155659) (lf 954857688331354156) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 7114276904) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624688778) (lf 1103490771497566246) (lf 13624688778) (lf 13624688778)) (node (lf 8523800679) (lf 101165405372442) (lf 8523800679) (lf 8523800679))) (node (node (lf 109960357789828) (lf 1035953267949748324) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228259887) (lf 8412670166292385923136) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 7305586267904576503816) (lf 121510599237781) (lf 121510599237781)) (node (lf 3277079) (lf 7674638259462424887334) (lf 3277079) (lf 3277079))) (node (node (lf 7674638256168252833928) (lf 7114162200) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953559213) (lf 7114244172) (lf 12953559213) (lf 12953559213)) (node (lf 14966964382) (lf 909801898499457032) (lf 14966964382) (lf 14966964382)) (node (lf 3490121) (lf 936859785516154954) (lf 3490121) (lf 3490121))) (node (node (lf 88521223348365) (lf 85769021210652) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 1117019159479009382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 972878684514615316) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 1597579) (lf 1026930675263766600) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 9150449846254446313516) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 134703731900490) (lf 5436465223) (lf 5436465223)) (node (lf 1007723) (lf 891806195445710890) (lf 1007723) (lf 1007723))) (node (node (lf 81000833945388945089052676) (lf 864776894657298456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 8486529200181396406336) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038389123694614) (lf 101165808287752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227941) (lf 8781541983078813581350) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 125351037190168) (lf 46731190542357) (lf 46731190542357)) (node (lf 21475369022) (lf 136347898544204) (lf 21475369022) (lf 21475369022)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7453376426261984362564) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 94563771711528) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 134699302060040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693645) (lf 7453223278585886048278) (lf 7315693645) (lf 7315693645)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 8456339467) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 954857686116761644) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1103500669249847366) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 108862389420102) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 7113867288) (lf 1187979) (lf 1187979)) (node (lf 417827) (lf 8412670170690432434248) (lf 417827) (lf 417827)) (node (lf 66526426865689) (lf 828753600028393480) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 8781541985277836836906) (lf 3178801) (lf 3178801))) (node (node (lf 84023517438318590189256710) (lf 1026906483658653724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 1035944470984310868) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 972865489838211084) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539297) (lf 8191291226307494019142) (lf 3539297) (lf 3539297))) (node (node (lf 105563922088092) (lf 109956263641128) (lf 105563922088092) (lf 105563922088092)) (node (lf 57729796874309) (lf 134700913033236) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040730801) (lf 792716004769005590) (lf 16040730801) (lf 16040730801)) (lf 9328869400))) (node (node (node (lf 1237127) (lf 136348770959446) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 1116987273641803820) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 7969759141945038684196) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 1116998268757737496) (lf 1140957193) (lf 1140957193)) (node (lf 135252682408102) (lf 1026930674659786824) (lf 135252682408102) (lf 135252682408102)) (node (lf 12765696388194831515674) (lf 972878683709308936) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440961) (lf 8781587024572645507120) (lf 3440961) (lf 3440961))) (node (node (lf 10404368998033136959498) (lf 900805695837372444) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042054213) (lf 136347495776342) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7969669061156398088212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 1071971067906293840) (lf 3441003) (lf 3441003))) (node (node (lf 1017906985415508131) (lf 8456339496) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 119310502125705) (lf 16443179168) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 8781559988681230073878) (lf 679987) (lf 679987)) (lf 85769020735499)))) (node (node (node (node (lf 548899) (lf 94567328989228) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 125351439925288) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388921869) (lf 1103512761730449446) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040055) (lf 7674737332057157451802) (lf 2040055) (lf 2040055))) (node (node (lf 106507) (lf 126450951569419) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 954868682575216704) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 8191029983444245594120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3424537) (lf 855785095410728998) (lf 3424537) (lf 3424537))) (node (node (lf 1812127763) (lf 116554273030168) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956079) (lf 126450683035724) (lf 69823350956079) (lf 69823350956079)) (node (lf 23623090264) (lf 8191327221019652587528) (lf 23623090264) (lf 23623090264)) (node (lf 3260747) (lf 972891881070067792) (lf 3260747) (lf 3260747))) (node (node (lf 121506840682637) (lf 85769021243420) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 1103458883646619656) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 7674728321559367811092) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 109960223506504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 900814490588217388) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 16443179112) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 111063023747146) (lf 2007277) (lf 2007277))) (node (node (lf 6346382602072256233604) (lf 1026906483658555416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 1116998268758081600) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882133) (lf 972865489569775624) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 8781587019075087368230) (lf 3260711) (lf 3260711))) (node (node (lf 5704491029) (lf 1035953265466703896) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389089) (lf 116555346788436) (lf 106115691389089) (lf 106115691389089)) (node (lf 59930430971973) (lf 7674512144379207122956) (lf 59930430971973) (lf 59930430971973)) (node (lf 3424599) (lf 7674755369545411149892) (lf 3424599) (lf 3424599))) (node (node (lf 12819112095) (lf 94565113888808) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 738667312957390860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733)) (lf 85771235328024))) (node (node (node (lf 11074117765) (lf 1026937269984591883) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1026915279752052780) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1103512764146368586) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 111061412675658) (lf 3252619) (lf 3252619))) (node (node (lf 1695889) (lf 94563100622872) (lf 1695889) (lf 1695889)) (node (lf 169328146415636) (lf 954873080621727816) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426767385) (lf 747672311913824264) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375413) (lf 8191327239711350259754) (lf 3375413) (lf 3375413))) (node (node (lf 86871553228934) (lf 8412490002516081475612) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 125351037190230) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7969759128750899150860) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457381) (lf 999907975907491910) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 134702523645972) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857723101360) (lf 7453367393773962166294) (lf 130857723101360) (lf 130857723101360)) (lf 136348770959384))) (node (node (node (lf 22541666164741) (lf 125351037190155) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318390243469) (lf 8412616123096857378880) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 828743704423596040) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 936849888569327652) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 109956934729752) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 109959619362888) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 7453367386077380771848) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1071953475720249392) (lf 3547567) (lf 3547567))) (node (node (lf 10671579283) (lf 1035913683047907356) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 1117018059967332442) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 747685509006147604) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244399)) (node (node (lf 3020234789) (lf 1035944469373550632) (lf 3020234789) (lf 3020234789)) (node (lf 119311039013001) (lf 134704134357072) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007251) (lf 972859989864153110) (lf 2007251) (lf 2007251)) (lf 94567328481320)))) (node (node (node (node (lf 1204357) (lf 1116998269764829248) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 126452293746728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 1103486374122078256) (lf 59928820162629) (lf 59928820162629)) (node (lf 206716307161192) (lf 891802896910827556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1155211) (lf 126452293746699) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 105560230510656) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 6272586614173472079880) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 10403111059) (lf 1117009263874179096) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 125351439925324) (lf 1581247) (lf 1581247)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 999917876880851032) (lf 3490125) (lf 3490125))) (node (node (lf 8117414157133615939724) (lf 1026906484061798428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 1103472077786349576) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261609034) (lf 891794097059708948) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789))) (node (node (node (lf 2483101701) (lf 125353654517836) (lf 2483101701) (lf 2483101701)) (node (lf 10920688686960707141640) (lf 94564040409132) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449862223) (lf 134702925938750) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 891817190561988670) (lf 1941693) (lf 1941693))) (node (node (lf 253969) (lf 94560953106456) (lf 253969) (lf 253969)) (node (lf 11215908654132681310224) (lf 109956934762568) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5973401625) (lf 6493992579054663139336) (lf 5973401625) (lf 5973401625)) (node (lf 3408169) (lf 8781650069469870669862) (lf 3408169) (lf 3408169))) (node (node (lf 85771907383428) (lf 8456585240) (lf 85771907383428) (lf 85771907383428)) (node (lf 869299194305118384) (lf 116555346821204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422340206628) (lf 8781316788803793485836) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473755) (lf 972885278631592004) (lf 3473755) (lf 3473755))) (node (node (lf 14966579355) (lf 105558217064488) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1103486371706159116) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 7305676347593705472022) (lf 69826438324327) (lf 69826438324327)) (lf 105562176487448))) (node (node (node (lf 13221798021) (lf 1117009265149542484) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1026915279752085548) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 134704670769240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3514795) (lf 118757994070104) (lf 3514795) (lf 3514795))) (node (node (lf 1302663) (lf 1116987273641295896) (lf 1302663) (lf 1302663)) (node (lf 16577454265) (lf 109958277021768) (lf 16577454265) (lf 16577454265)) (node (lf 16644776148) (lf 8191120055436793167880) (lf 16644776148) (lf 16644776148)) (node (lf 3506485) (lf 7453376415266868084784) (lf 3506485) (lf 3506485))) (node (node (lf 48929945329673) (lf 7822284264148849655836) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 8456454230) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 101164465848332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408231) (lf 8191291228506517274698) (lf 3408231) (lf 3408231))) (node (node (lf 3422871587) (lf 109959619084328) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527527676485877828) (lf 1103478675795738646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974947) (lf 7969885235038023893014) (lf 974947) (lf 974947)) (lf 85771235721244))) (node (node (node (lf 79790579942186610048679940) (lf 136348502523994) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488486564) (lf 105558888251456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544182333624451366932) (lf 7674512142180183867400) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244303) (lf 8781541981979301953572) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 109958276907032) (lf 11879456909) (lf 11879456909)) (node (lf 12752224426) (lf 1026937269984591948) (lf 12752224426) (lf 12752224426)) (node (lf 8523604047) (lf 882780300735184904) (lf 8523604047) (lf 8523604047)) (node (lf 3162439) (lf 972885284000301124) (lf 3162439) (lf 3162439))) (node (node (lf 156132597514260) (lf 954848888681562140) (lf 156132597514260) (lf 156132597514260)) (node (lf 125907571876035) (lf 136347495776346) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 909815095591780372) (lf 57731273498697) (lf 57731273498697)) (lf 3482023)) (node (node (lf 55528357404677) (lf 6040502312) (lf 55528357404677) (lf 55528357404677)) (node (lf 972891882211819656) (lf 1103478676735262756) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135256306630866) (lf 765699907918315546) (lf 135256306630866) (lf 135256306630866)) (lf 116557292929064))))) (node (node (node (node (node (lf 155653) (lf 136348770959400) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 8456421416) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 1103478676869480486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523817079) (lf 828753601236353050) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174032212100) (lf 8456454155) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 1116998268757835840) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 6493929528659879837704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 1071946878650482724) (lf 3162391) (lf 3162391))) (node (node (lf 11879587985) (lf 6040420376) (lf 11879587985) (lf 11879587985)) (node (lf 1581245) (lf 6040502348) (lf 1581245) (lf 1581245)) (node (lf 14966964382) (lf 8781541966586139164680) (lf 14966964382) (lf 14966964382)) (node (lf 3342663) (lf 999907981276201030) (lf 3342663) (lf 3342663))) (node (node (lf 121506840682651) (lf 9150539909450900865052) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182341) (lf 1117018059967381604) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 7674584206371291693076) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 1597575) (lf 109960223178824) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 7822284272944942678060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 134701986414640) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905708437688) (lf 891803996422455334) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 42333143965709) (lf 136348771008632) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226795) (lf 105560230543424) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 738678308946083848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 1677893651) (lf 7114244120) (lf 1677893651) (lf 1677893651)) (node (lf 1564831) (lf 126452293746764) (lf 1564831) (lf 1564831)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 7674737351848366751806) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 1116978477951549468) (lf 4228112411) (lf 4228112411)) (node (lf 113812943986883) (lf 1103489669972656136) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742821) (lf 999887088273571862) (lf 7315742821) (lf 7315742821)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 136347495530507) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 94566456328236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893198023) (lf 134703328591940) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 909835987118014534) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647199) (lf 5771690008) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 1117002666804346952) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 738665112659066888) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 7453376411968333201450) (lf 3260715) (lf 3260715))) (node (node (lf 47830433718291) (lf 954848888546983964) (lf 47830433718291) (lf 47830433718291)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 765699906978791436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440993) (lf 909835983359918150) (lf 3440993) (lf 3440993))) (node (node (lf 106113677893777) (lf 105560230330408) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166964745) (lf 134699570495500) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 7453277321781414592534) (lf 16040911023) (lf 16040911023)) (lf 116557292929048))) (node (node (node (lf 319495) (lf 9329000534) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 1026915280154820652) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 6493884492663606050824) (lf 5839167571) (lf 5839167571)) (node (lf 3260681) (lf 7674593222366639472676) (lf 3260681) (lf 3260681))) (node (node (lf 1695919) (lf 105559156588568) (lf 1695919) (lf 1695919)) (node (lf 16577454231) (lf 8486529204579442917448) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844703002698) (lf 792708308187611144) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935))) (node (node (lf 10404098780955983101962) (lf 900805693153017884) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042021443) (lf 126450951569494) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 909804097522712588) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342697) (lf 972891875701358672) (lf 3342697) (lf 3342697))) (node (node (lf 11476983971) (lf 126450682921000) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 134702523695130) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007667) (lf 7969903249436533407766) (lf 1007667) (lf 1007667)) (lf 1026906486276390940)))) (node (node (node (node (lf 286731) (lf 94567328825388) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 136347495645224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 1103496269055787046) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800663) (lf 7674728324857902694426) (lf 8523800663) (lf 8523800663))) (node (node (lf 109960827576454) (lf 125351439925259) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 8486457142587358347328) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 7453160220494521352200) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 136347495530520) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 136347495612492) (lf 12953559197) (lf 12953559197)) (node (lf 14966964382) (lf 7969930263337716285448) (lf 14966964382) (lf 14966964382)) (node (lf 3162443) (lf 972888582535184458) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638229) (lf 1116978477548617756) (lf 103914654638229) (lf 103914654638229)) (node (lf 8412670170696942895236) (lf 126452293779558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 999900282278887444) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539321))) (node (node (node (lf 1335443) (lf 1035937872303685643) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 900814488574951468) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 134704134553680) (lf 6376005711) (lf 6376005711)) (node (lf 1007707) (lf 891809493980594224) (lf 1007707) (lf 1007707))) (node (node (lf 81000834017446539126980612) (lf 900805692213133336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1026926275271098432) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 882793497022201864) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407))) (node (node (lf 1677893637) (lf 7114276888) (lf 1677893637) (lf 1677893637)) (node (lf 21475369008) (lf 116554273046612) (lf 21475369008) (lf 21475369008)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 7674737355146901635140) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 94564040146984) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1103463281961631756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 7674584207470803320854) (lf 7315693613) (lf 7315693613)) (lf 9060319243))) (node (node (node (lf 11074084997) (lf 116557292945492) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 9150539918246993887276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 134703462809670) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 1071965573703647302) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 136347495235608) (lf 1187975) (lf 1187975)) (node (lf 417811) (lf 8486457146985404858440) (lf 417811) (lf 417811)) (node (lf 8120901705) (lf 7305658325498614562824) (lf 8120901705) (lf 8120901705)) (node (lf 3211569) (lf 7969903260431649685546) (lf 3211569) (lf 3211569))) (node (node (lf 10256777031044749778950) (lf 1116978477548240924) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13624713411) (lf 1117009263874359380) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 87970326315020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 936857581124190278) (lf 3375461) (lf 3375461))) (node (node (lf 864779649745649808) (lf 954873077803057192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 87970863341588) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906513073) (lf 972878684648833046) (lf 15906513073) (lf 15906513073)) (lf 126452897726488))) (node (node (node (lf 1368199) (lf 8456421383) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 94566456573996) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 5682263782215928414216) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 105561572507672) (lf 3288473613) (lf 3288473613)) (node (lf 135252682408086) (lf 9150620998433449492552) (lf 135252682408086) (lf 135252682408086)) (node (lf 14832803997) (lf 999900281473581064) (lf 14832803997) (lf 14832803997)) (node (lf 3473729) (lf 8191327243009885143088) (lf 3473729) (lf 3473729))) (node (node (lf 87421711769747) (lf 85767678951452) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 8456585302) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 720660612706942996) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 1071975465952804952) (lf 3457387) (lf 3457387))) (node (node (lf 1351717) (lf 116554004594728) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 134702926397502) (lf 119311039013061) (lf 119311039013061)) (node (lf 13651140118577370775602) (lf 7969930271034297679894) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 85771235967004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567329153068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1117018059967332392) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928551710789) (lf 1103478677137915946) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023655) (lf 7969930273233320935450) (lf 2023655) (lf 2023655))) (node (node (lf 221195) (lf 1117019160485757030) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 105559156768832) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 675614717875765256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490073) (lf 882806693175001126) (lf 3490073) (lf 3490073))) (node (node (lf 10134659219) (lf 1026937269984591896) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 7114276940) (lf 69823350956063) (lf 69823350956063)) (node (lf 23623090256) (lf 972852293282758664) (lf 23623090256) (lf 23623090256)) (node (lf 3342667) (lf 999913478834339920) (lf 3342667) (lf 3342667))) (node (node (lf 6936696433977169445004) (lf 1116978477548650524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687899719) (lf 1103466580228128776) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 7969876226739257507860) (lf 61030211084363) (lf 61030211084363)) (lf 3391869))) (node (node (node (lf 1089541) (lf 116557292929100) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 9150485875051465343020) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 1103489673596534846) (lf 7449731147) (lf 7449731147)) (node (lf 2007261) (lf 118759605141592) (lf 2007261) (lf 2007261))) (node (node (lf 702640716170477700) (lf 85769020735512) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91880723694654925561987088) (lf 105561572851776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106603545) (lf 999887087334047752) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 8191327237512327004198) (lf 3309863) (lf 3309863))) (node (node (lf 83418980732527781374738436) (lf 125351439925272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691323553) (lf 1117009263874195540) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930430971941) (lf 7969660049559096819724) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359067) (lf 909834883848290372) (lf 3359067) (lf 3359067))) (node (node (lf 14966595743) (lf 1116987273641295912) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 1103475376589717516) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 7674593214670058078230) (lf 1941677) (lf 1941677)) (lf 9060024344))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 94565114232876) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 1103500669920936016) (lf 5436465229) (lf 5436465229)) (node (lf 3260675) (lf 972891879459455056) (lf 3260675) (lf 3260675))) (node (node (lf 1302667) (lf 94563771711512) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 109957203279944) (lf 20669825044) (lf 20669825044)) (node (lf 136903762026697) (lf 8781397851398063046664) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391797) (lf 909828291610361904) (lf 3391797) (lf 3391797))) (node (node (lf 13745439023113) (lf 8486276978811053899804) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 126450683035734) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7969786150348663422988) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506533) (lf 8781650087062056714310) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 1035937872303685672) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1103500665894404116) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973613744) (lf 7674728322658879438870) (lf 15973613744) (lf 15973613744)) (lf 9060728856))) (node (node (node (lf 22541666230281) (lf 126450683035659) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 8486403099391829803072) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 7010429355525432049672) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 972878685588357156) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 109957203165208) (lf 5436219409) (lf 5436219409)) (node (lf 16644571321) (lf 1117002667207360584) (lf 16644571321) (lf 16644571321)) (node (lf 8523604059) (lf 7674728314962298044424) (lf 8523604059) (lf 8523604059)) (node (lf 3178821) (lf 972881985465417790) (lf 3178821) (lf 3178821))) (node (node (lf 711654513434574986) (lf 85769021128732) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681115941660810297348) (lf 125352782102618) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108012517094375590) (lf 765699907515662356) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 55528357437477) (lf 116555346772008) (lf 55528357437477) (lf 55528357437477)) (node (lf 972891882211819716) (lf 134704671227992) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023651) (lf 8781623039076013375510) (lf 2023651) (lf 2023651)) (lf 105562444922920)))) (node (node (node (node (lf 1335429) (lf 1116998270033264704) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 136347495776296) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388872717) (lf 1103489672657010736) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 909817295420342308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 136347495776267) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1116998268757917760) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 7231817306008113594376) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 116556688949272) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 1117018059967332428) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 118759604682840) (lf 3178833) (lf 3178833))) (node (node (lf 8117414155484147122316) (lf 1026906485403975708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1103475376321282056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609002) (lf 936830093333495828) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557))) (node (node (node (lf 4630585349) (lf 126450682920971) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 1026915279751970860) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14027448523) (lf 1103490773510832196) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 891820489096872004) (lf 1810621) (lf 1810621))) (node (node (lf 647185) (lf 105557411561496) (lf 647185) (lf 647185)) (node (lf 11215908654132547092496) (lf 109957203198024) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 66526426882121) (lf 828752500516749320) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457321) (lf 1071947978162110502) (lf 3457321) (lf 3457321))) (node (node (lf 116558702747794) (lf 136347898544152) (lf 116558702747794) (lf 116558702747794)) (node (lf 869299194305118368) (lf 1117009263874228308) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134550210374361710628) (lf 7305586270103599759372) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3490139) (lf 999906876395864132) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 954868679756480552) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1103490769752735756) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 7453250300183650320406) (lf 69826438324303) (lf 69826438324303)) (lf 109960223064088))) (node (node (node (lf 7231862348606289805445) (lf 116556688949259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 1035922479141044268) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448521) (lf 134705073422430) (lf 14027448521) (lf 14027448521)) (node (lf 3383707) (lf 1071975469308297304) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 900825483422728216) (lf 1433735) (lf 1433735)) (node (lf 12416508055) (lf 1117002666804428872) (lf 12416508055) (lf 12416508055)) (node (lf 136354006204616) (lf 828759097586614280) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522869) (lf 7674737344151785357360) (lf 3522869) (lf 3522869))) (node (node (lf 1261056275853262868) (lf 864776896133988380) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1613893) (lf 1035953265466703958) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 7453376395475658784780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424615) (lf 936859780147445834) (lf 3424615) (lf 3424615))) (node (node (lf 6644097059) (lf 116553870311464) (lf 6644097059) (lf 6644097059)) (node (lf 99135164195684672269221896) (lf 134702523662358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974931) (lf 8191246163922941165590) (lf 974931) (lf 974931)) (lf 954848892238331932))) (node (node (node (lf 79791760533807327459983364) (lf 136347495645195) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707655931444491223180) (lf 105559156686912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1531270608053633044) (lf 7969660047360073564168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 7969903257133114802212) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 1117002666804314136) (lf 14026940557) (lf 14026940557)) (node (lf 12752224410) (lf 1035944469373550668) (lf 12752224410) (lf 12752224410)) (node (lf 8523603999) (lf 7674737322161552801800) (lf 8523603999) (lf 8523603999)) (node (lf 3211591) (lf 107764488405060) (lf 3211591) (lf 3211591))) (node (node (lf 156132597514252) (lf 954848888949997596) (lf 156132597514252) (lf 156132597514252)) (node (lf 125908377182403) (lf 8456585306) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 972865490375082004) (lf 57731273498665) (lf 57731273498665)) (lf 3359091)) (node (node (lf 6778298373) (lf 125351037157416) (lf 6778298373) (lf 6778298373)) (node (lf 972891882211803272) (lf 134702523777060) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2040053) (lf 891800697484918810) (lf 2040053) (lf 2040053)) (lf 125353654517800))))) (node (node (node (node (node (lf 286725) (lf 9329164328) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 125351037190184) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 134702523793446) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 7453250302382673575962) (lf 8121147495) (lf 8121147495))) (node (node (lf 900799099506311300) (lf 9329164378) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 105561572606016) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 828744803935240200) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543))) (node (node (lf 14027071633) (lf 125351037075480) (lf 14027071633) (lf 14027071633)) (node (lf 1548461) (lf 125351037157452) (lf 1548461) (lf 1548461)) (node (lf 1826974) (lf 7674755336560062316552) (lf 1826974) (lf 1826974)) (node (lf 3424585) (lf 108864000032838) (lf 3424585) (lf 3424585))) (node (node (lf 121506572230805) (lf 954848891365916700) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276696404162) (lf 125352782151780) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738601) (lf 828753600833699860) (lf 66527500738601) (lf 66527500738601)) (lf 3449251))) (node (node (node (lf 1204363) (lf 109960491614280) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 8412580083304722071596) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 999890387479543846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 42334217805837) (lf 85764591550488) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1116998268757950528) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 747685508200841224) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490077) (lf 8191246172719034187814) (lf 3490077) (lf 3490077))) (node (node (lf 1946329107) (lf 136347495612440) (lf 1946329107) (lf 1946329107)) (node (lf 1581121) (lf 136347495776332) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 891817186803892286) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 864785690750451752) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 1103496267042521096) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742797) (lf 87970997403670) (lf 7315742797) (lf 7315742797)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 136348770959436) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 954857685043019820) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 1103492972668338246) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 936857584882286662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 647215) (lf 125351036780568) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 109959619117128) (lf 12953460881) (lf 12953460881)) (node (lf 5973385241) (lf 8781388844198808289288) (lf 5973385241) (lf 5973385241)) (node (lf 3457325) (lf 7674737340853250474026) (lf 3457325) (lf 3457325))) (node (node (lf 47830836387863) (lf 85767678656540) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033730115) (lf 1026937271729553492) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 891800696545394700) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145))) (node (node (lf 864779649745649808) (lf 1116998268757737512) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259986953) (lf 1103512759985618956) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407076245678) (lf 7674638250666331865110) (lf 131407076245678) (lf 131407076245678)) (lf 116557561364504))) (node (node (node (lf 581639) (lf 136348502523990) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 7305541231908302716936) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 747687705076613156) (lf 3293449) (lf 3293449))) (node (node (lf 7600842271574581133446) (lf 1026926274868150296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577257623) (lf 1026930673317609544) (lf 16577257623) (lf 16577257623)) (node (lf 12765696389844703002650) (lf 891813890416492552) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375425) (lf 8781560002974881234992) (lf 3375425) (lf 3375425))) (node (node (lf 85232590831888008332066826) (lf 8486403079600620503068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1117019159478976598) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 828744804740546580) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359083) (lf 8781623070961850581072) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 7114162216) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 1103489671180615706) (lf 119311039013063) (lf 119311039013063)) (node (lf 811091) (lf 8191264178321450680342) (lf 811091) (lf 811091)) (lf 1035913683047514123)))) (node (node (node (node (lf 548875) (lf 1026915282369413164) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 8456454184) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1103500667102363686) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 882790196339834906) (lf 7986798679) (lf 7986798679))) (node (node (lf 109960827576452) (lf 125352782102539) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 954868681233039424) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 7674521149379438624776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 8191147093527231856678) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 8456339480) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 8456421452) (lf 12684992669) (lf 12684992669)) (node (lf 6376071249) (lf 8191291192222633558024) (lf 6376071249) (lf 6376071249)) (node (lf 3195211) (lf 111063023288394) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682645) (lf 85770363387932) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 1117019159881777254) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 101165002719252) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3187075))) (node (node (node (lf 1597587) (lf 109960223342664) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 900814489246040108) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 134704671424600) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 96767761514544) (lf 1007725) (lf 1007725))) (node (node (lf 95118293082253) (lf 85767007469592) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1026926276613275712) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 891800696276959240) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7969930279830390702118) (lf 3211559) (lf 3211559))) (node (node (lf 5704458261) (lf 136347495645208) (lf 5704458261) (lf 5704458261)) (node (lf 106115691421857) (lf 1026937269984608340) (lf 106115691421857) (lf 106115691421857)) (node (lf 1035953273856082082) (lf 7305577262904345001996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539285) (lf 8191246189211708604484) (lf 3539285) (lf 3539285))) (node (node (lf 10805829787) (lf 1026915279751708712) (lf 10805829787) (lf 10805829787)) (node (lf 1035937878814244998) (lf 666609718919331852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 7969732112650693017622) (lf 7315497005) (lf 7315497005)) (lf 136348502523915))) (node (node (node (lf 13221568645) (lf 116557561380948) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 954857687458938924) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1103512763877933126) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 936859783905542218) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 8456044568) (lf 1302673) (lf 1302673)) (node (lf 20669939748) (lf 954873079279550536) (lf 20669939748) (lf 20669939748)) (node (lf 5973286937) (lf 7674593206973476683784) (lf 5973286937) (lf 5973286937)) (node (lf 3244337) (lf 909820590197129258) (lf 3244337) (lf 3244337))) (node (node (lf 10256777031044682629126) (lf 85770363011100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 116556689129556) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 7969732107153134878732) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391845) (lf 8781587036667273412678) (lf 3391845) (lf 3391845))) (node (node (lf 105563922088080) (lf 109956934729768) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933166948361) (lf 1103472078591655956) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973843152) (lf 999900282413105174) (lf 15973843152) (lf 15973843152)) (lf 9329000472))) (node (node (node (lf 1630343) (lf 9060728918) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1116987274044571692) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 720657313366704136) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 109956263641112) (lf 5435957261) (lf 5435957261)) (node (lf 135252279607446) (lf 1035937873914544200) (lf 135252279607446) (lf 135252279607446)) (node (lf 14832795804) (lf 101164197412872) (lf 14832795804) (lf 14832795804)) (node (lf 3506497) (lf 972874283515314224) (lf 3506497) (lf 3506497))) (node (node (lf 10671595675) (lf 85767947386908) (lf 10671595675) (lf 10671595675)) (node (lf 55530505150469) (lf 136347898544214) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720846534) (lf 7453178241490100633620) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342701) (lf 1071978764487688286) (lf 3342701) (lf 3342701))) (node (node (lf 55528357404707) (lf 116554273030184) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912455598217) (lf 134703329050692) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 936831192845123606) (lf 2023669) (lf 2023669)) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 900825487650652224) (lf 1106053) (lf 1106053)) (node (lf 10846892702916925472774) (lf 125352782102568) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 42336231399437) (lf 1103489672254357546) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 936833391868379162) (lf 2039929) (lf 2039929))) (node (node (lf 352267) (lf 1117019159478976523) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1026926274868330560) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 8781325793804024987656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522841) (lf 891813892429758502) (lf 3522841) (lf 3522841))) (node (node (lf 10403094675) (lf 1035944469373550616) (lf 10403094675) (lf 10403094675)) (node (lf 1432179870104141854) (lf 136347495645260) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 193520355442768) (lf 999873891047030792) (lf 193520355442768) (lf 193520355442768)) (node (lf 3391821) (lf 114361558171728) (lf 3391821) (lf 3391821))) (node (node (lf 8117288054694580748428) (lf 85770363420700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687883331) (lf 134700912934920) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930564976683) (lf 7674737328758622568468) (lf 59930564976683) (lf 59930564976683)) (lf 3416479))) (node (node (node (lf 872488965) (lf 6040420363) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 954857684640301100) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1103500668712976446) (lf 6375989319) (lf 6375989319)) (node (lf 2007229) (lf 122058140024926) (lf 2007229) (lf 2007229))) (node (node (lf 774698310208405636) (lf 1116978477548142616) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 1116998269160849472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401673) (lf 87970057879560) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 8781623047872106397734) (lf 3326247) (lf 3326247))) (node (node (lf 117108525670547) (lf 125352782102552) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557105825) (lf 116556688965716) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 8191291225207982391364) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 94566456066088) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1103478675124649996) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 7969741119849947774998) (lf 15906676909) (lf 15906676909)) (lf 9328459800))) (node (node (node (lf 11074183301) (lf 1035944469373550603) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 1116987273641639980) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 134704133898320) (lf 5436448841) (lf 5436448841)) (node (lf 3318163) (lf 114359947558992) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 94564040146968) (lf 1433739) (lf 1433739)) (node (lf 12819308711) (lf 1026930672914841672) (lf 12819308711) (lf 12819308711)) (node (lf 136354006204616) (lf 7305676339897124077576) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424565) (lf 972878686393663536) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346069) (lf 774704904928591900) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 7114276950) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539301) (lf 1071965570348154950) (lf 3539301) (lf 3539301))) (node (node (lf 2885984291) (lf 109958276907048) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 972858891627593748) (lf 57729796874249) (lf 57729796874249)) (node (lf 15839396016) (lf 7453376400973216923670) (lf 15839396016) (lf 15839396016)) (lf 85771235426332))) (node (node (node (lf 40133852274697) (lf 7114276875) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 9150485886046581620800) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522516036) (lf 7305577260705321746440) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162383) (lf 101166076461092) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 1026930672914726936) (lf 9731940489) (lf 9731940489)) (node (lf 12819341483) (lf 116554004594764) (lf 12819341483) (lf 12819341483)) (node (lf 8523604055) (lf 7969876220142187741192) (lf 8523604055) (lf 8523604055)) (node (lf 3195205) (lf 909834889216999492) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 1116978477548535836) (lf 1286173) (lf 1286173)) (node (lf 97926681115943860034904068) (lf 1117019159478976602) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720617126) (lf 101165808386068) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309935)) (node (node (lf 6778331173) (lf 1117009263874179112) (lf 6778331173) (lf 6778331173)) (node (lf 936859236700815496) (lf 134705073881182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 1071939182069088278) (lf 2023635) (lf 2023635)) (lf 109960223064104)))) (node (node (node (node (lf 1597573) (lf 105562176995392) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8456585256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531386436) (lf 1103492971191943216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 206716307046488) (lf 999889287967916068) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1400971) (lf 136348770959466) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 105561572687936) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 7674539163777948139528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 999900283486847014) (lf 3326235) (lf 3326235))) (node (node (lf 14161240211) (lf 6040502296) (lf 14161240211) (lf 14161240211)) (node (lf 12953575599) (lf 125352782102604) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 720657313635139596) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 1071975470918910040) (lf 3211601) (lf 3211601))) (node (node (lf 8117414157133615890572) (lf 1035913684658733084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 1103478674856214536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288167125515646877738) (lf 101165808402454) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 7114162187) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1035922479140929580) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1103496271069052996) (lf 14027448519) (lf 14027448519)) (node (lf 134156258083004) (lf 936856485370658884) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 253963) (lf 109955994943512) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1026930672914759752) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 7305649318299359805448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162411) (lf 7969786166841337839658) (lf 3162411) (lf 3162411))) (node (node (lf 116558232961156) (lf 774704900767809564) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305052832) (lf 116556688998484) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568224772871192612) (lf 7453160222693544607756) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3318163) (lf 7674755370644922777670) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 105558888153128) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 1103492968776024076) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 7674611229068567592982) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960491499544))) (node (node (node (lf 1105927) (lf 9060434006) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 94565114265644) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 5460866824533992112136) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 122056528953438) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 105558217064472) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 109959619199048) (lf 16577405095) (lf 16577405095)) (node (lf 16644776136) (lf 7305703361494888349704) (lf 16644776136) (lf 16644776136)) (node (lf 3244351) (lf 7969885249331675054128) (lf 3244351) (lf 3244351))) (node (node (lf 1261056275853262856) (lf 864776896402423836) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 42336097181763) (lf 125351439925334) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214755541699262988326) (lf 7969885229540465754124) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457383) (lf 8781587038866296668234) (lf 3457383) (lf 3457383))) (node (node (lf 11208532131) (lf 5771984936) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527523827993837576) (lf 1103489670912180246) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974899) (lf 891795196571336726) (lf 974899) (lf 974899)) (lf 85771235803164))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959450) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486540) (lf 1026926274868248640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522401300) (lf 666607518621007880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 7969930278730879074340) (lf 3293455) (lf 3293455))) (node (node (lf 10805715081) (lf 109959619084312) (lf 10805715081) (lf 10805715081)) (node (lf 104466222497946) (lf 116555346772044) (lf 104466222497946) (lf 104466222497946)) (node (lf 69825364451415) (lf 7969885227341442498568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 909835988728627270) (lf 3227975) (lf 3227975))) (node (node (lf 156132597465100) (lf 8412670146501176623132) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377215173) (lf 136347898544218) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 999887088139354132) (lf 66527500755017) (lf 66527500755017)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 126450683002920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 1103492970386636836) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 909815095994433562) (lf 2007269) (lf 2007269)) (lf 126453166161960))))) (node (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 126450683035688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13826089098) (lf 1103489671985922086) (lf 13826089098) (lf 13826089098)) (node (lf 8121147479) (lf 972878684917268506) (lf 8121147479) (lf 8121147479))) (node (node (lf 900799099506311300) (lf 1035953265466703883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 954868679890862144) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 7231799291609604079624) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927))) (node (node (lf 14027202705) (lf 126450682920984) (lf 14027202705) (lf 14027202705)) (node (lf 1548445) (lf 126450683002956) (lf 1548445) (lf 1548445)) (node (lf 14966964382) (lf 8191264170624869285896) (lf 14966964382) (lf 14966964382)) (node (lf 3457353) (lf 1071965575314260038) (lf 3457353) (lf 3457353))) (node (node (lf 121506572230797) (lf 85767947468828) (lf 121506572230797) (lf 121506572230797)) (node (lf 954873085387358340) (lf 1117018060370149476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139051561) (lf 7674611227969055965204) (lf 57731139051561) (lf 57731139051561)) (lf 3473785))) (node (node (node (lf 1335435) (lf 109960223211592) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 864785693569187884) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 134703463465030) (lf 5436465227) (lf 5436465227)) (node (lf 1040507) (lf 91270203375654) (lf 1040507) (lf 1040507))) (node (node (lf 80999653353768227677749252) (lf 774704900767711256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 105561572720704) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215052822) (lf 792721504474628104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522845) (lf 891803992664358950) (lf 3522845) (lf 3522845))) (node (node (lf 1946361877) (lf 8456421400) (lf 1946361877) (lf 1946361877)) (node (lf 175926223028272) (lf 8456585292) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 7969930293024530235454) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 94563100622888) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1103500665089097736) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742765) (lf 7305649325995941199894) (lf 7315742765) (lf 7315742765)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 8456339463) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 8412670155297269645356) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 1103496271203270726) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544365527102) (lf 999907979665588294) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 81605370723245044590002182) (lf 126450682626072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 954873078205808712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 6494001586253917896712) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 7969885246033140170794) (lf 3522861) (lf 3522861))) (node (node (lf 10256524826167014998022) (lf 85767947091996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 9150621005030519259220) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 909815095054909452) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3514795) (lf 7969930297422576746566) (lf 3514795) (lf 3514795))) (node (node (lf 88521290514576) (lf 105561572507688) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933703852101) (lf 1103464382010146836) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960177) (lf 7969786155846221561878) (lf 16040960177) (lf 16040960177)) (lf 9060401176))) (node (node (node (lf 1122439) (lf 136347495612427) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 1026915281496997932) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 7674476113383164837896) (lf 5704933395) (lf 5704933395)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 105560230330392) (lf 1187857) (lf 1187857)) (node (lf 104465954029718) (lf 9150611991234194735176) (lf 104465954029718) (lf 104465954029718)) (node (lf 12765696389844702937114) (lf 936849886690279432) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408193) (lf 936845486496284720) (lf 3408193) (lf 3408193))) (node (node (lf 10404368998033204142090) (lf 9150485866255372320796) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 55530505183301) (lf 126452293746774) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 7674521155976508391444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 999913473465630800) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 136347495530536) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 134701986873392) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 909809595080851478) (lf 811059) (lf 811059)) (lf 1035913685531148316)))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 134701315325990) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712130791) (lf 7453376403172240179226) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 126452897759334) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 9150539929242110165056) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 7969669054559328321544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408153) (lf 792724800862027814) (lf 3408153) (lf 3408153))) (node (node (lf 1812111379) (lf 116554004594712) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 125351037190220) (lf 1564735) (lf 1564735)) (node (lf 193520355442768) (lf 936823496263729160) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244363) (lf 1071967774337515594) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638221) (lf 1026906483659063324) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276696404100) (lf 136347898544234) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108807751456828358694338600) (lf 7453367392674450538516) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3219847))) (node (node (node (lf 1597603) (lf 1117002666804314119) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 8412616112101741101100) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 134705074077790) (lf 5302214727) (lf 5302214727)) (node (lf 25502367852) (lf 108864000491590) (lf 25502367852) (lf 25502367852))) (node (node (lf 95118293049477) (lf 85767946993688) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 1035933475868033088) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 936836692550746120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 936839988938145830) (lf 3227943) (lf 3227943))) (node (node (lf 1946329093) (lf 8456454168) (lf 1946329093) (lf 1946329093)) (node (lf 106115691389105) (lf 1035944469373567060) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 891820485338775620) (lf 3359063) (lf 3359063))) (node (node (lf 10805829783) (lf 1035922479140667432) (lf 10805829783) (lf 10805829783)) (node (lf 1035941177416278150) (lf 1103466580496564236) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13429720636300764741676) (lf 6494001593950499291158) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 9060728843))) (node (node (node (lf 10000375941) (lf 116554273030155) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 94564040491052) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1103496271471706186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 972888580924571722) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 900814488306286616) (lf 1433745) (lf 1433745)) (node (lf 20669939732) (lf 9150539933640156676168) (lf 20669939732) (lf 20669939732)) (node (lf 8120901657) (lf 8191102041038283653128) (lf 8120901657) (lf 8120901657)) (node (lf 3309873) (lf 7969930282029413957674) (lf 3309873) (lf 3309873))) (node (node (lf 10671546515) (lf 774704902915325980) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 1117009264277127252) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 828753600296828940) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 972886378143219782) (lf 3424613) (lf 3424613))) (node (node (lf 105563922071696) (lf 109957203165224) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729259970569) (lf 1103478675661520916) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 101165136936982) (lf 15973843120) (lf 15973843120)) (lf 136348502523928))) (node (node (node (lf 1122313) (lf 8456421387) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 900825484362317888) (lf 103915728511141) (lf 103915728511141)) (node (lf 116562394103954) (lf 6272559592575707807752) (lf 116562394103954) (lf 116562394103954)) (node (lf 3260685) (lf 792723701350400036) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 954873077803057176) (lf 3288473609) (lf 3288473609)) (node (lf 135252682260630) (lf 1117002666804592712) (lf 135252682260630) (lf 135252682260630)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 8781623053369664536624) (lf 3522881) (lf 3522881))) (node (node (lf 10537361555) (lf 1026906483658948636) (lf 10537361555) (lf 10537361555)) (node (lf 55531042021381) (lf 125351439925338) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 738678309751390228) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162479)) (node (node (lf 6778298403) (lf 1026937269984591912) (lf 6778298403) (lf 6778298403)) (node (lf 119310502109321) (lf 134703731703882) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 8781587010278994346006) (lf 2007267) (lf 2007267)) (lf 85770362912779)))) (node (node (node (node (lf 1138821) (lf 105562445103168) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 134701583761450) (lf 59928551710733) (lf 59928551710733)) (node (lf 1693419988264484952) (lf 747687708834709540) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 614411) (lf 126452897923174) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 1035933474257289280) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 720660611901636616) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 14161191059) (lf 116555346771992) (lf 14161191059) (lf 14161191059)) (node (lf 1432213954964602910) (lf 8456454220) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 23623041104) (lf 1071931485487693832) (lf 23623041104) (lf 23623041104)) (node (lf 3457357) (lf 1071971072872398928) (lf 3457357) (lf 3457357))) (node (node (lf 8117414157133615939732) (lf 8486529180390187106332) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687948871) (lf 87970058035208) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 8191246162823429537812) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 1409359877) (lf 125351037075467) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 94563771973676) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1103503967247908926) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 12349341800) (lf 1941725) (lf 1941725))) (node (node (lf 774704907479523466) (lf 85770362912792) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 954873077803089992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 6125057697579801018376) (lf 8120901719) (lf 8120901719)) (node (lf 3375401) (lf 999890383721447462) (lf 3375401) (lf 3375401))) (node (node (lf 117108525670533) (lf 136347495776280) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288670369) (lf 1026937269984641108) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568226422340206660) (lf 666609717644263436) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440987) (lf 936856481612562500) (lf 3440987) (lf 3440987))) (node (node (lf 12819095707) (lf 900825483422728232) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 134702523580428) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8781397859094644441110) (lf 1957999) (lf 1957999)) (lf 94567060045848))) (node (node (node (lf 13221666949) (lf 116555346771979) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 94566456410156) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 1103503968992739416) (lf 5436448785) (lf 5436448785)) (node (lf 3350935) (lf 999917875270238296) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 1026915279751708696) (lf 1695883) (lf 1695883)) (node (lf 12819308695) (lf 1035937872303800392) (lf 12819308695) (lf 12819308695)) (node (lf 14564360392) (lf 7453250292487068925960) (lf 14564360392) (lf 14564360392)) (node (lf 3473717) (lf 101166881767472) (lf 3473717) (lf 3473717))) (node (node (lf 48929945346057) (lf 9150359765465805717532) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 136347495645270) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 972878683977744396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 7969930299621600002122) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 134700107366420) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 7674737329858134196246) (lf 1007735) (lf 1007735)) (lf 85767007469579))) (node (node (node (lf 40134926082057) (lf 136347495645191) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 954868679756578880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531272257522515988) (lf 7453151213295266594824) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 1035937872303685656) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 116554273030220) (lf 12819194011) (lf 12819194011)) (node (lf 6376054815) (lf 8191237149027105013768) (lf 6376054815) (lf 6376054815)) (node (lf 3227973) (lf 936856486981271620) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 85770363306012) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 126452293746778) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 891800697082265620) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 6778363941) (lf 116556688949288) (lf 6778363941) (lf 6778363941)) (node (lf 972888033719779464) (lf 16442982504) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1859795) (lf 738678310154043418) (lf 1859795) (lf 1859795)) (lf 9060319272)))) (node (node (node (node (lf 1204359) (lf 109960223096904) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 136347898544168) (lf 15503515811) (lf 15503515811)) (node (lf 12249124497688531386380) (lf 1103500667773452336) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905775325369) (lf 90170691747876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 8456585227) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1026926274868363328) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 8191047997842755108872) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375389) (lf 101166210678822) (lf 3375389) (lf 3375389))) (node (node (lf 945840594210685075) (lf 125351037157400) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575583) (lf 126450951569484) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 6051198665889813790732) (lf 6778806307) (lf 6778806307)) (node (lf 3244369) (lf 130854232637544) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 134702523547656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176132714901618730) (lf 891800697216483350) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 9329000524) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 94565114150956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 1103500669115629636) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 999906880153960516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385035) (lf 5100601368) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 1035937872303718472) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 7674584199774221926408) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 936849888971980842) (lf 3195179) (lf 3195179))) (node (node (lf 116558702747780) (lf 864776894657396764) (lf 116558702747780) (lf 116558702747780)) (node (lf 869298094524989600) (lf 8486529211176512684116) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13134568226422339960868) (lf 7969669056758351577100) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3375457) (lf 7969903275824812474438) (lf 3375457) (lf 3375457))) (node (node (lf 14966841503) (lf 105559156588584) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 1103496267310956556) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 7969759134248457289750) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060319256))) (node (node (node (lf 73735) (lf 125353654517846) (lf 73735) (lf 73735)) (node (lf 11068532859376786292772) (lf 1116987273641672748) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791167120) (lf 5534653800828964536328) (lf 114912791167120) (lf 114912791167120)) (node (lf 3211529) (lf 6494001601647080685604) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 954868679756480536) (lf 1433759) (lf 1433759)) (node (lf 16577405079) (lf 1117002666804461640) (lf 16577405079) (lf 16577405079)) (node (lf 136354006204616) (lf 7674638242969750470664) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277119) (lf 891809490222497840) (lf 3277119) (lf 3277119))) (node (node (lf 1261056275853246472) (lf 9150449837458353291292) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 46734143692867) (lf 1117018059967332438) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 8781541968785162420236) (lf 131407143526599) (lf 131407143526599)) (node (lf 3228009) (lf 8191327257303536304202) (lf 3228009) (lf 3228009))) (node (node (lf 11476967587) (lf 6040420392) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 1103496267982045206) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007715) (lf 8781541974282720559126) (lf 1007715) (lf 1007715)) (lf 85767946993675))) (node (node (node (lf 79791760605869319544422404) (lf 8456454151) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 1035933474257207360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237843) (lf 5682272789415183171592) (lf 121510599237843) (lf 121510599237843)) (node (lf 3326223) (lf 936838889426518052) (lf 3326223) (lf 3326223))) (node (node (lf 11879456905) (lf 116553870311448) (lf 11879456905) (lf 11879456905)) (node (lf 12617859226) (lf 1117009263874179148) (lf 12617859226) (lf 12617859226)) (node (lf 69825364451407) (lf 8191246156226359771144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260743) (lf 936857586492899398) (lf 3260743) (lf 3260743))) (node (node (lf 88521223397525) (lf 8486457122796149047324) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853765) (lf 9150621013826612281444) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500754985) (lf 87970863185940) (lf 66527500754985) (lf 66527500754985)) (lf 3375481)) (node (node (lf 125905692565667) (lf 7114244136) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1103500666968145956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 972865490777735194) (lf 2007253) (lf 2007253)) (lf 136347495235591))))))
set_option maxRecDepth 524288 in
private def p27075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc940e6471b8df2197233ac0c70e3619d232ac05f012e195484f50bb8d2e1bea7e2c05f1f8942e65bd84f516a942de19b81cca16b0a3480950b3820e42c2386c78f0e1942c604e829901c942be02f80c70cea1e3432e807d000a4242856c2c301c942ae08181c6a063031c8188148a15303e4853440b813e102a853c06b0536039280fc2a9203d414e0d1809320a5429621d9048a14714bc10350a1806a02aa33ec0c70cfa1cf43ba85be8dfb03bc21786fc9f8b08ac7e2509f884e017c1a383bf07353f167e29012a13b03bc21a85550df919e633c80c6880f027c22384068cf319e4330807c8cff19fc063509b8c7e0c5a84cc48b09ad425e24584dea12b198438f46fd846e0f1402f86fca12719d40635091841a085a7e2cfc50571423e18782eea11b015409c508b80be089c01c8078a1130b0419e50878cc21b3281bc0e1019a117a80fc5690b891dce02f803b079e01ea359c63f0b7d003e02f87730e7a1acc10a800f000a407a3b9c05f0cca1a2c81b46df8ee61b7a842c24d058d408600980c720421932841c06902a206ec1745081853e171283ec069022641f237bc77d0ded41fe034907d835e0542381c6e30e05195e32b80c6a0f70144135907983be080a33bc677018d408e063902302c541de19b82f2a0eb2604195507180be03a483850738c2a0bca838c0a700f641be330866ca0db04440a3506b88d213c4272423f812a08fa834c2af06551b0e3b986c2a003019c0249000a0cf1c843718672875301b421e8349075126063c186e8916722cc093812d130122ce48b81311165419630c90638c5e1e043ca87928d771de435d506189e22dea32cc6590e55417e7eb8510a0bb180c30c47358f2a1cd2343c6870d81416e2db85cea0b314447eb861a8f071e143c150578cfa031a392c7950e49191630584f50c8941561f585d4a01b03dc806479f8f421e7c7ff505382224132828c44101c9141e22685068d7f031c81086be8d7b1e3435e504f8efa1aba330c77d0cc14116031822b2089413603080c720620532825c1050399412604f8406816b026405a46cb8d7e1b2c15a504780920212822c03700f119ae3c7866aa023404415a50438cb6191281dc65b1ffd194606386790ca21abc10d502d8f1e1afa355c0632075195e33a878d0cd1195638180c70cae19fa325c6ab0d66192c32a865d0e0240b2820c679018d1bf606386750cf2192c328865d0dfa40b6816807ca07f031c1cd8679207b1df437e503b83ae085a81cc347093a0e8281bc0790006051a365c78f0d9540d604f843b01c940ce81780c68d0f1df434350318d0e1df433c502f8cf63eec0a342b7856e1b3e32a86cea05b001c1cd500d8132062480646838f1a1a0a807c079018e403c32e502b8ee61a6a80cc0632032031a814c0990165406e80d86aaa04f06840a350258f1a1aaa34bc78f0d2d1be63c686f8a0471a5c810c78f0ced406680c867c8d630334163408381ea020a344c6890ee61ac280fc14700f24076341901b8f1a1972340c78f0d013ebe04f8faea033085480bc6550d6540563d187678f2a1d9a106c6b3018e195433e4205840a006c10643ef87de0222809c1d704290ace1599011818e1b24807c78d0ce9403602780b0935326d44d584fd135102260338088a01701ac15381dd0445402603683490759401e00e802f04050fb602683eca00b1824801c6430cb71e7c32d87918f2218ba800c0fd01053dfe3018f7e83cb07942fc46218bf6134c31046598cb21e227ffc6031f693ff616787810da71e54369471b8c961c6c22c4ffb8c2217ec17886229ff318341c984a09fef038c2844fef8c5e144c7f787929feb1d1432c86ed06513ece7d980309fe71b941944ff18e4a3fbe3ca87409f6b189c32246d5859e18bc7da86d49fdb11442e647278f0a1c9a399c7330f421a7a349c6590d253fae3918fe98f421cca7f3c103058d3f962fd86208e5f1e843974fe38d463f863c286d49fbf0b1415f80e48a5b00ac016852c9fbb079c152824a9fb70a841254fd98a1e3f5e3c187850e853f562fe85450c6e1232257c4af1fa7118c23a4fd1803200b41c34fcf83be0bfa7e6c2fb05fe02740ef82a304953f2e2248fa89f93019c07f80829f8f027c221835108150f461e88d0b077a33f21e8c3d11a1e0f0467d4fc58d561e343644fc3860a0bfa7e0c0d101c2071a1e8c3d1077634027dfc06d0751021603380fd01093ef637f8fbb8ee61a227dcc09d05fd14fe29f8fb78c5e1d3c7dac7850f2d3ece0f085f89f6301b422183a89f5f11142054fad80da188430783b09f5711340724fa98366140a312c60f0c493e9e27985129f4b03f47d1c1af038d3e8607e8f9f80ce020a0e7c0fd00ce0fbc04241c9839e03340e44f9d81be072a7cdc06701fe021a7ccc1b3038d101604f834b0809141621e806d07be0d241d545018a0a03842804f9783663e5621f850687db019c08083ed0109101621d84049f2710f41f383a89f2318bc19387930f2a1b9a7c7c62b07fa1694271862f0e661e843c84f8d8c3214e47c5c7810e9b1e543a64f898c5616b47c3c25f1f0b18bc36287790f313e0e0db82ea9f0318ac1fe84e89eff18643218f7d8efe3dee3d0879e9ef3181c25f861a9eef04740b94f7588d611b40184f738bba0b327b8c62b09e211a42714f6f896a11541ecc39307b1) (q (ReplayFast.packedGroup 6 0x45ce16085d0a2e30a948b7c1df049545b604b809522c145ae831861aa2d3024c048817aa2cf1cdc8b2c7830c35458e04b80950b62221c44891618a3a16728afc46509d145760318701207a405c820800b042d456e04c80f701c9456600c8202a2af0d241f08fbea053014c8145155846e0d1c1e2871b87361c6c03e50c783660414863515380c212743c78fbd029945462fe8208a29f00ec0778237079e01f28a6c5510b79452e0d38146a29303b4020841b0155451e32e807ca28b014c05a512d835e44b28a1c3f10115171e2e3863ca28312640a64f5987ca44cc8814f3d9eb210ac21a8f3c9eb33d642148f40a27f157c2b285f8a27b0f94886513b866644e608181cca26f18e42e6513589d618f2899c2df22630d541a985f8a047025414790228d7f025414786bea25f406c10b469b8d361a2410a512d86660732895c34f070d44a619a863ca24f06bc0e65125887a0eaa891c13d09d60662890cfa1035e00640a8511f80d206ec072511d860e0bfa80cc28d03ae025480c50df80d2437a88dc103066606c40e651198b9618f288bc0e308bd444607c8051222144560d18162a2270c342d9827ea22309c405a4fab837e3eaa887c3430731404e0dd8069202544360a8802d1f7d0b8e17185f8a21711241d85109850e154c2de4fab85563eaa883c3491ec311247df4f5f9ec210e47af5105883602a2881c43d1f7d440621e845ea1ff0d247df50fd805e0e2287dc7470cfe1974381807d21f3001c1cc458f8bf618f21cec6390ba90dce10b86ad0d6a1bd4381876306e60e74258858ea1ef12740a650f58042080a879c54f076143c60289028a1df01f480d90b4a1db1974875d025042943360258f9ea18b0d0c1cd50a1887a0ec213dc2ab0896039213bc27b0c7209da84ecfb70a79424e07b80b4a12303ec05a5071820a071a829c62f20871bbc194503b831e064431e434f869e0d342fc427580a209d405a46cb885a1162120c285049e07543658240a073196c3204fc58f263ee63a2850e9f5b041422f4f7f87661372059c04f031202ca359c4390d651e8604890c48f3b018c848465180c619423cdc62720851bf604b86fc8f330a1c84e4655885e19523cbc2871f89192e032864a84870a3c12146dd80c61b723cac29320a51e3e21890388f1b189c81d4785812241c23bec6271efd1dee2fd8fac8ef3026c7dc477780da43323b7c091214101f602f807c80f3017c03c407f80be01fa03dc05f00f5020602f80808b3f18a42cf459d8c5216722cdc6290b351666314859889cf18ac27344e38c56138a0b1c09302c508560318214815702440554241812a09020b2c09302c905a60498168873b01941ce439b80ca0e6a053c091014d100604b8400873301941cc43a180ca0e821cfc065073d059e04981668433018c10c421d80c6087210bc063042d086e031821a829b01840a6414980c205220a5c0610295051e030814687ff025c1ff40a9812202a2201c09708051906313864089d318ac27444e58c561392321c6270c85191e31386468eb71e143ad47318f0a1cc2382c7850e091a463c286908e9f1e143a7476b8f2a1dea38ac7950e291a863ca86a08c9f1df4327475f8efa1d7a354c77d0d511d1e3c690928c931e34324470b8f1a1dba378c78d0e151bbe37886ee8db71bc436d46c78de21b1a353c6f10d4d1a5637886948e8b1d1c3a2473b8e8e1cea395c7470e551c663a387188e131d1c38446a58e8e1a923b2c7790ed51d763bc875c8e2f1de438b47078ef21c1a3a8c7790ea117ae3d085ea8eaf1e843b246e38f421d5a2d7c6e30b5d1dd637187768ec71b8c3b147218dc61c8239ec73d0ee91d8639e87608c9b1e3c32646f58f1e1bd2317c79d0c5d1e4e3cd862e8ef71e4c317476d8f3218ba329c7970c5d17ae3bd85ea8b5f1db42d740138ca6004a327c64f0025193632680128c93192400950e983460a3c18a50b580c642d2813c11100c2409a835c62b20d519163138644a0db183c3104fdd813a3f727edc09d1fb518962fd86249f2701b47c945478bfa151a204c09f0811088e035822284970274125448f8bfe123a1d5c06d0755022e033808a8163026405840b7813202da0a8c06902a115162fe85448a9b17f42a645498bfa15222a5c5fd0a9512562ff8494892317fc248448d8bfe1232249c5ff0925021e03380868c4717ec3114f7781363dda0b9c09b02e50eb603683ac875f01b41d750458c1e3f927d8c3511f613e6e0258f9a839f01340e7501385564142362c7790d8935e60779044832b0c2413c4193832a18ec0c946c39a8e05dc6bc4243812a068c12181628d37068c031906c8167026407b80b2876301b41d8424384861b0c34d46e18e7a1b82357c29300c6068c18a86af20251b7614981a320260c5c357c6af0efa1b72873c4f5149d1c4e3718712a1cb02440758257007e029a871c02d071906e604d81b9219143860fa8f8ca1bf06bc07250dd805e0e3286dc1dd041143660ee8206a07f0ef481f46bf8d7e090a80fc44b203d435e0d98506a1ab0a942e250d380ce012c043467b81ee0732063c67b018d020e0238067010543460258fa0a19f012c7e450cd820e10f407250cb88d23e3a864c107218f10fc07250c58cae02aa046c04d0119430e072802502a140be02f80c700be40ba860c24d056942fe31f8a18a17b) (ReplayFast.packedGroup 6 0x1b46bb8d7f1ae23a92789c21d0d12053275cc01f002a04f2010c0d901963c4c65f802100ce3ae49338d0c9d7301b475c4f1380420374065845f1e2549c606c80cb1edb073418581c69d7349c472e8e471d4b0f143fa488780ce32ca010c02101ba036406584d30a1204fc4438cbf85e20732443c06900ce32cc6d180d90196007c00a815305e2073409e8d7c8f971ee475b8ea50aa23ae23dcc7b91ea2154c7a947b98aaa155c7b647b3910e1cfa010c13f0fa612ac00a80210c3e1ecc104927924d61f2c30487b79f723ed23d9c7d30c3e1ecc2558cbf0f6e1ee415687d300da01ac2e485750f96182493c92771f6949e60358069211d49de19386ef0f511ede3db87b985e21ee2671c22519c51ede3d9806b00d2423c036806b0f6e0c9c3728f7b1f6a191c30485b70aea1f2a3dbc2af0f6e16cc2e785b70c8e3ee67dc87a6a4eb18f42758386a4e701b403583c5045e3a8a65cc22d197149c603580671cff3894659822f1cb9398e181833c9ae301ac0338d7f1ae208bc6364cbf80d6019c73f92711cc608bc65f527180d6019c1148235199939fe03580671a1e3abc1138e7ea4df08ac1138e6aa4db16d42a6526b80da01ac934c5230ae5499e06e80cb08bd49960968860a40b18d49025263850e1e72325c64b042d4986125925f860a0bea92ec1b502a1496e0e98295042d490e023924287df01341f752598dee1c3a92bc44b075538b6716822b1c4d495607080d10399494e06880cf0b8949461a5840aa49f043c0bb816482d313840b4509b83560a5c84d524d834204440a6524b80c206a482b524986b217e2923c28d043949160d3814ca48703d404352418d6a1dd42de523f888e0d64205523d8eda1d942cc523b8eca1ce291cc15105dd22561818894a18701a486147338e6605ea91bc3030c7948d62d6841ca1430fdc85083faa467012404452318bb61774906522f836246ea916c6030c2d48ae2918544a45316b405284238eda1c5c211522789e6138a912c379070200c2871c01921c5488e2d581f3055e098a897d12f00f948863078622a43f12e490ed1bd0a21486e04c8025002e026c09e819aa4330ff47b8483f8b5a20fa90bc2cf0db61e2c30d48118b4a204290ac7510dad480e1848099013a0b049014df98242066a3fdc1f103ee1fea6b9c51d0a71350e04e8df91a8605dc6b94d43813202746a1483f8b4e20fa909c3fd09c5484626287db88ca11da3e2c7db024e04c43e247db8f6204b43ed520f87fa1672906c47724170b3c904c6db0e59448e04c8025002e026c8918192a40f005c0138202a40b454413f52038b6609f2900c76d0ea214da6fcc09d013637e28ffc27f23fb005c0138208a30346042cd51fb89e613928fcc03500f641bc3b751f7a30a11d28fac74d0ed6177c29c4d4982ee35228f9c2a103c6088a8f8c3cf046a14d44e851ef853647928f6c9ef13b60d9c4e5425d8da61dac12e82d2a00b189c2d385b9200947ae0f385f8a3d33dc425b91e789e246b28f2c1dd0445192603181d30c91478e0818337058d478604b84310e8d477e11b8e9ea3bb0a4c0d59040a3b703ac63051d98c12190a8ebc10323ab06c407251d3820647460d980e4a39f112c1d751cd8532092a851c24d21451e7e3cf877ea397147429e51c98822103469551c79a66055c68c51c5820a03dc69842418b2e09028e1c035082202a28e0c055027946fe14e82c6a12b425422c51bd8e8a1e4a8ddc09d054603928dcc10d0222346a8dbc64d0cbd40c60309030a36b09440eb823ea367016401851b18a5246be30985f8a35310dc2a8839aa31f110c8d4517b8b3645e61879163847a0be244cc5d90c8109ce13980f981f202d2374cfe10dd10cee19d818d0c79225618c82f8910f3dec32048738a3614e2430c463095a11da42ac49708ed20ee371874a8fcb118c3f2482b89ea191428887450f4d1f96256864508ee1c9c3d2413f8c22188a09dc13f003204ea38ac82b0d4a024438a87e5012605ea415d17b1132189c3c94715a35e21cc44c8093012e464439b87390e4e1d94415885508ca458c41d88870e2a22547f288610be612b42a2835b08e920ee4398097012622648c887390e2e20ac42a8091107616a48c7482b812e024c44c887323223fa48d7862709d620ac44391790f2120ae41585b106fa12342fb8544a35f21cc44c84ab0126025c2799191235b1cd48d5c7410a2146a61a883aaa34f1d3c3b451a58b6217528d1c5b10c7946862fd830d0b6618f21c7c6270ed90e161c2801d071d45fe7f285f30a8d20ae8bf882aa33f189c8c2c72b0f2545fe44c8093012e0244439883b08aa464439c871722fe107a448c4f30a211c5638a878123091c5638a88870ece22448b6c5a322d9463e1b584208e2b46143c087670e2a467c41d917f06b616c404b8091083e151428c918ea33f20ec8c287810e2a025c048917f084146760f582cca30b226430191850c35466e27a84b70a2146663b687650b39465e2fb85470a8a01641a68386a32b17a41675193861e0bea7eac37d1fa9464627984e6a31f025c04a84190b3a22428c6c6030c35462e1b891898dea1c728c3c5270a4a00c28c2c4b710c142b615e90aca3070c1431e51638b42458a8c0c7650ed945fe2d28890a2fb0c3c194517b9122169441d51798b5220ea8bbc62f0bae186a8bad0630c2d))) (q (q (ReplayFast.packedGroup 6 0x1fdc22f8cae8fef121c1d987f690a7008c00a838b10a649ac30f84da90a701ac0338d0b10a615549338ccc90a704b44294d0b80ce499c68747bf821a1efc7bf835e8f7f1efc0104ce78c823df430d4c9783a6498a3fac10d06be3d3c24383b30fea1fde93891a28feb0efc94547aba37a145a35ec5ff0bf61352340c72508e911c623785f887a308ac40043c38e8a1bb21afc10d0766499c1e8435d86ba019c68987f519cd0d7608683c5077e0ecc06e80cb08be3c52086c3c300da04341d980dd01963c141ea845f1dfd04361d981db0786043493390b706ba054c1af833125090d7e1ae806d00d60d7c7538f4b1dbe3c9414380f104564a4a1afc06d00d60f549398ea31db63c8c14380ef25250d7603680691bb904ce6ca83cb079e3d2a086c3c303b601b40358e2f1c460d7c715810d026609c470c8227019601b41d980dd0fee117c22a8e448267032c00a80b4821b01b40348d9f021a01ac7118121192e00dc1d9805d004600546a2809101d21eac35e866d014e02a41268eb91c32422c0e9865f0c9a1a041ae81331c7611c41c346bd80da3514074806b1c46048464b80370d791eae0368d4501d201a46cf810d00d6388c0908c97006e036c0658c611a1638e40d382932296003c34582270dc2386418a8325058e093413287ab1c51342e06d80cb00da0cbc17b8e29210a1eae035806d1c46075c14680e9047e1b0435ec66100f208bc724435f83b601b40348d9f021a01ac71181210786325c6bc82870cba1af4341914b1c720d7c3d58d4518c20bdc8da8e288f57076c1e1806d06be05d40908c9700d6388c6bc86650d9e0a1c11580ef0196005486080b086bf01b40348d9f021a048464b806b1c4635e432e865f0d0219ac07780370766017409984711b3638ec1b2835f0152342c6a28e2920f638643d586489bbb375c1ea8ddc9d73005487a4d0b812a075c3264cfd8bee124a672c5a722d50f0e033806d0786339265fc6171a160f721e1c06700da0ecc06c80cb24fa33f426e8cbf1959076e1d980dd0196117c0ed83c300da019c7958eb919dd3cae6798cf9076a343a75cccfb07923402679c3bd19e50f0e75c83cf07960f0c1d9806d24ce3d2a055c25701553ae61e181db00da344c6cacf2b07aa3cba3fcc5b124551efe24e87c687870f141df83b903b60ecc06e80cb08be3cda0edc3c3076603740658023002a1fe41c3848b03b6019c1d98023002a0e1c24580dd01961efc94647f980da019c6898eb91b2a1fe463a4eb99d720f0a63ec6db05a515d6303861a878715d468983c307a201b40338cfb0a1a33f21e1c3c300da31f27fecffd0c3140c6077822b050e1d1c818865d000601e2689c3b324cd0f46036806707860f4468983bb1a1d344e036806707a2344a85bc0d9019642da94ac1d70f390f0e1e183c5077e3d8a355c28d0d554a4e0d3800ea5231e7c82e528f84ae4042931c22524c53d3e1d98d9a9d73122c75c4d9b804600541c34d998bba0b3a63ecc7d07a60f547a74c7d9e8e0f5c7a547f987aa36620edc3bf1b3507660ed81d90bd515d61d980dd0196019c3fc857518fa4a3622f8c7898fb15d43fc83b300da019c63e926719f533ce1db8cf2a12f14742d185389e73148c2a34ce399c6334263ec3b301ba032c2ba845f18f9342e384878898fb1fe401080671e7231f46854f3980ce1fe41d98021212e33cc1db8d0e9d4b0a4c00745758aea1fe41d980dd019601b479c8ea507ae0f3c946802100da425c9338f2aa51b117c7a34ea58766008463e8ea49e730ecc01083b9078a0f0c94684dd1e714a361e183c50aea1fe41d9802101ba032c84b845f1ec515d63fc83b301ba032c2ba8d9b878a117c6cd4d978da60b4a2bac0dd01b201b42848d968ae315d42f98570a50b036406581cca347008c00a8d71071131866fd81771a891fe63fc83d507a631841d98ea5804201b426e8f4e9c5b17a42ee84a09ae317f48d14c9780da01a46cf81531aed324e30186408ff300843fc8c7d899612d443247f980da318403387f919f931860108067077a0efc1dd8f7f1a25205636982cc900f31b46308177192d1fe61d9802109b91fd6036806719ca0ef467647bf80da019c63e83bd18e9008606c8ffb01961efc0e6927900d6324c942928d02a6008426988151d4a122c3fa880705a61b4c373832b055a08dc7164021a51a1efc947928502a603647fd80cb039a49e4255802108a201b4033801f002a135c1fa835b252204f46b887f8a523118c8d58478a51f4a143df928d02a6324c93c84ab0042114403680671046134c1fa884b06b614447f8847c8e370044002871aa51b03647fd80cb039a037403485091b454a1606c8ffb0196073406e80670a1232ca649c0d9004203742849284991301b4034806719260ef4644528b80da019c65a83bd195920a61c98d008f870b1c2ea47bf80421efc3e1480783d607d40f8882924da201a3e1d27909560084228806d00ce1eec26983f50f8e1f0c1ad846308ea46ae39291aaa51316c42a2528786120b0419f47bf88aa1efa038c07120414a16036806725063d441ea8cfea5070efc1de8d14a50304b423e527fa42a0b32843d087056949f693e84b9099a208a93ec7bb096a1f1a93dc06d00d2019c6888c91093633fa010c02124f318447f2402181ba036428480209aeb35d40a98d9c9d4b) (ReplayFast.packedGroup 6 0x1a8c3538fe10c5e4e8e2f182cea74311a427152e589e64b929cfc29b0b9d4e760fb81f513654e6e03b815ea7330bfc17d82a304954e5e22a850ea72b07dc4d5538f8bd24e3a9c9c30f05f94e46329938f9fc21d3c168938f0a794a868b586530bba4a829a7c521269d4e3e1ad812109254e3627987370f4a46449c5cfff232705848c95389855e3e421abc40906ae0d649535387968a4da452653858b62173299bc5a50b462be2953c5fb266d4296953824a94b7168c52d5049a14a412420480e30876111c0179173049622528b9c5b322e54e0e2d29328a70318a45808b4915a2169430284cb22d54296852904901c60344223937f8b9a4df63fa85d2a6f73dc459953798f261cec7b88b34a6534ca480a9370a6ef16ac3b549a583ee07d44d25375825a11da953c527254d3dce3208fed0a1d339636d8f7294b714740fa85388b3f4b442618ce50c06296c29085b90c361e043bf87671ef6167c8bc8642a6e718148b553718b721824320536f88ca47da9b6c4c324c54b3609692cca6d7058417e536983ee4bc29b3d2f502e54d9624e8d34a6c70abc9b0d34d0c5d4d7e3c081271b2d4d7611e9160a6b71d84380530fa61e1d4a9acc16102f14cfe44a83190c220bc499f535783ea26d29aac629265d4d4e27a8640a6a307c44f9534f872615f425d861b0f0e1d742ac52ad8a4216e4956534d8dde0caa672c62719c94d2e90a82d2a69316144fb5081a10217529a3c4f50f354d16308934389ae3f929a0c1031f3a0b1a99dd33b0f2533963018ce48dd31ba4169533f927a0ba299ed2cb05a14cee3959264a417482c93253398e5a1a540af53378c2217e299ac4510b6e1742999c5b708a24cc615685d2a65f0dac2d287930ca6466438c874f0842094c6cf524986ae492263ecc7d0c5d4cb63b6876526514cae0fb82d2a647168c99153298a4216e42cc5327820e0b1a982c2ad26094c96181831905f52c6658c85ab0b5228fa58cca630b5a2c62991c5a70b4a28ea990c0a51f0a098298fc0a50f261c64210531d896e2cc298dc4b712f14c4e3a987550db61cac98982d0a63304c498bc4c3259b48c49665315895a2c2a989c5e908f54c462d285a316353fb62db8feca61f1cac23e530da5aa102a985c1f510e54c2621d840aa60f0284140530588a21752981c6d90db61cac31785e108f54be631392f8a60312ac93c52ff8c4e4bea97ec4f52356218297dc36b0b5247da97cc4f524394bde1f9804d07f11ea682187a8a5eb0c8c17c52f383ea4bc6314851d0b464bbe7db8538a47b18a428e85a324794bb62c4857d141d4bae95d861aa5d313f427152e78c1613f43cd52e589ea2d428b2c60322c94b8e08a8138905b043441652058c0e48121e1c3c306554b867b88b64a0eb41d430d52df896e2cb28b0c5a322c14b762568b5ea5b70bcc5fd52d98bd20b3296bc72b0ea54b561ac834b0a894b4e0f381df0a8d4b4630184c322ce4ae2951d2a30f494b3e0da811902e54b3630d92678f021b4c3929266a59717a423b52c98c4e4a72963c7810c3136663b586530f023f846cc8618a587148c9615185a30a11ea962c2250ab54b0e307856ca58313cc27a8b2aa57f04c409688b6a57b0c3c92f52bb9b2e1e0295cc465244d4ade232915f1fd611d2454c131025a22a295ac0f30ce943862c290e0a5670cac4c08618a56314547f4873ea55f00741044fd79fae18723cfc79f0c354ab61c98558a55714842dc859ea55313d428852a783be152a952c2010a954a8e3c1905ca5433f84167529f835a039294ec76b0f02417294dc4ad16d14a66313876b0f0248b294bc6031f194a4e098928d88fa4a2e90482d2a50b0f942b8527d8982130c2568adaa4e712dc4875271835a072a935cbf30a1a2fd28ccc6290b464662933d19508ed466628e9198a4c7189c301916aa4bb418c30e52478c0e45aa902c4b722d545562179154a047068c81146bf83461afa8eec6312409476e07e808aa3af03cc15c51cb80c6477284cc3eb2131454e0d49152a37b0a3c18b514d886e453234dc2930d35195607886548f2f03bc3cb4d9f8b46367a6bcc4511af144b6081912c815700fc0554cf3878a33ca0b4c1a502d145060d49140a20b03b488251b5853a475a8d1c28f047d1e3e032878e8f0b00d43c24949884e252287ac5a32395430608c925ca16f03bc8ed476f81d21dba408c5ad1021422e2ab864aa10b033c068824b005e102a7edc44d054a03927bfc44922ad3d3e313862b11053cbe25684749e5707dc1304f258af607cc2d588729d7300ac00c82089d4f184c1764e2f866e44e270cc0fb016d192e38d864a837f06fc2854dff83ae491a6eecf0d1e3e165c7604d9f86d6472a6cdcaf70b5a29126a4cd491bfd183630686070c162e326cac613075935e61df81329a27184c291856c9a170bfc1328fcc999b0dac1b489c8991314ac0184949868a10341ff493d83c63f6a429c045079214d41b847f78fee07c40fa89508fef24f40fb89488feb16cc16347bf8536088a354c08b011203441aec01d1f7d076e2d48536821b01a403381db021a0ecc06e80cb06ba1aa422f8c8c8d53076c644435d80d20efc1e28d131bd907f633686a903f9076e0ed835d02a61efa1aec35d021a0ecc03392671e550d7e232847486bb1fd41d9835f06ba04340ed80dd0196019c3df815310a6)) (q (ReplayFast.packedGroup 6 0x3fa43ab86471042166c187936aa6db04b463e535d86b614f23d9c7b30a214d463d48644a3cf12e48f3906a84c307dc13050e789e6439a9a3c4f309ea2472991c4f327854b4628e859aa423182c9a34feb9fd64842966c62b0c522dba95bc0fd03394a6e16986d30d1d4a362239249081548ee91d859886bf0ff41b5835f256e1ca40b0876526ba0bfa913c1f722f5482e23493d4a3f74c8c58c51cd8baa433c1fa519da2620ec28bdc6291f6e367a8bbc04f0279459e096928c9efb186c7be8642a14b1dac237c7410f4611ba849cfe909c94016278921c9ee71cdc393835e88df182c27a8f72849309247fd846e9f9b18ac3148b129f0311549e54ac7a44a1512237c46f04911f0e49e86c185aa0be2237d3c7060e16c456386c102de27c423791968d830c1c2d893c70d824d149da83210b8a034422d87c29bf3182456b4acd825a482a563c611273200bc9e7446fa4560de423746c18b624e142e78107058e0c8414c82f8895f04b4908424984924f2425793c716761b042568b568d832df452f8b7927ae0c1c3c887571f9a2dd44f88461159a47da257c6c1095e4a6c25693d727921e4c39d8b0b07fa4ae45b64a4d94d20bec1878fb50bba0b340f88a1a895f1b049eb93c90f261cac232847702424dbc1ad873b158e058425746c1a78e4f5c9e487930e762d2c57f83fd26f509261248a4c83ab075432786c1047d293652684c3104e207c6fc88270986207c3298fe123ee0d6c7c090050bba18145bb85232339401640f916a9f03209c9314afb83be4732526d3c7104e2cf493184b7165520ce26492cc8493092457d84c308ca0c1c4198f810b424f342798a4d02c2208439b87350e4e1d0423a84190a1d3e06232862b0f264dbc395873b06b611dc09084af02c220848358f8116d520ce1838833200a16849e684f325a2164c5268c9302c21e8c39a8820a00b130c232862b0f264dbc395873b06b611dc09084af02c24012257c307095d4016410906b161920ce2618b270c064db42d08a4d02c220ca7ecc5b11e713f3680285b90a4245ea57dcafb278e167c31583071f9a0ff49bc8307244d3f363158b4d0c0613cc3c9879b0e760c3c17d816120d62cc257dd3c7160218ac2cf87911ef62bf4183860309e61e6c9b8830f15f61fe42d8838127e23ce2260c46507fa13041b2845508ea107438b87289bf3176c8b54d9b86b62b462d8854c959b0d6c3fc4ab79fb2186a2cfc59f0b5a1694524459f95fa169c51a44afa7da3f349cc854b003618dc56842498b3e4f1c55b93c9060e2b342579399003600bc12483870b624292568c1972126066a257d3d70f261cec3958161158e2c5456f8365095e2d5a566d3c927ae1e4c39d82ff05f205841878ac7162a2b7c9f78365098227c423091f6958f20848af8b2907fa2e3a55bd3c9105b0c1c59d8b4b15fe0ff49138b4e8e33006c01783868b3f16c42cf835b0e32207c9e38307149a058441693cd098645ac2ed91f6949b4fb47e6854693e317f44f84719a78e167c1ad881f060e2adc58093cd167a2b445268b4d0f2611541fe8718956f2b1c6cd8df909962adc2d28acc9bf313cc301861b0efe1e243c18f7b0e8a4e34320850f0b26103c57e4ac7a4c6132c55b8ac727a22b324f8c523235d272e1fe92d0903f18a46fc459f8b3e207c183801b273205849e3854d03d620b49e684c3109745dc36d93d3059920b6301882d104e130c419d167104120b693e9262904f4f142d285a71471208623291fa903f4f1c183801b273205843fc881f104e20844f848278c06417496487810efe1e0c6cd86d30e6a3dec279938d09ca19042f48593059a4d4452448218afa15fc4e5481fa7022d322cfc30727d61fe441085450a4e14949f0882d021a20c440f882707fa167a410d3c727ea1514293852527c220cc416884b104216949e049f1959616244f853f58c5618a459c53f3899e246a9f8d07905f14fbe5be8b7914be40145ba53ed8a4e4e629e7c02b08de4f3a93ed27d27ca246425c8b32a7d7026c0139398a7d3054417353e788aa4ac246cc8d90972295291ac09b013a0bf238cc71924694f9626784b7099623c29f1c0c901a6073489153e1860e00c49efc16f27314f7652f906b14a94f6e0e68198a7b318ac3c88fe920d613a453c83fd153119ee0cb867b03354f5e315862916f14f562788f8ea2ef1e2c8bb53d38bc617748b553d187fa489a9e7c5fd0a4e17e29e6d3cd0b4a169c52153cd94d616b459352b189e24ac47b84f799ef22daa9e5c4cd0f5546568ca84e4a3b314842dc917b23b14f269e485a50b4e29029e4ca690b5a2c929b5c23d26d54f1e2758d71860e35c29e2ca5d0b5a2c4a9e1c4f515254ca61fe9328a783181c25d916aa77f17d42408fe4a4ef49dc3215239863248e28ced19d0a914ef62b9856f2777112c7df5393861e4ed2913c6290f223fa43b6876509e6464491381610bca176c2ce879b047a4e4a974c46925d14ed63088307276937e6313862b16f50986329876d1fc21b141688261014237e29b7c62b26dd4ee6373832aa74b4e940be52fd895a4bf29dbc5230a914ed617d82f902da05bc49e92388a7f07dc29f53b3824e0b4a9d8c25705a54a8695085d70bc6485a9d7cf8d0f02179c40a527f8bba49fa9d6d2bb0c394eae53585ab17094ea63c986a502f14e9e2d99182a74b) (ReplayFast.packedGroup 6 0x4e5605680f90b624e542a64f1d81f22b42779cef31e3218fc78e539584e24de29c9c9d708aa279a937cb010b4a2d32576caed0afe276266dccdb197649bc730538f85da220608d85f881f3014c44080f9271d4e467a892831ecd4e3e44091a524eb014c8484a5794c213c452b4cdba4ea336a9c5c43f08bd22064408271015a16c49bcd3790ba93a369c58e8d046e333a9c5c22d045e33829c3c2a904454de622f84410b9d3df63018f7c99cf180c673503180c640c29b4c4550a2d22060298880898316942605275846208946644881861a16c42fe85470a4a49d2268c88109e221b2264c4c909a14d766768ed704563a7a9abc46909fa3fe29aac4eb1eea00c409a848ea69324bc99fc4f1124d336e743926f19b54c7602b813ca5cf18441744117822e17e296fc12d25f9491e9238e87045e336a96cc60716194a8e17993e8a4ff18145b35247845a08dc66448e9a546324a268c4d1151d132647484b111d21324470522789864c72474ca87097e237a268ca9b096623a2263c4c709a2243a905c4651131464e1fc92f71f3d45ae3048b648b3314742cc44a38c16128a849c3fd16153226309856e84930dac1244b198db64b6244cd0930f211c36386871c84930da456141e783ce22641248c8917062c6425b8b5c963309240f38c8916ba092444c81e719122e0c30392cd163245aa8b2c5210b3535ce25b9164991332240f38249060e464c2d38a6714a229648738603096e35ca8c9cc890c52079c1248307240a2d445b093d116094596267891ea1c3130c96f4c898492079c44c8a650b4e0c1c5c38b7127a22c6a469c4b7099e234a54ed27f0a7129262fb846b277924762948c8889471cbc7bd846909fa128c7da85dd8282423a1afc4fd1239079e18381e70bba2a7425b835f21c213cc52986030c5616ac52450e186be079c54e84b716d50d7e0f38a9d0bba0c1c1af84f321c2168c25b830727a228da870c6030b4618ac524c1f70f36194c3c9830f1fc21cec17d82cd02c217a4272435f83ce2a7426784b70bba18ac1af84eb11a6168c25581f70ca63f843a782d321ea04845244d7388d2438254eca9d0bba079c1248d7284c316ac1304d738c564d545298b19248d2a760f38d731539438648e861a9ae7168c9314a9d8bba079c2d1862b153a168c99f4a9da48e295a526c465123b1e043bf87351ef64e2c27248278e4a11ba3cfc6030f3d1c9e32291650f4917760f385dd0c06209c52e85a30a3a1c9a413c5ab0bba079c41692628e4f43844d545dd904e079c40f920516b109860fb86530e9e3f8416982cd0242179c9ae849283cf1c9c31581e709d6226480a8a9d04c22254992893d02c205b491c85f50bba13cc3c9873b27ba13940fb85e50bd24e422eec62b14990986393862b03ce13ac44c9015060e194c3c88fe9123a13cc9bc823d04c205849ee84e503ee11842f2938e84c318ac3b587a3060e0bec18792e71f6a29542ee8260923b2264393862b202a24740b088990c564054526c7911fd241ac5b64a4986b6125248ec30705f62ad418790528e4f1c9c44c9015153a2de45ab851d123a13d4992816d112a08f449e92390c262dd42dc8a4926e1247644c8b7c905b12dc267891c8e4f226452f8aa527ae40549b18a0a86bf079c1248a4d2326207c1af8b7b0ca61c9c257893886bf130c1af882d26ae35ca1afc4c326d216141838a0d06be27a28c9c5a3275529360f38249169a4d249c3482d8b0a26d2323c62920a5079e0f3889904924f5c5c38b8314ca169c1838b7123262d7a0f3c899202a4f5c18381e714da297c8c98a5483cf226480a93d7105a1e447f4862f0db61dac3d1830703ce2e3c5bc84f31042058452641e791324f5c80a882d0f221d5c7f4876b0f460c1c90591d9244e2c54590864710424de430985b702c224f42b781e72731482e5be920b16514e061b5930f1b3d40562d585a314d1292680a859a905b2264524882ca6f703cc22c53558b564cfe0fb884a9ae735cc30e532f81e60a2c8084f8b8b6e166a524c5ab0b4629226b9cf8b1ae54c8e397877ea43f134c5705219a5ae367a905c629265d45f61fe92e8953b0c1c01593de94d707dc9ab4899a67e22624ffc1f527292266124889923f6207c4ff8a6b25ca45f4183876b27a21e8c54e8b5ca2fb47ec9c08b0494d72c745c2920b16c127fe5b98b5125ca4e0244cc24922fa47ec40f83071132487c53593d10c5e1e443638fe924324de411e89ff14a607dc9aa52198ed61e8c54e4a6b903e1e447f4932314d6486452b5323903e1db43a887911fd218bc363932316d607dc835816105fe287411e9355855e097a991c3fd26aa3dc459a81f721ea0d9c308862115b9487e8fd8899103e0c1c90f84f3232628dc40f91fb0ed61e8c9bd9322a3271e447f4876b0f46464a991ca9d1201487e40f921e9133207c183889926460c1c9e8876b0f222a643d18fe9232719148c9906aa64713cc53c860b08d21e6c8c993d8a2fb09248fd881f264647ec3b586e722fa4ed2991caa715264c8c9c0c60b27261e6a997c3fd265d46b625c91ad1ee14dee9b1921d0972277290fcb0d121a13c490f537989e60be417f830f02c21e6c2edc5db09c92a769c9864491332a1454e8aa724162aca323c4f30ed6191c3d18898a597131409686d58ca61b5439392ca8c8f13cc3b587910f46)))) (q (q (ReplayFast.packedGroup 6 0x8dc0404eb784460b740f24eb3806a029a746c23100f1395e11785550c950ea61ef83a89c8f0d1c217839a9c4b00d403d4dcd80323732436c05900620dec4364dcd805a0e22159c095050a093c1594da3850a0ae2675c101228532ce025820904062a762da85448cf703f489341978cf606bc0cb4a35809204f2450c44306a20ec23b1c55324b61ad43b1858c912f45741cd8893801a00443ce45bd8b4e16f20cac5b30329214e42993af0c31221e077908700f9217627885108f9f28dc42e8a41134e15fc2c28589147a28ec51587f906b60df451a87cf148521e6213845890db0164105485d946e217451a88d1025a4bf4521485d90ba269c26990450c4228f42fa85f30af63f5451d485d945621744d38581208a28f242eca2b027e187c42e8a3d134e161c51d88658a463f643fc900700b24ef410f820290bb28ac2c089a68e4f12dc39348538bb22a72418c72d0e4a1bbc3a0832b260a145a40ed33908f920667ba848c90030c24844434b80b20d2a3e9c5b3246d1f3e25893ed231901a603482fb023200c23e3c431085610e47ae47af970616a4592467980be19e2324c40d10a50f46217834707310e5e1ef9106872b06840a4432d865a18f206ec1a921ed036e904886081b303bc03e405d896e417c2ba401580ba00541e8861501b201ac00f923905e501c60a982ce80431bdc1b84015802a00844324015802a036c06e80d90a12017401093f7072a01c4035806907a20cc4177407180d201c21cac0d9019601a40e68071910e35f40a98da280430e5c0104015872a007c00a813d0c924fdc26980708c930e54255805d0042228406c806b00d2007c91c887910320bbc251830f1fe50f46035806905d9036e3e780db00410e5602e839510da0f443248fe51141192643685750f121d141cb851087a312e43e9439580ba0e5c010839510ca01ac034908f0f8e1e7a1cac397072a037406c850924f60084065806b0c921f3c25c8eb31cae073419b83d11dd5192603680691b9a3c6424d8f02872b12dc3059058821b3f8c0bc405d8c220174400805d10ca12e43e7405d80ba043406e80d90a12008406581cd05e638d2086c61127ee0e5c086414381e60caa086c10d01b2017430a806b003e1e7c18792a2821b21b402e80cb01b2073430080dd00da01ac03480670c26225c40e85090f5e1f4c0868da31c4a391c6599075028615541ca8153045603bc32493ac90470c1c17d405d90460e5c02e860120b1208e02e8801896e1f1e26787c68f73133c90b47ad8b524b22268c3b91e6d0e5e26884f509e62172038c10d00e1036e3e984f50f8d0176308805c80e3208c27a883080bb037406c806b00d2219406d805d1b6214249f8405d81b620043e7806900ce0174642822f1b9d017643287ad01ba0364036806700ba050c0a28613112614249fb8211042633ac0388f0281b7200406e80d900d6019c06d850927ee3adc74683371c49036e06e80db01b201b430988930a124fdc2e287b880e30e541cb807300e14fe61be9288a7ef228427a88649f6f3edc0ed53f180da01ac74a849d1d39451e0a98cb48c9300e43249146a36f46dc03e53ef8b660b042e753ed8f021c947e953e98c260bba67ec5b519fa152a9f0c5b1279f0df491551eb854a47ac93053c58ad24e1a8ebc28b23ad46f60d191bca77313bc9e245998b461662968c5a325a102ae07580aa82db16d40b646b3852e1aca819c06120650cee185833aa7630f2c01d807a84bb4ec412dc62d04b609749dc53b18ed6194c3738fe127620caa9e3c049010d0e1e02b8386a78704148285217824e485a840c29f23a5372e84085cc99d3362467481531b9549fe44a831904ca0cf26a9c09b0132354a8b5c2d90bf141868308b6a9fa317d408f40f58136027488e40b581ea02d2780c52506f615126b8d3c30a991eee301916a8acf159c2fc41858c2615ca0b6c52703fe151a07cd3c703ce16c407c8f3904021fe42fe919723620e1a07ccd710b624f3c0f3816d040202240ff80f9061a32c49f185b10a8a149468593e1030a060c3dd416d95a203e60f384df19620bcc07c85b102da08040448387279e0d248f7927d1d3633a478d8f01045e0f142aa89d282db3f4498e82f3061a09fc140824523e63f440b681932272495481b927e82db05b417b93e8a7d7149c9e053e1806205bc68553df806205bc17d527f8b8a1732306c60d24fd4ae627a8fc49ee73dcc95c53dd85be17e26bacd7519514f6e2c4925c9d7b16b42d38a809cdb11543d54e69a4a6174a6a9c0c901a64f6a1a5c09f069535462d893ce9a9b353475e8d5304a639b26a6cd4d049e095c6a84d4d9a9a094473453d9809602229eac0c901aa0b1a9e9c5890afa28628acc0e322b14f460268088a79f4de49e6d2530b9d1eee26f8069021a49f43dd46b181be1ac29e0c5b10a8d456606882c6a20b01048824cb19962070c2d893c103cd424e015915899630c2c0f382c106320cf25abcb5721262da23ddccb10f754f2e02c854486970d2c0184cb1996235ea6d0c2c1050132c66d0815319614f162188f3ca7870e1c2928546a7830b049bc5083a1060bb29dac5a51f014eae27984f516ad4e561578a0aa2d718348b54f1d854e088a07cd39501f216c478e80510406149c2a24ed1855617120b5c16b032e06bc08f4d119a223b4477587971d65) (q (ReplayFast.packedGroup 6 0x9400b812102721bac06b4239827a026404d823903261bac090802901af035c950423980521f8c2c287d48417082c6a185952541082e04f809901361b0c6b641fd824e4a8209ec0d30192073414281c68267026404e911281af20fc40887ce805300a443e802901ae03d43f640d78052034c0648175038e035c0ba87d1004a005c04d8139024e35aa06bc7d101a603240ba81c70266035c012801709c204e409385031af904ce0ba809f0132009400b809b1bfa04e4361408f87fa169491d84e28053023c06b80290762035c014808f1f7e3fec099904509a6034c06481cd0132026c00b8025027a064c3e286bb1026202c97e88088267023c06b80d3019202640128017004e026c12681330abe41141f284d322ae073409e81930f8a4a2410581fd0fea20e43e087d903ee1ed2099c08f208a0f9489b877881ab0f14099408f811e08e416386111ff6035431147b5824e35ba06ac6bb013a026c06a82d506010b1e7fd80d30192026401280170fe61ed43bc83070d761f5409c81c5100a1fc4093862704ba347206ac0d50192005c01382c7040613961178237046a397a142d20303cd08e60478803046a08dc11780d50192005c04e8027013608e418086bb058e080c72f82d51cd509be23484e4811f0a14047826f0b62035c04e809b06023b442e7470f8aaa340a375c30d22451aee04e809b1f8509be06a80c9013a026c11c8fc3058d08e604d9324811f0a1400b80271fb2080c1428fd903d6148c0c287fd055a1c3c107809d0136480c0478803103608e435d86eb064e0c3c180408f9fb209bc9018d130b921fe429181850c26153c069809f0132023c0128017013a026c31182d513e244e49df9123027a1f146398c5d18de31d463b8c6b18f2068c147842f068e319a3fecfd90ffa481a406cc611aed1ff604c809d0b6a0c1413e41fd8132026c0c9809f1b02363c29a81fd1a5d1fd604c91c90fe91fee68f85351a551fd604c809d1b06361c6988fe31b210a1638782848e231fd42e6470f8192005c7cf4285850a228c06a8017013a009c04d8fc304161c3c2aa8711101a1fec1118cb68e23228c2aa8017004e082c142857b01aa009c11187f103ee32da387c017004e027404d8fc30416225406a80c91112203c0fb82230ffa0b1c201ccb9196d0a163098cbd050a3194187854f114603540648017013a009c04d881f08063fec311820905aa3f0c1638c630e1e1274431885f102e168c829470f813e023c04d8d07193e33046678ce1085e068464b4403813e21f444e8869093a341c1fe8844850b035c069850918ca027c04e809b050a326466b8c8119b21384387428588060a12387c61305ae188c43e440381a600940a842858a9e228c04f80990052005c04d8c7f18be324464584e1086a06941a3840305220a1464a8c83191a0ffc3878711207a40ac1d0839b249e125c1d983b718d2323c643848b0715323604f8c8b0132317c20885c91919100e04f8c8b068e026c63f843509c2026462f854f011e335420183ff194e4a9266ac1a5086a319c646870f0e2240f481583a10736493c24b83b718d2323c84c8c86994f183c04f8c8b0132317c0148017082a321c1c486210719319e03280ed207d319604d809d06010bf604e809b06060bf23c7c78f217605a2631c0d30132319463190b701e6412c6334c6581d603b466f904b194d228e63288a2997b035c069850a98cb02640698017013a009c7fd8209197a319413b91391959319604c8c65013a335412993d50fe208cc66e52a5908a0ff443e48a39146035c069850919fe13d443452378b0a07d495d905c8b1f16cc2c750dd8c523a3e2d2876a974316147474b9b8b6a0e0c9524b99859604941674b958896437a40ac74d102a179c29d4b938b52214a5c8d0a70add08660e9822704310cc65a181f513e90ade2f382cc82574fb491b84cf02b205540909305025a04ac9f882b7066119c686e8208866318cc31a8b9503390ade19285ff0bf617f45a189f503ea18d49fb8b9f17320cc419b8ba1056e060483d8b9326d62e6a15bcb9d051217f42ff85fb168627d40fa8b99040a09340ba8b9101d6029c15b8670a7ef434460053f18bf60bcc5ed8be90cf62e7a982c12d26092e560418b94a7db17ec49285ff0986243a87bc5ab21ed4ebe32e8078a75b1be4379534987be310a9a3c51b24014ce60ef834aa60b17ec2ff8919024e260a951c12d130548de95185fb0bfe48dc59952a38bf6130c0968924a4f711742ea525b8b864f0a92cc5c30b9d48de2fe85ff165a16144f55217a68e4d22909c1ad215502b60568280a41317fc1869134a28717fc87ec2e905da06ec9c78150a1ef07dc4295081803643f2747c1f510a539be2da85469ccb03f40e34ce3889a4202661ce6519c6330a732ce650456089c7374e659cca08c47474da381de08dc6d1508f89e6324a40cc6370c7609f2200c4eb103102d61a2840124b20dc2023c0470169422e0289090a11311a4909404f809e424283ac4eb0925417e04e82a527854166149821aa00f07441254ff3886e422a7f1c253082a1f3a7aec0e900f93b5e21e83ae844b3d7473a8ed7044a3a7a7aecf5d046608a47434f5d9cd608b473045db89e63dec7f485db0c813cde1b381da9e0705dc70041fd8fc620341298d42807f00fc12b81fd01553a3601c8e8c9dd7) (ReplayFast.packedGroup 6 0xe4422884ab0fea0fcc04547f5809a3e823f9c3bf07760ed462e87ed9a66073c6954407812e34bc00684071a711f9e16d8d268fc7154469587fb076e46a43f0d35b0b191f762fa8bab0a9e15448ce8d2c8f9f0b5469347cd812a4a523e2c22d1a6d1e36079829504560efc7f9475f9a3a06cc69a45f18aa613dc2f8470b885634b469a85bd9f96347227bc001001644ba1a0cd19238e003a006c341001a13dc8eb400d801a13de11b823318ba347c8688d1c801b0d042a883bd051603cc2148065175a0ad4006839b0e0240f43b0873d0b1a16448a685bf0b7a4ddc3c887a30eae45b4820831309f63ffa006c28b01e60d0415a8551077a10a4032800d09ee0e7c380903d0ec21cf482085910b7e16f418984fb0f1913de006828b01e60d0415a8551085201943858771208216fc2de84f70c160c4c3cd470b868634ac0088007051603cc1a082b5049a15441de8661209e1d7c03e82170b1a3174690852f009a436468f824f127a348a1a0c551077a0a2c21486cd0d9240f438591a9073e16fc1a0834709ea34bc7d78d348d0f10dc91f8d388ce716ac2d48a428bdb38cc65481571b3916be8d1868724990e2e18285ae82d74afc48d40b5881a02d2046c2c1011a1f3c2fd82c105e619cc2fe85ff05822fa45e890cf17f605ac61681cf19d6020c3fe87f5186230ac29a841b15f204b4482416b8ce62f445f4806702d604ac83f8be90bda2f6c175849b093206c46138c2f08920e2a339c16b0ce51ec61a191a88ce717fc51a408d8bf60b04179808d0ce605ac2ff82c122ee1f843ee8785985a07162fd85ff09b1023616087fd011a071416182c1049a1e140ba85fb0bfe0bcc09d87b10fc107163e280f1011a19cc01c85fb05860b0412682f30ffa0714053866d0cc201f411a8c30838b17ec17985ff02ea071409d87e102a62fa40d78bda8f8b023433980390bf617fc160824d0f8a0bcc3fe8c2b01d230c411a8f5d0cbe19ac053817502761f843f3815918591f1604685fb0bfe0b0c160824d05e61ff43c281750f8a04ec3f047c5976e1e140ba87b182ee2fa49388be28ce702343f682c10ffa1f143f687e304ca1f342fe91fd0f6205ac16182bd058209343f9867308361fd62fd88028ce703c42fd85ff23f21dbc33982f323821f84390815308b22f6c21290de8f8b1fb43f182650f9a17f42ff87f1011a1fb43f182650f9a1ec43fa8bbf0f8a4c245de47c58b922f1413285ef17862ecc2fe91fd0bda0af42cb88050eee2eec2b6855123de223c3e2845b071520165e281ad036206cc5d78bb9178218fc2708b7a8feb0b040b587b10fc6201412680e90fea47e2402c5fb0bfe0bcc8e087e11856054c3f58bda8feb1fb416087f50ffb17ec1798bb68feb1fb43f182650f9a17ec16087f50ffa1054401c2f318491ff62fd82f318511fd62fd930905e630aa3f9c5fd0bfe1fc602c838c8fc70b043f147ed858209c43f1c5fb25b51ec616087b08f93103443c47b18bf61ec23e2c5fd0bf61f2457589d30b0a2b8a2f8c295045e42ba1c5c5fd0c6a0b0c2d990ad216202648ff416b8bf60b04179816b05860b040e68be882d703840b58113003e00941c591b517d10e2e2f682ea82d7007c01285ed0bf617c416182bd05820bcc3f6811f02d63e0c072416b8f8a0b042fd82f30fc217f475c8bfb02d630b43f3802d003217fc3f1838b184a47c461847ed8bf60b041798be9035e0b0416181cc8fcf0b042fd82f3011a30c411a87e702a62f6c5f487eb835e412a3f3c5fd118a22f429a83eb18491f8e3e2806f005a00642fe85ff0b661f8c1c683f48fc7112c2e647e18bf60bcc5e8416b85860b040b547d9918204c4452416b8c6618d42f887d9039a05ac0e447dd866204aa3ecc5fd1d7217ec3ec833125b51f1600c82c305821f12198c5fd0bf617fc25684b706611f660958bc88fab112c1d847d196ca16144fe47c98f92154c2aa8c4c8f9330442a88c088f8b3e7c3e747b5a0ce1162046c2c307661f143e487d10f6a315461e8c47078a02345d247b58f921f443da8c4318760f041e28c3f19d62e8a3dac3b30f691f463e887c90f8a0ecc2fe85ff070a30f23e8c3b3058644023e4c5fb05820bcc3e483cf18611f2616087c90f9f17ec1798b9e8f9b00bc00e91dc8f930ecc11c47c587661f141e483cb04722ea23e2c3b30bfa17fc1c283b318860f5411c8ba28f6b17f42ff8384838b07143d8c2f317d11bae3618e751d3e089c67646c38d8608bc1148cba8d87398411a8cc88b5f3f0c0db82f88b2b491c9ae4533845208bc66244e589ca385c1178ca289cb08d41148ca4897f06cc0e64403998612fc27284028a0726944e044bf998608cc11a8229198d105e3058df8878716a451542c78b521daa142c3c30a2109561df83b519f108e607f808a841734341e28f48827b130c25b884c81af0294098817c805335246bd4027827a009400b80d702ea04e411c828501ae049c0148017004a05d409c813d04720b1c6a180c90132082c9508d1d04aa105c01385af0ce61dbc7cf8c6c804f005c013852f0a6608246b7420b824e082c01442c78052133c142c7c90f820ff43e64239813e026404d86c31bf9035e09e802901ae08e4183912284731ec425f87dc81af04f40148099013608e406b81930fc21fac3ec862b0b4a212c9b981eb1fb21f9a06bc13d0052))) (q (q (ReplayFast.packedGroup 6 0x153c82c40738ec603bc69280730b9234e23b1c80502963484117819f0ec634b42aa83c5112e1a1614986851a511e7680e80808ec7052c690822f100a067c4518d2f012e290c3b180731a721a1469482930ca2153c8e74763914634bc04b814b1a4208bc3fa8d35100a067c07087631a720e54699879d0ee62be68ab8d2a8f3b052c6908063033e19743ce91e0872b052c690822f0fea34d41eb83949487228c69780970296348411787f51a6a20141d983e51a6601d41cac0810cba198434191cb1a5206ec0db8d191a3612648dc83949147052c690822f100a067c7d883b307ca0f7c695803b0be234e4447879d850e1e72447c07502963484031819f201e024c68d81b5068117c611782950be1201607087f51a6a10d42188d2d1a5e1ff61a8840a8ff7228469747ed8c6e17523f0c56907ca3b5a3afc0ef0dbf347400d8c5c8d670a2c15c407f80f201fc07883cf078a34c469585051a591a360d781ad1a32409c68d4685836234720a5c7e7008a1a1469c8d1918ba01cc0a546859a32037c3af93c51a5a011462e8d1d1a4e06b40d981b1237234d469480dd0d0a1a3481687030d6607440ee81e31a3e348c8d1824d049e478c69246b384464f142a78d2d1a6e10d41e287ec829734740d88d29036634d40d68d1b0dbe037c3af82230296153c69c90270d161cf4359475f9a3a06c40d681e306010d761ae80868dbf202406f804518ba1d7c03980771a72347436f81ad036607748f291b91a6a4f142a78d2d01ba127421a868d0e060e7a3afcbab0fea34d469382db05aa0b7468c8d291a3a06b468d91b9204e1a1434586970dc205a484d8d2f251a34e20a5c0df044634dc9e28d2d0a9e067c066875f0fc231741e287f51a6a10d43f38d19093a1fb47de814a8fc334dc7cf83ef00964edc3fd88c48ebf34cc3f0875e8feb06cc68e47e1a78a34b424b88c28dbf347c11a8d3680eb1b7c8e340739a6e349c03a8d2100e61f823f1c437085a10cc6968d311a5e1f761f28fb080eb154c11780748eeb346436fc1af1a3901d614a8d1d036606c469a8d2904361ad43ba86b280e734740d88d29036634d431f84391a4e05048e380610dbe03c403a8d311a6e1f743f18771207a1fb403989d907ca34b23f6c49d073d1b7e0d88d29052e06cc69a863f087206b468d8093033e031c33f86df0eea16fc2a791f3237a348a3f1c1b11a520a5c0d98d350c7e10e42df87dd81c2037c5d5854f0fba3ada3cec5c91a491d8e02f82950aa61e743a38005275d09ee036802701ca46ec14182a7053a348c6908d2503ae09ec10b86b50eea44242cb85af9f8e34ba19bc0f10cf1073e7cf8c5c810b15a43ea40678f9e34a2022cd1d0037019c0e78d2d006634dc0228d330fea34c41f68d2b0686349c8688fa10ff6006c16d8d19093602149c387e31a7102169db89fa80cf16bc68c81cf1a5a00cc3e78d291a6e009c03390d11f42021468f87fb003608cc4028d251a620a6c2e48ceb218e088c69c8d331a6a344c24d863f16c1073e0198d3701fa073c69390d10116347c1f482331a4a0cdc16e8fe505e516be3f3803284ef0aa45ca41cf9a6e00cc03380fd039e34d40d980270892039415490a701160f9c2e941cf808a34cc07e850d1a620f9c8804085839e34cc02680fd010e0fb41f18d310fea34b2019cd211a6e03f40428d3900663494867808b1f3e347c1d9804d045209da019c0331a5a34dc11680fd011643441d983e306e7347c13bc7fb0ec502166908d3701fa16bc69280331a5a021404590d107c61fec5688276806734dc11680451a661fd469883ed1a560d0c1e08555050e03f47cf90d10066347c3fd81d306e5011669b80fd19d6022c8688d3107d2347c0228d2c8b5f34dc07e85af19d6022c69883e90ffa34b22d7cd210b5e0cdc19987ec8b5f34cc0338d37004e338c69a829f01fa3f9c2e4824d1a621ff4696844b010a46d441c90df1a4634a40d68d1903ae346c24c85ae8fdb44841734045808a1fd43f64085889603f4033809d245e0a9469480e521be0a4c0d981ad1a3234d48dc80850d16405c44781d3042a08a469b4085a28234cc1f48085003a4eea13dc0270aaa154c696827b1a71223e8688d1e911300240058f1290fb0874344924c90f334641708d2890c7406c03e485f9a5e2284696484da38a347241fc0271a6d20e603380ff01c9206e214842b1a5a3f2c69a4813a036086a408c287051a34948598d22901f0d447c9480b869e46ca404cd270fc30b6c68c46f59a3219268608d1a81130ed4695804d076602222c5c39b080f155469b42779a46347c6928277049e08cc4d6404586861fcc21480270b161ff429a8d2501e61f842aa8d21055201141cc8407088e34bc3e491890c91101e07e806721be039468c81b326c9011629a804506861bec37a8649080e34ba402c235046631743fe8d24880f1c0c33387010ec21fcc4018c5d0b161ff42238d25080e1632401c0f100f9101e2a88d390aaa3484154806b0e06199c81e802708520194079914f080e317407e80e5033e06c482082891a511f863f0839a8ffb349c3fa8d33039e34ac8678d1f0b16019c0138ce31a6a0d0c3f98429066e44e40d78d19093a0e6437d86f50c924124697458b8fea34cc0e78d2b06861fcc69c800d0aa246a46928701219e1d843fd858b0c2a41dc69347f581fa) (ReplayFast.packedGroup 6 0x68405f809300c219fc3819057202e031c6908557021640cc328821d0f8a00440e98d250736347c1d980771f36317208fc2f51a5a10dc0638d210aae018c0b08d190342024c03080bf0216007c0128033175a047c230831520ae19fc819904d0ca2405c381849d093e1f1410e8d351a4a00440e981d921920e6c35b8d3100ee0ef411d431585ea34b40318d190216007c012803301ce0e540728d31087e10ec69a91531a5d031e01580c7062a1d7c3df8d24862b0c542c582a1054e348c2f88d288b17031c146431585ea34b400f8025006610dc2148d391a620aa49e18d1c82c7018c68c80930342042c05f806120ae1b8433b8697062a162c0b145f180c6346404981a1021602fc03090570dc219dc34b911521d2162e0ba832503923472063c16105ea34b4031801f004a00cc2f882a9018e141e21284290b15031e03182f502c217c4154856b1a3206840498d2d00c202fc0858033018e3eec06e85071a6917c67e8856d0bee047a17bc2f71a450bd60318d1900c202fc085802d05ea10942248443087a34d46978d310352025c1ca867f209a1c8424c8d330be20eb41d983e10f9234aa2f8c2f5089234d40318d19084a06a421e8d31072a042c05f84431a5e025c826806120ae1cf42258d390a9e13d42df42f5805a3efc03183b30be23eec331804518ba1a2c69082f51a4a1dcc8e383e1039f073c69547738ebe3bac69b458d87ca0f7c8e38d370ee634aa17ac02b00660bd414d858c8d17011462e85f11f76198c3459017076602fc3fa88051a4a02ec17a4805876602fc1d587e700f91fd611580d90fcf001410a45f180c634642f881a91a6a142601985088be31f9c69483b300c6346405f810b005a007c0128147008a0ec462e854f238e0f9468e8d311a6e46d41ca881b0be11f9e1d980631a3202fc085802d034e051c1d8854f008a31748e383e51a3a34c469b881b072a0bd42f8c5f11a421c2e2b485d28be308bc27b865085eb018c68c8061017e042c01685f1053e0a6c14e82991a7234846948d23034e025417a9041072a34c47df83e51a6e154c6ff901707ce1a2c62e91c722951a263448dfe8be3007c01280330b5f0e5c072458d8e1634e42b48222872f040c68e42f5a09e43cc6ff42e598ba073e8a78d3680c700b417a8d39072e16bc17282f51a720aa46908063054a348c00c80cf053e349405cd0b50456073a031c2e505ea34e41548d2100c6046468d829f1a4a1d7c05c80e3012602fc016904f0f2a41021cbc2e505ea34e41548d21054a348c14f8d250ebe0aac69480e30232346c08d8bab0a9e44fc6968d37045a1fd217ac2e505ea349408c829d05320c0217ac2f50fce348217ac7c50ebe0bd469a843910090dce2f88d3685eb1d7c05f802d003200ac408842d086e10cc17a8d311a5a34bc2a79103072e203c1d98d2b18ba34dc8a783730cca1b3c3b082b521461632408c75f100b1b7c05c81191a36024c05f82e501c600b44028d2d0aae1942402c3b11f7e153c1d990ae81730b9407180cf0232346c05f801f004a02e406181a5034634d468e8d291f56006c8da82a71a7231746928d21045620146968ff30f1a0ecc9c58d30900b00cc13d8d368ff734bc2a788a08eef1ddc69b42e585ca34a416b8d268feb068c05f802d0f9a1e56217878f881634ba3bbc033045a08bc692883918b916be3ea8d2c8b172134072456b803e009401980e7072a03942208d308acf154c69b42f5886e10cc42f42e582320c3c015926106010b86212840a852b10dc21985af1a590a3e2b1856b0bf10a360158222817f02fc1468d39052e019a0a6c29502990a36085828d0882112c22684471a6234b469a8d2f01120a3c68c849d01ba0a567de83d0851f02fc5d5811902360b941708d2923d60a3a044c3bf01123172146c283017e00ac5d5828d04460a4e2b08566851b00b405f8283021600cc08d811d1a32102c68d8d2f0b8a153c2b48d2d0f1e05a62858d348183497c49e8300817f0a0c00f8025005600cc6908287051a349469180bf215a092a05fcd21052a34e42238d2f089634b41a3844d1a6a007c3bb8d31051a348c1438d25052634a406280c1017e042c17b82f51a3605a434c903d1a16347c0e9864f00723174044858a8eef0a5469c80330882204237ac1a9034a1bd23bac1511a311d8e14a849d0aae21f2385c42d086e10cc6988d2d1a5e027c3bb428f851e348a346c3d51a6d1a1621682972081192669481a71a32068c324435d8066054206cc22b01b1052e08d93dc80eb0a7c82840738202022a019c07318ba00cc1d9868d1a5a0384066835c80e700cc0398d310d1a34b407083d307962be4699403380e634c4019868d0e1500ce68e80731a620e5403a814b1a42067c01981ad0362317468d8d2901260a4c85783ab845e34da1cac0f10dbd01d636f854f0d1a34b40398d3102963484031819f01c20e5403a83ab231e0d246978097239219d21cac14b0d0a348203ac54f029634843b18d3300ea34dc11783950002223a3b1c68d1a5a052c690819f07c234dc695822f007619e404b87fa8d370ed4887468d8eea34740398d310852052c6908033035a06cc0d88c5d1a3634d469480f1093a1e52039c0730dbd01fe066808a80e734dc0a58d21045e34740d781ad0362346468d8d2900e61a3434d868b1f76001480b866300fe)) (q (ReplayFast.packedGroup 6 0x34bc04b814d004634b403a81698a9e3b5a0a6c0670432000c6908287008a3174115875f0ca10516694843d0066053203acd39004634b421e80670432000c6908287008a3174115875f00660ecc04483731a6e1b343b8855304f61acc2df83131a510036011800c80cf008c696806d0432000c6908287008a3174115875f00661094031806700ea471c69491bb1a460514698816903ae34e42828d2b007601e432e8d37204a154c3554145828a34d410c80031a420a1c3af804518ba08ac031806700ea34a40118d2d00da10b42138d391a5e027c7d541d78066008c696806d02d234e42198d2f084a08640018d21050e1d7c0228c5d0456018c03380751a5246ec691854f0d563ec4812865d0b1905a60a28d350432000c69082870ebe011462e822b00c6019c03a8d29004634b4036883f1f55051610c80031a420a1c3af804518ba08ac031806700ea34a40118d2d00da00cc2158439086234c469c8d2f055640d2033c0231a5a01b401987e31a72019c69a842b086234c469783e5206a170c8c74067804616f46964023803600cc03380c3004502fe00d8033028a1dd2033c0031a42101c0228c5d043208ac143875f03ae34da011c1510432000c6908287008a3174115875f0046153c69b81d7086a34d468e80bf1f2e34c2011c21900063484143804518ba08ac3af80231a72155c21b87150ca1008e05f8d310432000c6908287008a3174115875f006634dc2208555078a1c5437e87991a5e34d468e80231a461aac812865d0102453c8e380671a55008e82f80231f5d02fe10c80031a420a1c0228c5d04561d7c1df8429080e192a05cc05f208219e482787e68007000c15482192662000c10c804518ba02fc14182a11a460a9c69480e30ebe00cc05c81690d920ae468e8325209505a604a875f008a317402f80330e8e05360d5816881730aa414a8d38801b3f1c696400380d600cc0018d31206a34bc05c800d1a5902fe11b8d368173000c698806b006610f405c400d800634c40358033001a34d421f80b9907e0392006c0031a6201ac69b8219008a3174019802701ca110469c855105161bd437e400380d60864156804518ba00cc69b8027046e0f54072821d017e34b40068d39089a111c69a8d2f0172202424e814d07a2000c38186670419087669b821908a20ab410e870b1a5908762a7804518ba086411b875f0066003469c84471a5e427c38086cf1a3a07341928da30576348c126893c843306e4692420d877e200a0f2c2190072218a0ecc1e50445075e1e2864a837300cc6938e2f1a39058e0268f9e818f10a41da90c4817f34943af844b088634e4697822303ba078c68f8d230466090205cc1a9035621e2044c2870cc2413c3fa40759a32069c1a0406787d6117a031c01b06b9007e0838074803700b417a8d2d003610943ca401b818e34d4019801b1fee075a00dc2f51a5a018c68c80671a42031c69a801f004a02240d38d1d1a52006c86b8c5d1a7202e48638d310f1a34948e9833324a902e60718fa881130bd469680671a42031c69a80b9011234e40b1844d080e02fc0338d21004a1ddc32840898172019c69080c71a6a022468d82f51a5a018c68c8061017e007c2ab83952082194481e904f0f8a0874692801103a606e41cd8d1f1a620efc8678c5c817300b407180b9012e1e3a05cc1d91a4a033c0338d2100c6346403080bf00324104827820d1a720a9405c8d22841b0bd469680bf0aae1f1410d41d980ce348417a8d2d00c6346403080bf053e0a6469c8d230aae02541068dfe80cf031c69a806701c61422033c1d9062a0bd469680631a32042c0228c5d077e0a342a7839f0dfe3eec922806683b30c540638d3505ea34b40318d19017e00ac24f8145008a317468e83a11a5e076432a449f8dbe018c68c80c71a6a075c05f810b072a40bc0d38066874311147d44395818e34d401680971f5e34ba18ac0c71a6a007c0128d31218e34720ebc01f004a00cc073839501ca10fc69840c7818e34840eb82a700c634640d482f51a5a12740448d1b017e042c18a904d012a0bda18ac02b0629075e0638d210056075c3af8d2505360c5618a81d98a9e088a0ebcd2905ea34b408580631a3206a424e80bf209a058c69c863f10dd031e0638d2505ea34b40eb8d390aae07640318d190352127405f810b062a222482641d985ea34b40318d1902160a64691868901b9075e0638d2500c634640d482f51a5a127405f810b053e15ac8268163805a025c08f8d2e818f1b7c3af80631a3206a417a8d2d093a02fc1158407018d047e223840a818f457444983a0811302240b180c700c605847e882f51a5a047c2178d2f0d0e15ca08fc093018e34840318d1903420224692875f02c6153c05f87c50ca1022608f8d39003e0094019829f0ad616bc08f8d3900c634640d0809305ea34b403080bf084a111c22684410cfe34bc69a8d310e060d1c24e80890731058e69281d705ea34b400f80250066141c69281631a521d7c08f8d3900c634640d0809305ea34b405f810b003e0094826849d1a6a494c7d5416383ae1d7c0b182f51a5a007c01280330a0d075e3af811f1a720bd4696802d01c60aac1528d291a461e542f8411f823e34943af81d8823f047c07182f51a5a031c69080631a3200cc14c8d2303ae1d8c0b441d985ea34b421b80631a32) (ReplayFast.packedGroup 6 0x3f7c00342f5824e04b44ac42e585ca0bd44f042f7a2623efa17ad1ed05ca0d944e842e5999a47b205bc0f7016d0b7620684131f890ad632985df0a6d090686a8ed105f107f62d485a51709036608a8172811f07f40478b6d0482023c58685a5103e12ac2698e6d15b9023e0fe808f0912140406c8b17165213c448681271afa07241788d8a81b309040fe82b505ba0ff417280d912750b9626980d911f90b7690f8b7c856b09042d2881f095639b2154d131075909060fe84870c6e12ac5938b7b171e134c578850116d6115427884690a2a1d043a187350e6241ac7fc8161171648ac9928b8503920d9c71f41fd83fa2dec49c82410e861e0c7bc4241895621745b541fd811e09040fe92d90956186c0fe890d162e12ac3c087890d421d1428884e10543049c0bc41fd87fa07f44974241811e0a841209217125e432c49342a1848207f62d284ab03f90a564ec858515d1090658b91e91619023e40f89a10482266c28e8977132a0ff431b84ab131a11a427892b11fda023a120c295134625dc4ca83fd0c6e0a844b493cf131a267423484f10a42090404742a1852a268c4bb85a509564f6c4a6429592ee26541fe84ab09a625a49f3898c851b0724719427b89e61eca0dcc1f503720b4a120c4b70c0e11a47b884f10e6e1e0c39886170aa2128210ec359081108662d485a31625085610a8ebb1d06089c68b42158a66334c11a8e66841b139470f8cb5044e389a0f1d325112a0c6408c91f305dd076e2d982c10ba9075e1b581da83a3177c7c641cf8b462d520dcd2150a7505961828278829b24f49f44145805a007409c4109825a049c4bd40cb899e032a06ec09f088a474206cc4f12359032e25c84c51665032627a8b52817f06b473240b9817224642568924817b33a405e8d6502b2321205ec15702aa31c205cc4c324e502c647f84c312150226160833881034304175406b835a071a011c06b004501e62d6931e80eb16b4990406d86fa12442fb928880cf16d42a5406388d20d7a022c46306d611d201cc3ed219e1752019c0fb0161006e18385ff2269003e315920a801b4eac320400b8be60ba2004c2ab23a9001e185833c800b10ac076841109c2059434e902b0e2619bc1ff80070151000e848801d2611000668e80030206349400082891a520a1c3e78d208003000c1cb800100ce1144001804510360422000c0051a421f3c0004005801a001468f81d321da001468f804518ba00e400680630006039c0688079238e34748e28075041a00246954005801a000c065804518ba006c0078d1d238a002c32e80751a56001435a904f202e1c0c0198095012e348c99c8d2e8067011462e800300c6346468e91c500ea34ac8e380e700be410492580bf1a6a3dfc69683bf21f20832002c00d0006011462e8d1d238a002c32e80751a56016410a804518ba01d469580030196032400d81d1000a00c410683491a59002e000804518ba018c68c800d0006039c02f902500161d1c0d090b505ee346a005c00b0429003e006800100c6346400780330342346c036865d204a42d417b406d8006018c68c8d1d238a06a469a80e7008a31749d880811a561fcc1e98d2d1efe34ca019c1b91a4a00340318d190006039c068804518ba017c3a39041201e40c432e904f000a020410b83b30726153c1d78d2c801f018c68c800301ce011462e80bd001d003600180d1019e03243bb4009a2ae34b2000cd2900060034690803300da34ac426801b012a348c0f180971a5e000c065834b1a3e002400080631a32069c07380d1008a317422881b91a4a042404491c70172197434191571a5a03741d08d348173011462e82310006039c346807c8113051c80e8e8c80db000c03683971a4901b601980971a5e0254691800301ce011462e806d0cca1b3c69b8237056a0934842406d808a0b92019c0631a32069c00180e7008a317402f87470cba019c0dc8033039e3492033c84d000500ce0318d19034e011462e800301ce032c064801b175606e46928d2705ba008c68f803904621a3433c402383ba202a006c0631a3234a40d3800301ce011462e800d07563a92006c0631a3234a40d3800301ce03440228c5d238e34748e281031a4a08ac0068d2b22ae34b41df80b90002002c87680d8801b00ec03a83cb0cf2197400590ea8007008c696800d0006112437a8d34800700340118d2d00da000c6908219008a317401980631a32069c6948d1d2376348c85e8796801b00346988067004634b410c80031a420a1c0228c5d04561d7c0448d2b00760f2c33c84f7012e1fea044c1451a46027403380231a5a01b410c80031a420a1c0228c5d04561d7c02f80330692022482080971a5e110c07282a51a7205342a784f702d30ecc7d8414d800634842b387148113008c69680891f7e02240118d2d088634bc04b83ad0a9e05320a2c0670432000c690804518ba08ac3af90188113011462e8219000634841d9808880eb00ec1e58802801b019c0118d2d00da08640018d21050e011462e822b0ebe017c019843d001a34dc01380e5054a348c04a807520821f34330854f229e14146954075801a008c696806d087a00cc69b802701ca0aac324400d80ea008c6968169001a34bc69c80231a5a10f4019806d03ae05148dd8d230b2e000c690806704320a1c0228c5d0456490435541d7801a))))) (q (q (q (ReplayFast.packedGroup 6 0x1854179861309b60d7255bc5ff102246ba1f9c4f5156d0d76309835c871b033438842e588b611740724229896e27aa0dfc3270b0506f614a86130c2a06f422d85c1074e2dfc2b684d90ac106f630a8229037e184c0de4229852a184c30a84d90452116c2e083a716fe15842b642298a16185405c861b0efe1cbc26c82f317460a541148c2d0c260b9480f83f325ee0d3c1c642e58c2630b42b085f908c2009c2b685d307220b9443c8e328ac3158c2b083f925ee3f242e942298c2a136417980b9185a184c87e8e9b1e32184c294800b05da43040dd8e07081605447858eb90226138490b8e731b1204b411489ec959318e42e744a586422b22172c50b0c260bac7798141094a0b925d1c50b0c2a02e430d87890e8a114428b4b9fa5822cf2521c6131486088426d8ac986460392521c2e905da0c8488f48f58c621752285c6030a15203e4de85851529160e4e385851559142e30382e596c21614501429585ca16dc14a86270b06324c67387a30996138e3fd876a85cb0b9430986150a1613742ff8615004e0bcc9f2828d09c6203c2b644e389d617dc271848e8a17160c30a82f309ba4f9478c41bd85e60bac0de850a8b070a54521858325c9136e04080c080a309e4028827c85cb185493e84db05c90a5614a85890b062852172c3850c2a0bcc77c82e50b0a162447a883315912e5630184f3156d2dfe2e083a70ae12d9625b84cf124d2d4e21e82f68f531ea43214509826a1422131c5ad04c52be686082ee959f087c0c24ac789ea017255ec6370b9d290e2798566942f4b3c1774981888a079a407c44905ed1fee3fd880f15791cce2bf8ae289d31ccc27443c3878628bc2d68abc92ef1d2c3ab92d092d3033c7ce495986b612524a6c4f11fdd247625b8ad68cb3499432c83589233181c83247758af64c2a00ac0150ee9026e00a809a8a13005428446b5802a1ad2359c0150d65138e00a84e28827005420940dd802a037245ac01512390c5600a831490170054405401f802a007a004c0150011228e00a918690db00544364401802a100244bc01524b5224e00a905e911f00549e14889802a338a306c0150c19220600a935490fb00549124879802a46d242fc0152159213600a915a907f0054863481b802a3f7a072c01501c900c600a8030902300547ba480f8b4a2b92404d28b24c9201626b90448ff716a42d18ac08feb1cf45738abd15ca16949028ad4878716ac1e147f38b0a15dc4e947e79e763ccc2708e0c8e7b189c3148af084932b3c1248ae683af075c96b80448e271cf438947e39fea145a3e7c21f19111f3608390a68f8b22040a847bf8b521eca22bc45720411ede2d290648f6718ac32947b18a3606e23d0c5a90a363eda3cec48b263906d608c81b524711346268879d16fe161c575479d8b0215ec57344d193ae284c2bc8a1684ab095468784d11e9509566bc82551a011e6698182cf0bc617a48c2449589d612523cac5f30bea134c7ea41dd8a4e07742a3478f88221dba3c6d1a70b31026e04d929e818f106c02083b50686031c9d68370886f024404b8d40873f10dc1cf4697860a0be205cc0cb017108261048dd50862376a104c435085e37920b3c69702cd00e60258f9f019e479401c81dd0412158465942098f1a012c7cf80cf041247923c6c04b1f3e033c8f2803903ba158c65940398f1a150c01c420983ba344c104478d8096436a028c051041105260ab879d02911dde0988c7c8eeb02747ed477381de08dc843914e8a77146c0fa853a8ee313cc2788adc8ec70c0c17c475f898a2d3a39ed3e5097223ea35ac5b50d6a05b4912473786d64c3c0eb4713a7ca24942668ada8e17405453285a717051c062bc851b1e6d14ee2bd853a8dfb13349cd46f59e06352a36fc6050afe1862213c0ed084d1b36050817a8d930ca44c0905c8d6b1ad42a2416ba57e05ac09389848d6f16a41cb46b5a30e08042a646b382da2b1a34ec10902622442213c411084e1e820bcc1790d461a7c7f08fe923291a6e34d812725451a6e48c813111691a366bf91471b491a2e48985a3122d1a262d18b268d0f2a2c2dc8a8c854f0bcc15344a188d213f425046838c0e11a427886172646128233ed3ab16f9104e0828412811f13ac04746778c164d4a12ac3bd04a919be216937a8bdf08ac8ef456b87ca15aa154c5ef0551198e214869a8cab0264854465181d238920cac2c10329192e01a8f5c8b1b18542c6458b8b66162a324c0fb2051183618393de8be310b499745df8b5245ea2dfc60f0add16f6184927e8b5f16ac795459781de45522c6c6030c19162e1848da08aeb160c976435386920d4c249456b887a3eb22b3cad30a6f13d4570453381ee40a2284c0551f65141e1288eb281d703ac9474505876e1ec227bc1ab0c7e19f2272c5c1074e344a154c5f30551138e09b81351239131e26784bb9fae144216ec79326de1cec16e84e2893f13d43db444d8c16416c9a944458b664822221c22323de149c2a3443f858a16c493d41e9843e07a2209c441001102261848088880f168c2d58a2684c702947c2826287a716b43b543ab8976131a1d0d34b10e50e6e21692b4854f0bac17682a703b10e5e0fa83738eda18bc3a886db06e50e562d581f723e90dce15b853886bf16e48b2435d801615ba1acc4b70ae90d2e2568044868313ac183819c862b) (q (ReplayFast.packedGroup 6 0x12034d23500d1123e0d6884c88c3130c98d444b9e763d441dc8d1481d7024407543f989b23c6a1d1c23d1f85053e313814e871b0df456842e990be09941c542bd860a0be417d824502e203920a6c45d0299032627980c8854f130c9f942a3887213da147c36b150909e62d389e484e3160c13c4229945a088e0f889cc81ef03dc13e421d843a28ac2d28a30843b169c2d68ac083c709c42ba40d581aa33cc67783c919f5000609d8000837f148c0138f010a8a4ef410f8050811f47cc04741bd8a4649a41a493bc8377196c33b41b58b6a1aca0a7c6291439023e111829b04f1016e261822880a3148c1c18ab68053009c43e88a30a89008e14780510b6217f40138029011e008c1be93f91e0217dc2f9850920e9008e011805b011e00a40ba861500a20a3c01384d9029e0bcc0f386b502da0804016810b02de183482485011f86381c15183231e163c6483d81a505ca355c0028f10829f00a41478051004e4c940f3816f0d69044e1f99192811f00a4011861500a20a3c2d885fd0a9a151c1be85f70be6123c10e805b0a02023c15382f309b2044c08c8d891c0e3c64785921709c204b45cf408f8b6215341be848f0a8e149c2f983810bfa10fc30d84d91f3e023c22d85cd0896464a047c3250a02009c6e581bf05de053c40d83150b9e100c81d88930b1635344d48d108053008c14780510b621854013802906fa4fe456885f70be6149c0da85630922124c255808f0c3606f4179800b061e06ec7be81510b6e424c2e68abd057a0b920dec029051e01441be93f90bee18540118ad10be606f40dac5fd05d20a9a014c0230c2a014414785b10052034422d84d923260e8c1f9402980461854028828f004e13641fc843f03c643c40da802927de076c160830920263e8c19e4029a182185426c805b0276424c0a881af005211842bf838d24c62672230c9451286196445241b58046185426c83f903c60144147843f21e204ec01385b108c24fbc0ed82c106121ad40b681b5037e09f419e82ef054a026c7e844618046185426c83f903c6014414782e90be64a241c0846087f3016c30a83f883c701442d885470be60a3c247802303c5186e1119387273d123e2d880270a9a4fac43e42e9804e16c424782e9037e0cbc8d2405b898612dc02d44db9672169457b41b5a3ca47cc9c391ef019e2b242c1405b965e15fc4f5402380a20a3c2d8922b0c263f642c2852327c2009c2fe8615036a016c17989f121fa136405c8023022e046c28080bd242e3c6202dc5b124560e042728fd9087e016c18f81c11002118683c8894836b014414793e10c2a06d4146c2f309b202e414641b580a2148c110828f0b6248ac27293e10c2a10fc02d9029063e118405c81b488c316c49f781db05820c240b6835d24c209f20dac5b1245627c421f902927c204ec1c08fd90c26080c0ee926927d20f840da8fa30052118445b89850cb22632230c46127c216c4915835b09b5088630985c3044215ba2c2c3e3007249a22bec5a50eed136e8c692630f021a042cf43f38faa17321c6c9530b5a25c2147c28f071a136c301861b07e61e243a2857d0afe4aa456b457da55227322b1c113027201542b144db8996136c2bf891c89b712dc4e643f38c0616242be84db07e627f22c1d0f104f915d632485d289b716242be845513c5123e247928900b2136c177448f8b62123a2b1c0270a9a151c2b0c3831145142e9ec93d10a99136e2d881dd270e4fbc101448f8a4e0bbc9c391ef0b9d0fe6179828c85db4fbc0ed841301110ba617682e905d50e369e98aec85d3077478e428f80a216c401386130ff23f642918059051e0ba4028431d81a203840e5428f9e020a3c9de42e98b62465c4f842078b4a0ff4996405d86ee2202028c051063a0ba4103805d07190ba6028831d0c4e123c1fc4207840e13d41c6420789ea0ba200ec02f003a081a247c5770b0a16a44f1435d8882172422e809b06790c7618e835c87f34814174438d93f615fc5ad435d942a15fc5c0431d8aee161450c42e98c2a15dc3e842938aea1fcc2ba873313a1053616285d480b7009c40d925901c90146174805b029a0c0c44a8319004e4fbc2d98293048e200444b845d03820142149d03705250ba602d81db029b0c640f3814c852b0c640a64293804e4fbc2e1888f063220020a6d325112a4b3c0a6428f843e2ada035c61300d506fe18f831d05c901ae17482eb0442053c861405185824fbc02888010b8601ac93041bda1824c9202dc295037a016c28585b70bfe009c0df830f051e0e341fc821f052620441ae92f687f30e340138295037a185402d85c10b860a3c0df830f0a1616dc17981851d4e17dc0dd911f02a2044c1ae83f9091e03fc3f6438d8c2606f430a805b05e6407c2af914286bb12ac30d8f7d0f16410c2c1428f8c2a0a5402d85c105e6009c22e8a42837f184c30a82f309b61854179861305d1016e14a805b01c6034422d937e80b7185414a81bd0a160bcc309835d061e2dfc5d185d3055a016c2b685610956186c3c586ef037e1e7c27a8327101d016e30a80270ba60a540de82f316fe087c11085ff0ac60a3c55b838d06fe009c41c885f0caa0fec102848300b52e8e1ae8295004e11742524b7f8c26009c2b785710bee14ac17690c1037605440898b7f226e174c42f939896ff4a141ef849086bb) (ReplayFast.packedGroup 6 0x7a629581e8891f1e5431042078c52081a0dfd3cf037d1066315889885470a5c15143f98c16127a19ec1750d3906560118194867312ac4ac4195832a002c19c89e9029e07f419e433980160ce45d081fd0d110ce658e92cd03fa0ce219ec91914050ce648c8b60832b065419c83f90b660b0482e877f1ef61e043a6861513021eb420c833d0163133c05844199626296c4ef419587f20ce42d98195058241743bf8f7b0016260420c90e1067a2c3c82e877f1ef60cf459b87810ece1c9424784af047a4dd42f28f8b0b9d12be5b784af1681123e49489331396244a20cc419266e20cc3994419926620cc5a043f9867206542c5824506324c944008fc1091d0f6625b84cf12450cf6847933517290ce6005833d067219cc01190f7174226d219ec00b067219cc50a8a6703e2212c25b8b608673002c01191fb259108ae4d389ac80173f64115800b06720cf418683d906fa4f8c55b43d98c2a02e400580230c2a0bcc1fc433d83ce08aa19cd3e50c2a002c17980230a6509e657c82fa84570cf41c693e5067a0e3400580230b1a185c3c4874504f21c64115881f20ca0ce45918ac5072615fc58b43398832145a115c58d0c2e1e243a287190f161bbc3c3875d0e0e1e0419c8b2716462a144238849158a160c29083d90726166428883292566157465f81ab045617c219cc7b717163dbc578427984f2163432d833d0046185c3bf872f1ef61e1c3ae838d060a0ce43cf80630fa11e7e5818abb160d196e19e82790046163430b838d060a4a643c487450b4a196c031936915b1196e85c85108673251456042798016008c2c686170f021e2c37787890e8a1e1c3ae833d071a203c19c929904f2196c4b59069147d196e3cf865a92d7169c51b92ad1479251658f8b1326ae2c22407d2c90cab3af432a8a268e332c349b48adc8cb716b49b48a2c8cb3189c3148b6a89872bd42d28b30867b163401186190f020cf426184b70cb50cf62c680230c321e243a287810cb20cf432d92a924dd196e57a90dd166119662c680230c320cf432c87810e4a366c7e946598cb2169498c896a8cb3196c4c4443f8b4a2ae219ed175253218a49fa865b1341023e2fb865920e9002e52181e70632002a033c6150171002e00585231cde0a52005c0670b6210fc9f5800b0b160cbc047400b8b624f049f5861b0015019e9f2806705820cf22e8c3030632225449e880e867b008c033833d0c2a14ce26e8f1a867b16c444a92d3065d019e7ec861500ce292c2d8808e86730874515408f86060c64992833d035a41c43c68fc10ba1019e033861501f1019e19c85b506120a0418c808f0be6019c299880086731c64181831906711c661818319112a4c9436090c105de17cc2a48719128a092a047c895048e16d41818319011e285a55dc5b9211d290e7ec8a4303292ade27580670cb233f2525c38d01f1290e9f781db12ab110486a47b78c521eda21fc43f20522b4232dc1312462499c30b44d189a2255207fc0ff0501132e265821c84f309e432d89b084f318b41e98278946318a43b54a2b8e7a497250bca1724bd1b068f986c0934f16a42d589a6944312e495449ad935a16b44f048d9a72a297a469c8d311b1278e04190cf04f925c64b888cb097228024bbc977212d26a65418ab107fa2a92056c5b30159261e4f589f313b642244f647afa6221eba4bdd31515fd25e64c3897908d225ea4ced2dd1685261e2328463130d1e861b587a0930b29540528b0a93072da42568b4a92e3133c25b88c292a7016c50084ad13e9041e083845e929f260c256898a928b1e3419e4365855a4c1a124c365049124765258aff014a260a238c34f08e1203e40782fa8ce719cc48e493b8b5218ba48ecb1d0b5a299a46fc0df04964bd2468caef15860ff456f48b7a39e3b5c2e645d18b8a174245acb4b168e16e45a7483b8a36156441d85389153189c81c420b84160f549418cfe86cb22a45a1836506d22c6a454c36706d22bfa452c4f516d1225e2788b72827b04f442c84ad10d11d7e3af893a819303245bb84f116cd19f69d5867d09e22db241cc4e11a11104e2758384867f2af419f84130671203e86082e685db0bb4943476389ea2762389c76319911ae638993e50d711fce74d81571b61155619b867901d235522a9c7f30aa6155478347f39d2a1544750470f8e1e332c2a88cd28ec73a541df8e98865f0afc197824b0ec50bb690182ec8e1f154c387478d819e037c0e3477184ca2bea2b3c7710acd09563c6909681ab035412a47ed96be2dc427e8b868d73133425a892484771ae411d47d195764ab458847cf916a46ba302c6050c0e2a5a2ccc607269d0ad630c87810f061d3415a445786c2115a148c5e508f507562d3925c82670ff40ea40ad8266217c05680e483ab45b42cc9161052207522c1c6290b051e7e27a93968eef169c2d288d08e67168c2d289048d670cac341c12705a608c40af46818116490c91992b685eb22a417a88de8cb716944d34659826e04d445146558b4a28822c1c5a70ed513462d2894e857b009415e429385261342250c60b094115fe25b86828a0f03a428341d18bae07422bac52b0f9d12fe08284be886f024c21b4563831a122409d450980ca43ea27bc62923010e6e02f91b685170a2c1cd4491878a395a221c29b0885074631681d083cb089c0f24005834a))) (q (q (ReplayFast.packedGroup 6 0xdc42a986f311121be474e8663093a41fc6d846698d1e057a2c8c42d08563a844448e9c87ff039c7cf43d18116039e0738e2101a23ea21e3c54f0207008c2c840e78f523a6406880cd019e3a742158e2101fa21340818cc91a9e3a1c1e883c70f523a6407390950bdd0f461e88e95019a033c06887a91d323a74710884d1a9e143474d841b0fa50f4606680cf01a23a74710884d1a9e0f4474b8833019a033c0688e21109a353c0818e870f9e033406780d10f523a64710884d1a9e03f4664842b078e039c3da876e87a31ea474c8e2102063a1c06680cf01a221346a780fd199210ac1e38347082220ec3c7866d0cd240f437883d109e20ffa41dc0cf0f9d20ce3d48e9901a2106c9288e92904b19842f7481184d645ba2f7c5ef0c951f3e126825704a239848b78e84878f1ea474c80d107661f3c74d83c707763a4c87f8e948f9f1ea474c80d10f9e3a7c1e487d3a2ae3a4a3e7c7a91d323a541de8e9e8f9345c474247a9820a38823afcbd70c791d2e01192908e23250c09388c08dd3497c18793d720a50d9637786a706560d940be46e396ea18ac5908b890b4a0ff43c88fe925c10b4616893130db214f4148c72b0521162e426858a8dbf079c40081830fa5166e10e90628adb279c0f88a408a7310ac2188f5a895f13d47dc8676808b2424022893288d73f4c39284630c4e11bc2d091f6862b10446ac41c3862a070c072443f89e605e212ad39d04a9105e26e93f909b1095650981f114c908fe0f5800a845308f47c442238c5e339483242138da61c9411141658426258c0b28a6f08d62b5c4e6822915b61b7c3c086a1264a23c40b082a0845305947fd8a6e84270594537821319622b520b2c16515b9088e16785e926e905962358ad7047e059456d8023157211ac20b86190f02437456c416584262b540b28223061e16c42358611027e27344788229048e0c1c37442478d8209e2114c46b055a0abc2b685d5145a11041828240844711ac20b87a882cb11ac20b81650446190c3d1876708d62b5c56c8521087e166a111c30f03d611ac1098ad50452088c51685b5060a091c12a800b15b50956308861b04f10596235841704262b5411e816524ee08a618786970451059611e81eb055a093c51685b502c908fe2dc8ad8842711ac56e841715ae146c56c85b90b4627340fa857b0a7225dc12a883b0e961d5411e83d10dc61bbc37d855b205a084c1088895047e41a4537446b895e2b542358ad90b6e2ae491e83fd15a51ba64b181270b331ba419544af8a4612bc51685b51cde05b42a28201104a14a630985fd00a244aa257c24d0ce512168bc8f8688d727342358ad515b214742d181f515ba140c56d85fb0c2612147fd84af0ade15c42948fbf0d522d4c07180d10e22100a2b6c2ad055e173c2d98a2c8a07008c94b44af88d62b5456c85a30c26411431182d5095e44dc2e682f90b6624f2257c4ab0e7a123622887aa890b11ac56a8ad90b46184c10284af0b662e8456d85cf0b9a188c3b891030ae20b5434b446b8c26148c3fc856d07524e12230c20103fe00c219cc461129d0c2e153875e850f10d414342b59f8e4a24292930907e9087e20687c9068a462a0cec065012e10bc8204199833a066408a8a34832b269428181f1144904de0118135888a14bc8fd8135026e065431482b5067249720cacba10b3104de29791fb10a504d609a830b031618541798e36826b04d409b85ff032a12143e741958a5e1854408821f032a1114102421f89d6123423581370bfe0bcc2ae821f1aa62202408c5ff026e04d424187cf8ef21f3a3e8c7d125ca2d821f9c3f307e9203e0ab8cb49013008c94e47e5a4ae44942e647bb8f760edc1e78cac892307c463e428781de0a1c24847d1a5ca225a3ddce3b078a32aa3dcd2551f5903fe2d9808301fe022a3dbc8df02e64e623d6c0cf222d1e7e1a983ac8abb17d42ae47959d2a10d474e478b813a377444e478792ce28cc157826283d3091c0f4475d86fa023c2a24757a3e63c7417c4719804619f2383c5f71736204207bc0f704e11b36315894c8d9318ac802469d8a4213da339c61310c9082e10593908cb70aa480485448ac31584047408181020bea30bca1f0af62e322f8c1f726d917964e387e5137917664308ff11441175e304860b13f90bae841900b23ca0bac06fc0df02a116660fb89b08b1b07dc0fa88b886a705141a9452d8f8a14b40a84409a49210222bfc7bb1f6915762fb90fc8a7f189c95c42bd894a0af2299c8a5171d133e2d5853e8803037c07085c480bb017420044b787d63c6a257c02f255d02c630a80b088f708140ca41fb925628845aa4133801604cc23d8b1d00460654005813308f629f44b7860325924acc2d081fb14760abc4f0447b88f604cc0058023095e181c83285e30c5226643dc8932895f002c099847b00464b245b0447b8b5a169400581fd001606540998aab0b4212bc23d8998895f04cc0058ac714a111ee01181fa86c30dac23d4133824a0d845d08fcd02650d860928023032a002c2d085a323f62a044b98b2703f70c14301905d0d924acc3c0830f055a1a8492f828102c21b32099c02320ca181c4ee4125804616a496490f710a612bc15a81fb06c2207c83287910c0e1d5c4c6886b16d62d640928132856b0ad42ec85d7240112be6cc85d70bc63ff224fc12d1011) (ReplayFast.packedGroup 6 0xfe2fb8541092500f69138982806b0b9442f91a4804321cc3aa86db059a178c1b9401f91ae07c446240178c8e286a00ac0cf053e2e42008ca970af62a52002c0050a02485c74e40059c42005466480210022353c00a8cc901d2017c04880051d3238840738017038e3e640cf81b1035e3a747488db1003e0ecc1f283eb1d2a1e54749849d06860e6481e9041052e0a2475085c91d0d007e71080e7000a3a6400b9037038d005e0028e99002a332474f8017079e0f1474983a91d29005e00b8e21000a3a6400f856b1d423a7c01380111a9e005466480e900be02440028e991c4215c42a989d30b2a446c74882a31d3a12fc15f883e803f001474c8e2108823eb200bc0111a9e00546648035000a3a6471080e707660f941f58e9f004e116c00b85c900123a1c2ca8e910512221c12681e6802f001474c8e931d2a3a7c1d981750022353c00a8cc9006a03a475085050df61c0c33586670152029c3258415049a1b0c74b82b5003a4c2200ac0051d3233ac71080152002361200ace9b000a3a641f68e931c42039c090815508e636c40d78fa50cf63db424a80150306380c00b8e97013e10ec40d833e802f00446a7841515ee138401f40158242388474d81551b623e9407381af1eda0044860819a8023388400881891b0a063c0c880051d32039c60280151992056401b8e9b0ad63a5400b845f0876110488c8e971d423a7c74385510b2d005e71080110312361400a8cc902a636c40ac8e9b000a3a643f585011d3a15ac0d780991d3e005c00f833322223a842a992851d221bac85f4017800a3a6471080110312361400a8cc902b23a6c2b58e9507d63a4c1a18e9f0766054c6d885010f2a06047018041035e00dc049810f01323a1c2ca80ef073619e438d8283111e154a00ace21002206040c48d85031e06440028e992486011c1f88e9b02aa36c417681968023388407381c70106332471081af1b62054c00a4005800a020c71080e70022071c0d78db1036207240028cc902a63614044900c8023004474a842900ca00142288e2101ce06240c081911b0a380c00b8cc90e26054c01b8db1035e0734020803d0a023a7422883f50acd01060d2803f8a023a7201ec325199203c40498c05007a0cb48948e911d0e0a242ca8336807b014c07382751cc24514139826d1d0e336c1598e84802f020c0024011800a020c0028e21002200560598d84802333240088e93079603c471081531b6241fc860802d1c06005488588a10faa3a7474b8ea109c210344a4870d0d9500567108cc902a636c40d780111d2641fc00a8c050aba001404c845101ce0e9c035913f10f2174a00ad0c11c060f2c7d8910d02ca3a5c2248e9d09c214da008c0051c420d240598d8502a605646d88e9b07c23dfc8608fb11b2a3a747018e9709c23a7c01183d50c462b7a002c0111d26001400a80e1007a33243f991571a9e388400a81b31d3a00f40028db100223a4c66487f302a6361424581b11d2200fc03080ed0122301474f80170276062c0c685c6807b004474980e702c500560028db1007e00447498d4f1c42005474d87f302aa33246c290471d3e0ecc1f1803d22763a4201ece950936009c03080ed0122069c2868e9d11123a842a98685207a0e7a00bcea10aa60a8a00ac03f1c4244e401f8e21000a36c460280e700223a4c1f78cc902a6361488d8e91034e01846a780ed038e05d40bf833b1c06044400a8e9d0856408c742826903cd0056076809101ce3dfc74a842920463a1414c801501ba3a8474b82970cae470a002c03f017e02ac00284510e26388483e8d851a9e43047018177035e05440128591007a039c74f8023002e3a5c02085530ae204fc57540bf9c4206bc0a8801907fd02ae1d980051c4241f46c28d4f2182380c0bb803f035e05440128591007a039c74f8023002e3a5c02085530ae21b8c89692e6802f104400b40059c4241f46c28d4f2182380c0bb81af02a2042c0088e93000a0f841f180ab1d3500168838fb11d3a001474b40ab82b23322020c29f088e437a01fc0e700223a4c0b18cc9007e0f5474f403f807e05d46a780e700223a4c0b18cc9006a3a1c0208e6119b643948378802808300fc0ba8d4f01ce00447498163199200d474380ed00b217bc32f866b0a0e029c742824d20f100fe74f80e700223a4c0b18cc91d0e353c0768e21248e00fc1ea85ef1282199433386cf0e423e6474e842b08b202940e48325057500fe1d98e8700223a4c6a7809108a238840738cc9248e00d401f8f9907c21e540e3819f036215541448e90807f332471080219d361fcc0ac907d1b09005e07687b501510046073801107660f2c0458cc88023353c7108011002e0084069911b05fa44e2010ce210b22106c0768021049a1ed48a440219c42164420d80ed004205d43da9104804338842c8841b01da116438e87210cd644147109341066a301488d8e911992017c04890ab2426067c0d78e030cfe1fcc0bb82971b0a3a842b185c6802f00446648e871a9e005c20d866d0e3e1dbc055866f049a094473087c91d41005e7438825199100466a7841b00820ffc00b8019009601247308d851d3e14d41e880bf1d0e0894055803f0cda004401040bf8836010406380bf1d2a1bdc1f4837508e63a6a05fce210cda44140ba8177017e380a063c41b008238841c88343018e)) (q (ReplayFast.packedGroup 6 0x16c41608801035a41c42ea4353804609ae023861c801f3d3c0078093012e09ac3f787df23221cec3c987e9001e16943eb426b8126025c048826b110613a4234886e84d73d3c049809722d21a7c3538fe9232218bc43a85a51069061e256846e801f003c44d800f10f618ac0c3873b06a61e4a0c3c09320d6219a007c1e706ae003c0488097086e0c342c781831a8d003e0c38093012e11141aa826b001e20dc41a91910e721d948b6883c801f003c2d285a91115003e1b8800e84d711142d980af0126025c04a90491c0a09ac133917f1ae241549364371812e02441b8884f06d6108438b838e86e3024c04b809123221ce438b8765084245b41b58856801f024c438885109e6003a1aacf4f0126025c441884910b6457c7f487910b4a227a0c3c18723410d4e2d2884286931694424431b86361e347314343898e24ca19fca8315622ad44d49382838339644078da4800f0704003433b896a12e400a43378af60e82168c1f50b520dac1684335899a131456543338fe24282196c083219a0a02033c3531f7d011e1ec8629065a019c0118d73001607ac11193e506fa12ac00586150b42169c9e788d327f208042928047214211747cf432d87b2168c01192c916c9075601181d5245a0cb43c041d5903e008c52b81d520c10cb627a84f321ce160c5aa41d78a36075a180c36922cd0bf6317909d05db1b6c15b42a3825a1e62148c4b50a7d06ee14881bb0b4a168c0118777026624143e088ad03fe417498c877f11fe3dec38389f1120e16e48478902852306ec2d285a30046185418389050f82065c47f905d120613cc52641bb9462180c01192c681a707d416981b905221b6200ac8f905461cf406985b7002a16cc0dd81c711fa168c2dc88f7208a1734255848c8377034c2db82a3270a23f42dc88f70ff20ea4961401581a616dc15187bd0376071c2d8801483770a8c7fd88cf024a07cc0f382ec802b4e142e788fd0b720bf447b93270d62456430785230029034e0dd81c701a648f2176c12511b60abc39e88ab04c623b20ddc16505da233c47e85a70e7a06ea17ecffb05450bb6151816d0b621ef41768273208a48ac0f584ab06b60bf4455929300a223ba17ec8fd11e6034c9048f7311dd0bb647e88f711e6081c47642bf83ea049215ac5a310110a8e47d88fd004641743c090dd11d904de0968710824b0afc09288c10546232c25888c2824b0ad446288bf0b520a8c4658125026e231c2bb92c91199049646582b5118a049445f42a3857e12ac45f9045118e230c15a82a311890afe46688c3056a231445f85a925f10aee2568826856b230c46682bb09ea0afc30788c7056a232215fc2bb04163f9215dc97111960afc3c082bb117d0afe011861c8577437446442b58b62082c7f288cd0be64dc42a287a30f4e0d6c3928745056a4fe410e88bf096a4e5a15ac8c108c63cba151c8c90b52233414bc5b904d1062e0c589ef13ee189c27a9279095614443a082c713b5062e3088fe509560a5c151926503160ace2d088308547118c46688c525fe22fa14bcffb137622ec93287250e8228844e3420b84160a5c0a789f7119a28744f485a525950a660e481778f7605da14bc20b09a6087446689e9143a053c9da420b8bf6082c3fc860f0a460a5c24085f8852f082c3fc835b09ea16c4255846f0e4a1cd47e98986841713d47fd85b109561844105934508de1c9414b835b07d63f4c2ea89bb055a0a1214bc5b10a9a1514023852708a2186c1fc84af061e16dc17785cf21821dc4180420b89ea3fec2d884d3043a196c285820b01aa40dc06a904b1f2a1eec225420b8b62134c285865b043a184427a84ab0bf612041058451206e1eb47ca81d9095e143c2db873f0f96128c503420b8a02082a13cc4cd26d109d62958ace84e7148c737426d88a6115a0dfc613037d09a631381ba815b0c3405640b1816225ea12cc25704b24e9210ec8bd02ca09a47fd89b7043a0c3c9a889d8843b087441189cf02c2479c0b2421d82ca1d8c39e821d243a12e445e421d84d2184413685fb0b4209cc0e3854d268a3f942439183043909ce2d489c884db09b44a081eb04d209cc17888bd136e049c16986d90da61a943738329061e4d6492f4273a1262764136894104d2059427a82f1117a07248468501024e35f2136c13f04d309a40f589c913aa16944eb80230e7a088a134c9c913ae1cf400581c713b208ec16387808477008c82e41c7847629c40e38a2f13a20f0c157873d26c108ee0e383c315d21cf47fd880915cd071e1828ae9038e2b8c30487fb15ca16e4290823b061e0be411e84f684772ba439e9002844b3ae40b941c78fea1fec2d9873d0ed641142558ae908de05920d9c697034b09942e789550ba903fe9ec80fe833f121c1c2419b8b4a483a0cbc5b10eba03e20c7c7c304f10636308862083172b342f1933a831307d41578395047506064c2898a82ff4a2c23c41779c9239041dc8cb482c707d450541438c4e4292076c51d2139039e18291d881bb037421884391e8903767a084331ea5034e47988f907fa23b2067d3cb0a8d031e99385cc817f182493b40ab8a4a152a00bc017138902a65358a1503e2299a00fc58d003d029e25692f880031a6c000409fa4860662044c1430a2d01ae0b092bc808f469486785b1251247341aa83f28083207439b82352701) (ReplayFast.packedGroup 6 0xbc6b08e4f005a3b2c1278166805f093412b82511cf645c4765402d835e224a001c439086a021402784ef08620274001835105c1000e042804f005a09342778439086a10c404e80031abe3b2412882531dc210e421a8e790b960b8496a801c805b13bc21c843508620274212824d081600bc01680df0495027606e8f5e809f021421884350872013c6f48df30fba377a027c0850862013c6f1824d09de082421885c91b86379c11b821a809f021421a804f013a17246e0409d849a0412027c8a1010a02ec062824d0a9e15a40278037018637c46da809d02d201f432e90250d56040c1528dbe82071aac10b90071b7d030e3ee8084813b08bc11b85c91b5d013e12687dd1ad2013c69f85c91b8e094412b8dbf22e236b2042c09d086210d421584390176031412680851bd637846f78dd706a2030c6b388a1020600ec6e983e109160e1a081cded17be153c2b2855f0ad2045c6d9822f046a409432e807d079e1e746e940c3885610e46f784351bae10c46f08ded0176031412680371142153c2b48db31f6208bc11a83b310c5021612680c3086a10ac7a384311eae0d4421c8f651e2202ec7d888a105ae02141d9854f1e4e3ab47b1822f2182384c35781e51d9e45c473e40c3886210ac212824d0186040c7d88fbf04d63c22081c24d018610d42158439084a3bfc7a693b9188e0b6c16b82df2492040c91f93bc82073c8c75190d51d8a43040e98e10818710d421584250186040c77f93b9023e0b5c8608f231c220b6c86a8ea31d8a074e357822f1e95047e91f8357041e0612081c0c3076610c421580bb018a0f840818f091e2a3bdc1a888a1007602142a78005045e01f432e9025042e1aac0e98ebf22e239c2081c3e1076610c421580bb018a109414f854f0ad23f1c79885391d5600ec117881300f9030e21a842b08721094081409d886a10ac21c8425013a030c081c7c70ffa3d32061c09d0186040c21c83250fd6396a081c325086a10e43f5810307ca392a081c431086a10e4277810301bb3c3c06e8c511eb1040e21c84351f620c943f58e4a8187027421c8df3086a10e46ef84310fba37a204ec215086210d42778227020602740618de3023e3762061c0c31b821f746e140c3849a030c104821b843634f493a8dd107ca379c154c3cf0439086e126825704a236a48b88dba818709340618105820a36e48b880031b4e095c69d4105849a09441278d3b2116369a04ec1030862027482483250fd638c2061c35107ca4eea04ec103044e10c421280c302963b8c10d8ecb013a0a9415481051c9d0aa686f8e4e84370934128824f1ac2059e8458e7a829710d4218811f049a3cfc76e814b1aba095c1288e7722e23b1a0a5c24d0005030e0818227042a0c9421884350fd6030c0a5923f1c85052e1f2855f0551030e19287eb0862030c1f28ed71f6215945f78b5281870c943f584351c56052c3f582d7086a38e4212824d218237ec16d90d51c4638a412880c31a8a05d470c414b85b60612061c0c30dba42d427f81670d59040e1138215086210d421580c5084a13bc1a4810304363bfc0a593b88437228414f8f08820702ec062842502063cf462785650abe1f140d78e4c8207040c7a38c530aca157c72981af0f89040e0818eff0297311c91f8e45029641fa081c54f0ad215942af91571f620ecc1af803b00fa197433290250ec2086c0818eae86bf30f43e281af1c790d261268dc51bd637846eb8ded1142153c2b48db3046a409432e914f22ae374a11ac2170d56074c6de91711b55089e10a8325086210d421580bb018a10942e48227046a37846eb835122ae02147d888a11ba636cc1d9854f007601f432e9025042e1aac0e98dbd0ee236aa11ac24d04690a7e45083b104d7313c8994235853e1724218843508561ac47f38bf11c8a0d2472642278b9208542158f630b9210ac21a8f4708623d5c212835100461dec27c8a1e842b0c942188435085609341578215044e08d42e486b104d63bfc6eb8f4b045e0d5e16d8ea284d710c4215826b0a7208bc80f8eaa84d709ac1178ded18aa0d260a888a1023644fa135c26b1b5636cc2b491ee84d7407c4508c0b0aca157c3e24235846a3b6c80f8ee7045e3a2211ac2351b8e370c6e083e5231e37242b4822f1b5d08d611a8ed51dda08bc16d8e8a846b0c943f58e2b07ca3ec47698c1d1eb1089e2188435085610e41138ee91dde3b943ee8ee0844f10d42158439084a4f543588227045e08d46f78f1705b63ac211ac7cd1b6e3ad489e8ea8844f3da46fa8f6b227a3d5210ac06f086a10ac21c81eb046a089c77893d50d6208542158439084a1f347b44227844e08d40f5806f04d63b9c20182351dda1f8476f426b8b923abc80f8f4a823f0d4408f425f80461a6a11dccd11a02155c68b40db81b60b4a04bcb2b122212e459e84db25f10256485892d126e18ac2d283fd0f261cec7b88924812707cc2d582af0dde1b1c193917904bd02462d3835e801f0244049800e812302440078023012a45b2048c00f0122024e049889f04761e0439a8097232221d2048c00f0046024404ac7690f0609aa048c00f06921c543148091111a20dc11d85a520c5024600786130046025c04880950bfa148c7ec822108123b344088d628693025c04a852125560d242ce431b912a1dc418d916e86ab17f499283190dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x27f45b38627031a05942c386b7160d02b6490812d015a27f2057c6e306a61e043a6802313fa07d484b8b62815b03145834035815a00d43c083530dce1aec057816f02a71ad49a280f8815f05a4194830f0d2e08f40da8aff0dc62d2c45a85a50d3902b692f830f006a05a43738328806b0c142da803500320804056838b1f8609fc0578172815b02b428c8184815b08f401a8201001600643b386bb02fe184435a9342806b069c35d81851146149429385f30a3200d43b381a10c1a05bc19183211f8608f40bf83050b6a1d5c7f281a515a202b41f79255041a054a0d0c1a1036b0c14276858e834f0c140d34185860a06140d3c35327ea1dac0d384c309b616940318b00834f2d345988063167106160c286110341061601a818503432bfc86e8b4a830b05b42fe85f9060a1aec2da858f27824a24276880b034a047488e417582c20e8a01ac9f10a46184c3b386d30b6a17f43fc84711e7204740f582b702ea27c429186bb0b6a497c7e18323064208f40bf9197000a0b542df85c1006905fe57f8b4b03362cea04ec1f7013905a6548817f02d22a2c5468a910d0e18240c288a882ff13d45434169951a2a440c281a1151214740b4817f034d05a60b489ba834f140c54741a1937605a40a58a8e830b169453b417f83ea26ea0b4ca910c4e05a451181e703e2169c17a8c7c82d316cc548904509562a1c23790dd14ed031e06385ce82a7082c4f540ab86f602aa0a5c5fd0a46184c2fc814b02a61aec0b487068297052c33981758bfa148c30985f9029616d48cb416983fe07a20a9c6730297054c0a5800b03d6001430983530f021b4c0b382cd0bc60d4c3c086550ed5059e18c8303031d054e35d8523000a17f48d781b5023a185499282f282970c948398004823f4f649e8854a82370bcc002411786a61e04011876b259218ac00d410b840a04ca007c00f04d9041600785088207003c14540fb801e19e2078c00f0ce9004e007801281bb003c32640cb801e19fa05ec00f0e8d02d6007864e8133003c8264039801e4042002c523000a4a22014cd75012900163098623000a0e0430985fd0a4600e413a80231fb216144f88543005202f41be84d88073001430985fd0a46008c1f086251fb216144f880bd06fa11c2002c5232782148c00281851e0a037405a83b30a9e00e467680cb08821fe41be83eb096e49443128f0d1c8e1c0c33380f1013221a442c8d5909661942078c0051e0a0ecc2a780dd019611043fc92511e1a391c37f8fbb0a46061401c8ced04ea17f4309887d01f646ba065c523000a061401c8f0501ba040c1fa40058a4600141f09288800b02d406e8fc71e1a041478a86130a4617f42b4938f0c4a00140da8099062a2112002c7f90a9e0f8c67683b301ba15a400281051e2a03c40f28e7506fa3c6c31285230442032c4a9916f0b2a3b048888dff1ab2409432e8650820b148c08240dd816a148c3098d130aea0374082c3df2511037678a85230ade3f1c08283e107c60372082cf0d0a462a7477d893d081a37749108b2481bb148c2fe862507f61e2c8d7887d017b046c08b80bd012902d605a80dd0a46002c0c28f052512040e01c8ced0a86040c78684472619040e1d9854f1c8e1bfc7dd837d0a4617f430989f108e203ee085811b023a045c6e78e091b1a06840a9814681bb0e9c1d280dd1e2a011c1d9852f1e360f841f48efb19da102c01d80f1043e3c3205ac52300160ecc29786131e3e15bc6898039074e0e9406e8ced1e2a10b40238f1b07c22a7477d893d081600ec6ee80b51e1903761f280dc81bf17b404a802301bb011c78d40c586d607d42d482d10bce17a429e92d706c1030e556828f152102ee1d78ed7239e22dc07180d126f902762d5837281133b7c11c8d00810b48641a54051a6c22a92019c13303d62c3c5b792cd006500be0fa89be804b0894992401b804a2df400d8ffb154d006e0128b7d00362b84028802f16e50146007802516fa006c570887f091e24bc59e812d098a013c34786e70e82056c19583290112145c28881a7051210ac82b86e1062d00be017818d167900ce2d28222804b2d641ac8781162e43745bd401b941a006c5be8589004a2dcc0fa8b93162d009600d8b7d0016006c1d9802501f20d5418d4025941a006c5be8589125e01dc1d993d905e633b200dcffb00360094497803300a22cf40968b5908c6021413985b503d648ac1ad817e810b2d6459e892f141a29840f8849e80a32a9c00d8025141a24bc4428b1704f21d24377906914c216d40b68051245500965b980250037283400d8077125d006e0428b73141a07d4497809d010a2dcc5bb801b0dae1d443808b16803700bc59e82d30036049c4ca409d8b6629845bb808516e628342c080331e4a1d4c3848b1706ce0f741c98b58810b28344978077076616c42858a0d16ee16041d98b590cb620a2027c12d042500ce49784bd16b100be50681f516b2127c497402596f6168c40f8025167a2d6499d892e804b41142698ae1141a161c9794003810a013c00185c9005e10d4218904900de009477e83a907ca1f8477a859505523c32012c09d1db202ec01280190216046c08c8e0f05be311412685f91fba3b0c1288d5b01f649d401990131e5205d479091151e861a64330914e8177027483f8e42813b0f9435e8f58805f10c4126814b1dc6) (ReplayFast.packedGroup 6 0x56400180b303560ecc02f808d0bfa17ec2ff803b003a31645f08c230932055c08180b101de0a241b5807b166a197427c80bc803b056400180b3011a17f42fd85ff003a2f6460f8499020602c41b58023166500760ac803b016606ac1d985fd0bfe03bc11b8289229e1dcc07d8665049a10c43b083c7003a22845fe85350fa102ce2ff808d0bf6308462b8c5b005b08dc4a94003811a047c1ef845d02ca056416b80031842310462d8c3701de08dc144914f0cca1b3c15c8325224e2fd2001c11f02b2117404683df08b6000c6198c1917d630e40778237229e06bc7d180270cca07340e186cf064a0a0c15c4003823e056422e808d0c62173c0a083b3035605bc01d802d183e316407782370512221c00180fa805b0234318811f0b9e11740ac86330c6a17fc0598bf7184606bc7d1802d039a486c60b832504ee1e5c60740b382b200ec0468631023e173c22e83b3004e05c45f3802d04ee038c6098c030166047407490ee82e300ec0d580ef046e0a2407d85fb0bfe13e4185416f87be02349a48c1b17da009c0d7802d04ee073460a8c07064a1e5a0b6c5ff027505960a9878482b317ec2ff815309b22e9a0a9c5fb0bfe02e208fc08d11e903a604680ef01d22ed208ec08d045e08b45ce40e3811a17ec5e7815901c5046e02c85fd0bfe19c208cc3d7079a310a08acc3f079e3162081d0e1133903d62fe85fb0bfe254c19881f521c22d7a078c083033102362fd80f520ee03c404640f5811a008c5fb40f1804630c2046c5fb0bfa03c4046825481e302342fd85fd0bfe081405c84d917fd038e011809481971c0c06540df84aa2f32057c1290bb1005607a80af01c6071c08180e3038e03d405780f10e7a260410e8965002a07d406f40af815e00a4057904509561fec39e85672439044e2d192ca820f16ac2f840f181e2201405740f1815e041c00a821d05e203d45658a73066a04b4027868f0dce057c195823701e1041e09f80ae820716a455f40f1815e087401480f1038d03d60578029038e08742bd80f18e7a1fec1cb40e3805202ba06fc12718f902be05780df0e7a166c1a940df81be00140e340df815e0d4c3c0852f0e7a138a067c28901e603c2057c0af019e4c940b08adf12ce0054093817909e62bca067ca7515be20bc39e80cf000a071c57984f315de168c37490530c5e1e4c3c88fef02c20c4c377873b0bb6464419583fd0205033e5198a75015e1cf410e81f10f0e2b0a057c1e715be1cf45778005038e2bcc2d184f30f261cec4688adf2742059204dc029165901a62989292807b03cc01c401d803a0cca014cffb005100d6387823a805300a400285b1006a110c0ee867324563f641c08202806b00142d880350ce648ac291803c806b184400285b100521ac401a909302a20bbc14e91bf24a6031a01ac6111fca00a400291590b6200d40838dca806b16c42a683eb1b9500a693c80050b6217542e7844100520fac2a687f90a8a424c2f981e11da210040a8861b05dd00a600286731aa1003612085d2800b14040718a9d000a00340148613037900a600280e3153a16d41aa85fd006a00a4780834d069e4a9c17182d901f2135408f806880530c8c35d85b5153a151c18283550bfa118404d8fc302de047408c8115254e45ac05780290046011c20b8f1a815f0b0c92981e304f9026e2da81a50a8d01a60e480de806b16d407181b30a8d0036182816d0eae16d40678a9d02da1aec2944005860a05b40068005246a0bec17c86b5023a27c48f940059e3a0b54002400d81c62a740068035007b1394307904522ae15ca01ac3550235003607185b50a8e0c1400680f50d6a05bc0d282fe801b038c9fc81b50d76038c034832106460b9435a85b50a8e0c142fe800d271e17e408e8d0b015e174a006c5b501c6151c0f593f906aa00d440f803d09da1aec190832305ca0c3c54e835b20920c142fe800d02260ab416182e90b8e05fc04d844f00460f8472c41139cd209c2006c60103d609942e985b725260032034ca9d06f216d40678547060a05b491a82fb05f201a435a824504ca05c417285d305ce02be92980ae81c7148c07181130be617f42fb8697048a076450b411381c6497c18287790be605bc35a8561268603e2071c3050ef2069c4c080e30032054a071c3550342069c4c08523006a038406881cd01c60c3c18287790a4a16d4451816f05fe06942a68d7106b60b942ea84431f92099c08981930956048423e872d0dde083419485e4834f0d540d080e101a207342fe93a7034e0bcc71a87191c6d069e2f98fe503964d142438ad10402069a0e5c48f09d9069e0688f9f0be63f942fe85230bee038c0ec80e106aa073429285b5268a1f942438299043a159c73f417f903e1b8c33e833f1f220c9c0bf86e51ef615fa0d0c523060a09043bc85b50b9e0b0c25241858c52169436a417f965216945c74029a1a6072c014409b860a25a418e809b03960c8c17d403d808e0ce401e857d262900364bc84750e461cac7bd878906a600344d140af8b6a05fc8d28441030a4d140578270830b16d4247937882ff0d5417940af854a17f431e84ed279e1712056c0ad0dc62c1c1a9878121ba2d8a056cb63160e169431480ad16b605fc597848f015e05920bfcb0702fe2d8c2d292cb124105fe3148b62815f3e0449040ad815e05fc0568b2e82ff)) (q (ReplayFast.packedGroup 6 0xc296408980060bda041c0032361016e00191188097000c1a7403b800618f201bce1d1bee138470d402f887a019a016c2c52799006e0168ffb006e006c00a802d137e238c266802f009605a2017c03b005e13ac01b89bf00360054471807715421604549839300b6022468082ad00e60e74340405b803602ea01dc037005a00ec00d8037002a00b40179045137e12ac471805b130205a200dc037005a006c7fd88e28037006c04184f5006e02440164083806e00b404180919ff62a4a041c037005a020c048818d02d1024625c91ab24c9020e7fd802c80fb0aec1a54037806e020c03e801b0c4e041c2d580910c4e4d8c4f64091930200ba03ec083006e024400d8627005a024c03e801509a62cac0e792ca80fb0244017807d061a00b41d984d709d6163a049c0830122006c017807d25be025c26b84eb0125025e01684d3012d024e01791a10059024693c802c80fb01f400d8083005e29642808a4f21ce4b7c25c8a45060e02444ff82051d01024601784eb14b200b426989ff040a26ac340801500ee3302041c01b006e020c46a89030b5a189c0178125060e024c3174083849a000c46a802f1256020c27593a68107240c31489110b4a194c3a78037057e367a01bc01b00fa00b401b8929005e4b7c4c08b3680f707c415784851f2100b600d808300f600b42d38116805b01ec041802d00f6020c31382b480f701ec0028b6f01060d4c3c08627058e2c4a041c07d16e2058c041408d8b52189c84e82ed1275020e5bc807d16e2147400d8627162a16a40178c7d0bbe42740908b3b06b61254255867d243901f6002807b83ce00ba034c3690029018e9af835280bf000c9d3405186d20e146c9404b80b600ee0148a9e805f0144014802f131e251c0fa801b0c4e00ec63e85a3132100ee01788af00a2251c014898f0036189c084818d00960052017c01b0c4e0144014802f125204940fa805f067a063400a85870075017e3138c7d0b4624aa017c1270036189c028802f00f6017c00a84cd00c601a450485a30c5e1eac34a83d502bd01a6028802f0036049c03d805f002a018c313809d135616cc182806903d60d9449d89de80d30dcc2d489de80c7049c0fa929b0df9017e028802f0036017c03d81270c4e18440e486211fca018c04b813b095607d496580691afd01ee09386270c2200a4502807b0dfa00543108037015e2cda03dc1270d1e1a4c350876b0dda0a840be825b0652058495e8a5880c700a40c589f8805f017c471805f00a200a454f801b0c4e2a8c2d1895d024e00bc63e405180be0144552805f15460d4c3c090dd14f50146028806300be4f5c5bc800514be169c03d405180c6017c9eb8b7116f2168c8298051051223644c985a320a60c3c3b587410c5e1a9c28e8877049a1a5c11e84f72332006c189863f0dd2144c0b093a902f604bc213407ba72a0142031c063000a006c40f83530f0201ec52e83d3162501ee29783530f02160c0164063903e0d4c3c0876b0036008c03185a3008e42e425d406386a61e243a2919b16a1017e0318ffb00be0d4c3c0801b0c4e01ec27a835516a20b1c581407b80c63fec02f83530f121d1400d802311d216dc8b98451105a1452031cffb00be0d4c3c487450036008c02381d503f6131c0dd405f80be264c992816106aa2dc404a8a0b03ea049c08682d280bf264c52f82950dc622545bc823d0036282c04881f10ed202547f093b280b707d4180404b92da161c35b403b8d6e240a01bc02916a100ce2d180e6805b008c96485a514720014587401d822e042c182813303d60d4c3bf8f7b0f021d343c18023003a011c0168063271a423c5ca8593081e2c22016c1fd163a425c593401d80460864019400981e6145a001c01d000617f431a86310012012c102915103be278a004c02d00060234318800907e21752004c1530012000c04685fd0c6a17ec3188bff04aa020c140402d805a0024001808d0c6617f431a85fb0bfe18c49ec9243013e0a0434d816d01bd00b68ed800280130594001800901fa02342fe86350bf618c4196847b05e500262ff85b7001213bc01b802311d200b40b54037804600b40b686330c6a18c43af4009801200b62ff80030c6618d40784009800600240b6811f07e20f9c016803718b631646258497025500de2ff85fb04bd00b62ff85fd0bf62f4c02d8103246e0a9a004c5ff002a0eac00486bd24d6314a004c0030202110422f40038a02071400181590bfa17fc1c2801502320452001c5fb0bfe1364001800902b20fdc04685fb0bfe046c4a980f517f208dc60040098012000c1d9816502b2017c04685fd0bfe315c60f8c35189203bc14481ab086a02f432e83f718b2438c11b828700fa04146068037093a4c7416d8bc6803b023431885ce801317fc08f845b08ba02342fd8631003a316409e85cf00122fda00ec11f08b611740468631004e173c004815317e5000e1d98159023e023431883df0b9e000c00e82ab005a2f749a48c41183630fc0d48027093203bc11b82e5029206dc0888be4805b0c3c04686310b9e16dc2fe85fb0bfe00b462c8c5b17c2040c058849906d62ccc3be82a6805b023431885cf08b61174013800917ce08dc5f985ff0bf6254a00ec159011a17ec2ff801d183230d40168c38803b023408f83df02b217ec2ff801d2692306c0168c3e803b) (ReplayFast.packedGroup 6 0x14200ac35b000a005401983eb06fe0ddc1ef801708ba116c00580390c92016c0138141040a0bf43138bb101ea03a405280fc804f009c13a810b0061016e0fa800a8073001401983eb06fe0f7c0138038802f002c22880270212039c3138017000e037491480390231005e073810908a2009c0648017007309d402e4033802a002c0a480330016039c2d480c90212189c228835b002e023421184eb03d6059405083050b66016c1404033802a001c0b2800b02920d6c00380dd0b560424313909d0a3a00ca00ac0050b6206fa002c01502da0014084815702960df4005402381ce03749148118800b00540b6862708a20d6c01182930296039c07c81192452001406e4023802a05b41ad837d001615ec073808d008e059200bc5a9020e0c943138119002e48a4189831108460b1c7f780a30dce13e401c832a802b064c228835b005218440c68fe50046052c25589fb142a04942eb810d09ea14543a087430da61c143988015094e38b40384193a4f2120424381930052283c50c862700be09844d74193815a49e426984ab1ff611440a4802912622e0455484f50a2a1d043a1874913021b4c34886ef0d66265a078c4f309e203c20c8c3b3073100561ed801483170ed400a4181877a00520bfc3bb002905e61df801482ef0f2c00a417587aa00520a9c3c5002905361e0801480ef01dc00a414b8b0200520a4c587002904de1e4801482630edc00a411f879e005208dc4bd002904361c9801482171aec15e41038052065a007c36d001d0206123808081ff04c497e40e5822e047407280b081ef41a407340e58c4e03d206ac4930c6e4de2009cfbb0025033e005851b02ca4bba05dc367002902560bb801480a307dc097403b88aa0052003c025000e00541aa800b0612025426f927d01fe00ec09e813b18f601dc02880ba80770c242d98025000e49f426f80ff0076025400a83550826006c0a58cf500ee02ec07384c1000500962228024800f4fbc06782c10b66175418482c10b66116c7688801000e435407b4007861200ec003819111262062067c5b3029a4fbc2e1920303b6116c0728309063e0d7499240b385220052012c355112a4c9418c8245100200947e081ad0b15018e00180050016168c314876d0eca1474031406b8c521dac3d187930e8a18bc37780f50236047409586770c8a4be427a832b0b760c4c25a80cf0a25018e0018629060a006c0a4806b0256018c0cd917920a501ae00d806b0005011e00280030016168c28e804700360524035c4690c521e447c78f7b1fd203d4322806b20d5011e0018629025603c41c787910eca3fa400d8149026e066c0ba84e68007000c00280468007047c0058003026a16a4086876b0e8224ec377810b01aa054c134851326660caa023c003021a040c09981350ed61b9c83480468017002c05941718016247204ac00b0129005e005801682df002c0c04001801600020b6c00b0dc50596005825482c7002c2b6415980164e4a0abc00b0c2d054e00585328297002c1244149801619f20a0c00b0e1504f6005869a826f002c5ab413580164f5a099c00b279104be0058a408257002c585411f80162c9208ec00b1505046e00588408233002c4a54117801625d208ac00b12ad04360058ab08217002c5b441098016287a083c00b0ffd04160058a288207002c53440fd801629b207dc00b156903d60058b2881e3002c5b640ef8016257a074c00b1345039e00589e681c7002c52a40df8016280206ec00b136503560058b8e8193002c4e240bd8016262a05dc00b13e9000e0058b8f00364c940b080950006267c093843e80074c9418c8002808f002c50d4033801629a40f3899f112a08f450d800b27ae07c403a8b24804715e400a401d8f5e002e00e802300660d5418d800a80670d540f340238046045c00e800500664c5c09884d10b4e16b44b94033803a001408b83530c2a002c2cf90930066132c3c4874503aa144201fd0930a4e00fc31d87b6806716c49e793f90be60bcc1754023803a00140f3401d80660074023802316ba13d41a14047804641743c487450f02011c954801d21ba2c12019c01d06a61e049668b851d1e2c7200ec3530f0600743df801a804b4c942de81ad0049007600e8023161a181c30c878300361a243d9401d804641743bf8f7b0f021d9c05e852f017603743a580d50066007409a80c881bb02f405d804720ba1e243a2877f1ef61e043b387350e9a0c3c92f869702c208f406e909700664b440f5863f026604d4056826f003503769548b0881ab1c9c58440bd817a0d4c3c1801b022e1efc2d180bb02660c341a98b2709e6293457e40bd86a61e040f580230e9a425c05e8afd03a20b1a05ec1eb00460d4c3c0881506d61d3484b8d97025a242205dc1e70a5e042a059cb8300362d7c3f680b2816302c412e93a4816711a47c78b1a8163096c0be86a30d4a3f8437682d304b20caa057c46505b9027e64d84e119e1027609b87d8812f035400a409381ba1bea008ca99012e2a5453c8629012626f400886b68127147431485a900c6183c04e8093213902761b5836702d2188400a40978052018e54d88e100c6025c54a4063813a018c40b8615032d02760a586050c2a05a4264812d047e4baa04bc02315320d4c3c0874d212e024e0fa89bc80c7256c09981eb00c5000e00186de8123))) (q (q (ReplayFast.packedGroup 6 0x943f540d3804a0652067c02522b1032e01286b08193009492a40bd804a4f8a05dd3bf000102e6012904a816f187c00040b58c220002059c60f000102ae2698000814b009454240a3804a2aaa050c02512c1027e01289c0813700940b4408f804a26e2046c02514fd021e0128a7c80f3009449f4075804a0722038c02511b901b601288e480d700944734063804a23aa030c025138501760128aa880b700945564059804a2aca02bc025155d0156836800080a300dc4be404d8956012e7f28000808f4c04000404390460584410801a80230094008403f827e000201dc001004a072426980290152081470f8149126a299c5568b61007e266a014c001008627dc09286110052188401d8a14807f049c25c80b1007e178c36c82ce8087000c50a89e906d616a41518124808327a409385a9140612e401f86d927461e4a01dc9e90b52280c08d803b029e1eaa01fc745007d00e60c68000806f000402089f7005227bc01b8125097200e497c404180960004308803700821d047f284ab007d010601280010392011c3b586d30c2200a47f28043008212ac3a189130d221a0a025c02502d20cac37386ed0e8a00940e480470da6000c021876a808f04ec313816b1795010e01b8041122628845a2404183ea168c45982d2806f00dc04d8000807b000401489ee806f00dc59a40398b4627ca01bc9eb004a000431381690c222cc42d187930ca618bc3498fe10dde0cac7f2890f09561a0a019c06901a500c637a8d7e805b04a40204019803200ac0168031023e012c64e40319e621384705402d82ea04dc04f402b805605d409b8cf68057343408f8f34803300643f38177009900967fd8000803b07d424f4017825a013c334401389e64cfa007d2790001002e8228000800f16a42d189e4800700a4000c047000e000408e8007000204142d680fb0006006a000c01b02660002001c007001601ac001400b80260072000c00f0c56002c00080f10066005c09580bd016248740908fef095601b401d4017801600cc0078013000e000400b801d01ca1b240908031095601b200ec0f102da4ca4001401788d203c401c80f48027002c0158000801f038c097801701f9002e019802d008e002c00e800f025e059401b400f8036002c00e802d00a213f401e84690832189c3c8872f0c16003c254811109423fa49d080250626018431786db03ee4cac17e82cd02aa010c1a282c90026051a028c03d005a011c005801d0c4e18bc36380e302de488c06f4025808e0092016c007005a018c07e402d849a00cc016403f90ba006a011c5a9004500f600380630066001c005811d01f6001c07781050b52189c00882690b6e00f422881f72662098a01ec0070b52004427a86271fdd00c619d92f8802f13f42348038801f00cc02380250282001c005802d006204141888313000e189c31786ef0ca63f8408a812f020a01945cc803703de003c19581f5025e019401e8423002e10bc075403d80ca10a401e400f8c4e015c0078fee806f189c3c88fe901c60bf400d92e9081a1b32018c02d0c4e00940a0800b006202f408b876d0ca61e443628fe11fd207dc00d82cd007e4ba427e917d05960b2420a8037048616ba01fc1f7011900c6018802d0282189c003862f0dde03dc08e4031805a189c0128141000e0194052803f0eda18bc3c887170dde1a9c7f48051083e10a40bd81a300364ba4018866306220cac15880ca80a300b43138141007e1dac3a0840d1f4e006a01fc02d0c4e00940a0800b014a0194003862f00a248a403c86ef0d4e10a41a3817b02fa068c087803f03f207b405a80550656032202ac28901e6067201fc76d0ea248a403a8263213a43d4079851f0d7d00b607480fd01ea00b400380fb103e098c1578108804b0504003802501f6207c829402d81fa07dc0054025804a189c0a080070f223dec0168645002100b631381412712484406f40258c4e050400390530209001e0038613000200940b385d080574f84339402381764d1a003c00700b20004011802b240e424c02a8103027100ae02c8001071a16c405583ad0046048440f816d005600fc071802d025500fe08686b9007e058c26e8e76807f00fc07e80570076143c3a087430da61cc471682ce807f00ac016c5ad092100ae06e810901be039c0ac85ad0165008e01192070055008e02c80010b62207c01f835b06fa03e401183832782149c016861b010e4de419786ea80570164000803f06fa03e4849886d060600aa01fc00115a24a24903808f007d01660008135004a0504001816d0016033c0b6857b02ae0a5c06f405789ea038a000c0330276000409e84d9017235ea000c059000e02dc02c800700ae04f400084d901722f5436a817080b300cc146405183e6014202bc0470265014e27880ac808314741b5804080a3000c09a80ec809b38547b384e11eb5008e0ac8022805700ac7e781df26cd012e68284e11a1900e67c78002806f18ac3178b19083100ce02381e680633dc400840199a2a20e46504015802a391472a8153195d005600a8179030232d200accad02ea3922002c01500520054002860f0c420054002860f0032012c1c44019802a0014307801906fe0164026805700a640dc7f283a91f2a121c202801b1ff61ee44c08173004e017c3fb8036804f201c0a9880c802f1db417e8717083a) (ReplayFast.packedGroup 6 0x5405a80030056008c5a284c5004d008e3048023009a09ec00d402b8006005449a89330036081c482402781ca2d82012c01f002a153c0128003013e02d4092804d025a0c1404e804f0d1e1b9c0ad85dd0651008600d804f0e82224200fc005003e00540018051004225440018a6701fe2942010c0050062007e0028015003e00a40018a67126a2d1402d80a9025a0abc2cc401f8042007c05a8125009a04b4001822b0019007e001802b002a0084017830f003e04b4013401f802a007c46b82af060e006c17c82291209009e01080b5009a00cc16986d90e56009a019c01503e2006c51d820714c500be0118609017e190c15787a30f4a235c369875b025a0b3c16985e704664b12015c003002a034c010806d025a0b4c36c872b016a0134013c7db003500860108025800a005401e4021802a0084002859e8043001404d86270006291c183807a802b001400a80210b4616a457e4021804200942bd8627072d009600280150042276c00285a9004609a44f54021802a008400289f6804300142bd81f500422c0200ac015025a009c486802503ea15ec0104027802a04b401281f50af6189c3d092f1121100862d48020802b009401381f5066e15ec0fa8d970a3618b43d8801505a60d8c1b786d10db21cac0158861124d00ae3d187590c12008c3208559005600bc231885480570b2c23385ea804f009405a804d004e15ec0fa8d97018a146c015853b06c60dbc91882d30db21cac932847708ce2c34017c7a30eb2008c32085590ab610d4032821101260642015c7530eaa1cac36d933c804f15ec28d80690371009609280b5009a00a4012836b0b52467c9404025824a00a496f89dc8033006c7f58042802b0524019401389e6006a006c6d50bc2178c9064005800a004c02a80e1002a3efc0068082802b0064002801300aa009481b801480330014066801300aa022a002c005002602cc02580550006006431b819f0baa173411c85c1011201e200cc0030032004c02a800d0926017c6e69081004e18e44c087b6804f004c0028055130200942ea85cd047217040338014800b004c059804b00aa000c002819f004e00640098055001a040411c80d4804f004c02a800d004e020c88140278026015405980050096000c0cf803a800b004c0598055003618ac00c80031302012c012800d092600bc02f835b07da00143248dcd02e60544013802b1162133c45340199302006406c898100260154059804b00324b8c024848b006a40dc03c40358032004c02a8981028a3efc07080d88033004c02a9233002602cc4c0804b0916009402a84890032019c04a4019802602cc025848b00aa26040a2802501a24f1c00c9103012900660098055130202cc0258145091601e47d88f6101d1004e00c8039002600d4080845e806b00e400c83af0026009401a80611c8a05340988e5307de38f2030c025026e06049e88e3a806b009472a8e4902fe062c72c83ef1c81006601c8035002700e44c0806b0032006c28080252182018400a80051cba004c01581c080d722dc31b879e8033006c280803900d63b5c7d89009003101ae00d8501007200940308015080a001472e8e5109c23802030c0390077009404a400d801a00964c08074801b17d4025847f015602ec0068981004a00bc04a4025930200342fa8501009602ac23680bb00f23ec404480c701d1003600685f5009602ac03f400d8bea012c05580730bea012c055924309060d047bb85f701764f642a4801b0a0200345248097004a497c279803a801b01842fa804b015608e41ce800c80c317d402580ab006b0344045402b89160054002868c804b00947b38f35005604c43548f48804b009409b802b03021aa479640259e7605dc0c58d150d523d42011c5b90c4e16dc03080b5009612ac0118025061e00d42d985cd08a21f8a01ac003142226c42d59052804b16dc012854f006a000c05a82ef00d60c14040406b8196024201ac5b7016a153c5648080804b153c04b802515920272012c54f23e60a6c34b82f90c720092011c0b5009612ac00185b90c4e01ac0a5803500ee24cc0118908806b16dc2dc80610a9e02d402584ab00d602c40a58003016e340401a810d012e47cc5ae81890d2e294a058c08b047201cc734406b800600e4035857b016224ca035c06b1266245c48481d7124501ae03580b196824b7c5ae406b8c4e0e5c2d48b0925be2bf2030c06b0b720182035c5b900d602c4008810d0296153c2db8077001e02dc6808ceb0472174a05bced7075e22dc2e985b3019d02c62dc80b5000600e4025809b002212ac05892650e521c943a8846f0b421dd405140b18006189c03680710af61ada01fc18f007d0276360803e812f0b5401f408f816e00fa000c001017206c40d680dd01824fa203cc3f5012d000600081e700e9000603a830d017a032400086370306497c43c85d48003000403a403180f200c409d8075000609341028bcb1ade02c43fb40798062026c03c812503e2036c0084079813600c403c81f105a61b643959265002101e604d80790022499439686a701ae023a018c0df1166169c31493630139009e013803081d3006400d40e79046006c0b091e681cb499424f80170e5a08c49a640c781c205ca01bc03712fd009601280c68187009406140e3804a101a06fc02505e900068d0800081bb)) (q (ReplayFast.packedGroup 5 0x2422000c0010011001e0008005000e000c002891f014e1ccc4994009800a001e2628016800b005400380050056006c0564005801a002c25580050012012c00f40098002001c0068005001612ac01c80270076168c90e876b26c2414c27c84fb0d1e1d04144800902be05740918098801b000c00a802f0022008a003c0470006010c01992f90061000603780030026003400386270002003c00584ab004e00ec2d1851d243a4d8482987ab055a0c3c31f845109ee0e748b14013800e003c00584ab0042004c003c0010032001c49c8025003a00a2003c003001a000400386290b461dac373832b005208dc97940198002249c00f8b6b0cb2044a009c00f001612ac01640018006003c966800b095600340008023126a2d8496582b324c900060078001024a000c00892df13f50006001800d001e002c2558007005a004402780010dce08dc19540118006003400584ab004e0102000c00f001612ac0168001025a013c373801100260c3c00c401380060ca4006400f802a004c00780ad25be006e25c803710560c3c073400f802a02b40098035095a00b40074013802a004c022802b00362c8c31580530b5202ba022c0031701004e00980ac800f011c00340138956002c256802a800f000c0068003000e189c0248027008200ec2d180132439009e27a92f90a220a142d0873f055a3dec226400780060114003805100b6009c01140518092007c00a802b00022e5c025c0250b46401400d4049802e0116001800f005a24d44938033057e00fe49c8085121900b6016803d0006029c2d081870e661c94022403d8006247c49182bf0bbe2402016c003011e00c402184f50c16050c3cd86390b660c3c01f4007800604940148017007a00b400392f8800b00149fa4043800a1a2a020c005165900f600289ea807700145984039800a026a01bc005006d00d600289148067001448d4031800a243a017c005167d00b600289ee805700145a44025800a2d32011c0051689007e0028b348023001409d8d7e801b001400f809b002a0044015802501c60034046836b00450036002809b001612ac06f800c804b00ac008801f0b660094011800b09560014008809b1fa61c9423780a1014a0164031802d008100ae0028011003e026c00a81e70b66006c012802b011a01f402b402b800a004404d800b09563f4c39187251fd211bc7b880a507fa0162012c0050022007c04d836b018612b4237872524ca01c2011c0050136005402b84ad08d5007e0368005002a0174051809b016601340968185010d005600280230136007c00a8003016a01b402d85b3009a013c002809b030e0042011c005004a) (ReplayFast.packedGroup 1 0x140018007000224d2002c007000a000415f803f124d001e05a804d000e00043138005007a118c05392fb0b46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27075 : (runProg 6 (evenMask 217) (s27075,get4 s27075 0) p27075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h107 h109 h112 h116 h117 h120 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27075 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4182 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5163 u84 84) u107 107),Z909,Z909⟩,⟨Z1894,(R Z6394 u116 116),Z1894,Z1894⟩,⟨Z3018,(R (R Z7305 u16 16) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z166,(R (R Z4646 u109 109) u127 127),Z166,Z166⟩,⟨Z1128,(R (R Z5604 u102 102) u117 117),Z1128,Z1128⟩,⟨Z2164,Z6752,Z2164,Z2164⟩,⟨Z3413,Z7561,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5716 u102 102) u127 127),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z6867 u116 116),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3649,(R Z7750 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z680,(R Z5017 u117 117),Z680,Z680⟩,⟨Z1754,(R Z5856 u127 127),Z1754,Z1754⟩,⟨Z2676,Z7089,Z2676,Z2676⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R Z5236 u102 102),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1949 u46 46),Z6522,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7413 u16 16) u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4730 u127 127),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5627 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z6777 u116 116),Z2210,Z2210⟩,⟨Z3452,(R Z7596 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z440,(R (R Z4871 u76 76) u107 107),Z440,Z440⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5745 u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,Z7776,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨Z2772,(R Z7198 u16 16),Z2772,Z2772⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4545 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5266 u102 102),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6618,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3232 u64 64),(R (R Z7466 u16 16) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4758 u76 76) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1223 120),(R (R Z5659 u102 102) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2253 48),Z6803,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3521,(R (R Z7650 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z493,(R Z4909 u84 84),Z493,Z493⟩,⟨Z1659,(R Z5775 u117 117),Z1659,Z1659⟩,⟨Z2596,Z6926,Z2596,Z2596⟩,⟨Z3759,Z7820,Z3759,Z3759⟩⟩,⟨⟨Z787,(R Z5121 u84 84),Z787,Z787⟩,⟨Z1826,Z6090,Z1826,Z1826⟩,⟨(R u120 Z2857 120),Z7241,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4008 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5291 u109 109) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,(R Z6716 u16 16),Z2083,Z2083⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4829 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1384 91),(R (R Z5686 u109 109) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z6836,Z2310,Z2310⟩,⟨Z3611,Z7717,Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z4990 u127 127),Z599,Z599⟩,⟨Z1718,(R (R Z5806 u107 107) u127 127),Z1718,Z1718⟩,⟨Z2652,Z7023,Z2652,Z2652⟩,⟨Z3799,Z7839,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5142 u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R Z6226 u116 116),Z1846,Z1846⟩,⟨(R u57 Z2943 57),Z7278,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6422,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4676,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5611,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,⟨Z3427,Z7583,Z3427,Z3427⟩⟩,⟨⟨Z386,(R (R (R Z4855 u76 76) u102 102) u117 117),Z386,Z386⟩,⟨(R u126 Z1541 126),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6872 u116 116),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3658,(R Z7754 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z689,(R (R Z5025 u107 107) u117 117),Z689,Z689⟩,⟨(R Z1761 u102 102),(R Z5864 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2686,(R Z7133 u28 28),Z2686,Z2686⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4490,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,Z5245,Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z6546 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7427 u16 16),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z269,(R Z4738 u76 76),Z269,Z269⟩,⟨(R u71 Z1174 71),Z5638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2215,(R (R Z6783 u16 16) u28 28),Z2215,Z2215⟩,⟨Z3491,Z7617,Z3491,Z3491⟩⟩,⟨⟨Z453,(R (R Z4877 u76 76) u109 109),Z453,Z453⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z7797,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5064 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R Z6022 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2789 62),Z7209,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4551 u102 102) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R Z5273 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z6638,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R (R Z7472 u16 16) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5666,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2258,(R Z6808 u28 28),Z2258,Z2258⟩,⟨Z3545,Z7672,Z3545,Z3545⟩⟩,⟨⟨Z515,(R Z4915 u84 84),Z515,Z515⟩,⟨(R u65 Z1689 65),(R Z5782 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R Z6942 u16 16),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3764,Z7824,Z3764,Z3764⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5127 u84 84) u102 102),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1830,(R Z6110 u16 16),Z1830,Z1830⟩,⟨(R u120 Z2914 120),(R Z7246 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4616 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z5308 u117 117),Z1106,Z1106⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,Z7508,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z335 7),(R Z4836 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5697 u127 127),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2320 u46 46),(R Z6844 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3616,Z7726,Z3616,Z3616⟩⟩,⟨⟨(R Z625 u29 29),(R Z5001 u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1726,(R (R Z5812 u107 107) u117 117),Z1726,Z1726⟩,⟨Z2658,Z7049,Z2658,Z2658⟩,⟨Z3805,(R Z7848 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5147 u84 84) u102 102) u127 127),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1853,(R (R Z6310 u16 16) u28 28),Z1853,Z1853⟩,⟨(R u57 Z2947 57),Z7282,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,(R (R Z5179 u84 84) u117 117),Z921,Z921⟩,⟨Z1928,Z6446,Z1928,Z1928⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7378,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5616 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z6761,Z2186,Z2186⟩,⟨Z3434,(R Z7588 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4860 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1562,(R (R Z5727 u102 102) u109 109),Z1562,Z1562⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),Z6878,(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3666,(R Z7759 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z693,(R (R Z5032 u109 109) u117 117),Z693,Z693⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R Z2691 u56 56),Z7147,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4510 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5254 u117 117),Z982,Z982⟩,⟨(R u7 Z1992 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R (R Z7447 u16 16) u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z294,(R Z4745 u76 76),Z294,Z294⟩,⟨Z1196,(R Z5648 u117 117),Z1196,Z1196⟩,⟨Z2245,(R Z6789 u16 16),Z2245,Z2245⟩,⟨Z3503,Z7626,Z3503,Z3503⟩⟩,⟨⟨(R u26 Z459 26),(R Z4889 u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1638,(R (R Z5757 u107 107) u117 117),Z1638,Z1638⟩,⟨Z2572,Z6896,Z2572,Z2572⟩,⟨Z3719,Z7803,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5069 u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1817 u107 107),Z6047,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4567,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5279 u107 107),Z1079,Z1079⟩,⟨Z2030,Z6670,Z2030,Z2030⟩,⟨Z3322,(R (R Z7477 u16 16) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4773 u76 76) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5671 u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2262,(R Z6816 u116 116),Z2262,Z2262⟩,⟨Z3563,Z7682,Z3563,Z3563⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4931,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R (R Z5790 u107 107) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6978,Z2619,Z2619⟩,⟨Z3780,(R Z7830 u116 116),Z3780,Z3780⟩⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨Z1835,(R Z6130 u28 28),Z1835,Z1835⟩,⟨(R (R u120 Z2928 120) u128 128),Z7266,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4627 u109 109),Z155,Z155⟩,⟨Z1114,Z5592,Z1114,Z1114⟩,⟨Z2136,(R Z6738 u28 28),Z2136,Z2136⟩,⟨Z3378,(R Z7526 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4840 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u48 Z2402 48),Z6857,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3620,(R Z7732 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z637 93),(R Z5007 u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1735,(R Z5826 u109 109),Z1735,Z1735⟩,⟨(R Z2662 u116 116),(R Z7069 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3821⟩,⟨⟨(R u26 Z875 26),(R Z5152 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1862,(R Z6330 u16 16),Z1862,Z1862⟩,⟨(R u121 Z2952 121),(R Z7288 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u27 27),(R (R Z5186 u84 84) u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1936,Z6498,Z1936,Z1936⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7404 u16 16),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6767,Z2196,Z2196⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z424 65),(R Z4866 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5739 u102 102) u117 117),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,⟨Z3677,(R Z7763 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z702,(R Z5043 u117 117),Z702,Z702⟩,⟨Z1787,Z5974,Z1787,Z1787⟩,⟨Z2740,(R Z7156 u116 116),Z2740,Z2740⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4532 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z991 u28 28),(R (R Z5260 u102 102) u109 109),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1997 7),(R Z6594 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R Z7454 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4751 u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u56 56),(R (R Z5654 u102 102) u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 Z2249 48),Z6795,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3509,Z7631,Z3509,Z3509⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4900 u76 76) u117 117) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1654 u128 128),(R (R Z5764 u109 109) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2582 u58 58),Z6900,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3738,(R Z7813 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5116 u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨Z2836,Z7231,Z2836,Z2836⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,(R Z5286 u109 109),Z1089,Z1089⟩,⟨(R Z2053 u56 56),(R Z6694 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3337,(R (R Z7484 u16 16) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z327 71),(R Z4782 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1374 91),(R (R Z5676 u107 107) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6826,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3569,Z7712,Z3569,Z3569⟩⟩,⟨⟨Z561,Z4981,Z561,Z561⟩,⟨(R u65 Z1704 65),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R (R Z6999 u28 28) u116 116),Z2634,Z2634⟩,⟨Z3786,Z7834,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5137 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1839,Z6190,Z1839,Z1839⟩,⟨(R u57 Z2939 57),Z7274,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨Z162,(R Z4642 u109 109),Z162,Z162⟩,⟨Z1124,(R (R Z5599 u102 102) u107 107),Z1124,Z1124⟩,⟨(R Z2160 u58 58),Z6743,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3385,Z7551,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4845 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z5711 u102 102),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R u48 Z2409 48),(R Z6861 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3642,(R Z7744 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5012 u107 107),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1741,(R (R Z5833 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2669,(R Z7076 u16 16),Z2669,Z2669⟩,Z3830⟩,⟨⟨Z883,(R (R (R Z5157 u84 84) u107 107) u109 109),Z883,Z883⟩,⟨(R Z1869 u116 116),Z6358,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z7295 u16 16),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4184 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z6406,Z1897,Z1897⟩,⟨(R u57 Z3019 57),(R Z7322 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4647 u109 109) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z5606 u102 102),Z1129,Z1129⟩,⟨Z2166,Z6753,Z2166,Z2166⟩,⟨Z3422,(R Z7566 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4851 u76 76) u102 102) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5717 u102 102) u107 107) u109 109),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6868,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3651,(R Z7751 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z682,Z5019,Z682,Z682⟩,⟨Z1758,(R Z5858 u117 117),Z1758,Z1758⟩,⟨Z2680,Z7090,Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4478 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5237,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u46 46),(R Z6526 u116 116),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7416 u16 16),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z262,(R Z4732 u127 127),Z262,Z262⟩,⟨(R u71 Z1169 71),(R (R Z5628 u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R Z6779 u16 16),Z2212,Z2212⟩,⟨Z3454,Z7613,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5746 u102 102) u127 127),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z7777,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),(R Z5056 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1792,Z5998,Z1792,Z1792⟩,⟨(R u62 Z2777 62),(R Z7199 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4547 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R (R Z5267 u102 102) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6622 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z7468 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1224 120),(R Z5661 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2254 48),(R Z6804 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3522,Z7667,Z3522,Z3522⟩⟩,⟨⟨Z497,(R Z4911 u84 84),Z497,Z497⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6934 u16 16),Z2605,Z2605⟩,⟨Z3760,(R Z7821 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z798,(R (R Z5123 u84 84) u117 117),Z798,Z798⟩,⟨Z1827,(R Z6094 u116 116),Z1827,Z1827⟩,⟨(R u120 Z2858 120),Z7242,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4608 u107 107) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5299 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),Z6720,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3355,Z7496,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4830 u76 76) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1386 91),Z5693,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2316 u46 46),(R Z6837 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩,⟨⟨(R Z620 u29 29),(R Z4993 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1720,(R (R Z5807 u107 107) u117 117),Z1720,Z1720⟩,⟨Z2655,(R Z7025 u116 116),Z2655,Z2655⟩,⟨Z3800,(R Z7844 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5143 u84 84) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z6254 u28 28),Z1848,Z1848⟩,⟨(R u57 Z2944 57),Z7279,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4220 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z5170 u84 84) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6430,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z7372,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4679 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5612,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z387,(R (R Z4857 u76 76) u102 102),Z387,Z387⟩,⟨(R u126 Z1542 126),(R (R Z5723 u102 102) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6874,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3661,(R Z7755 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z690,(R Z5027 u107 107),Z690,Z690⟩,⟨Z1762,(R (R Z5865 u117 117) u127 127),Z1762,Z1762⟩,⟨(R Z2687 u56 56),(R Z7134 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z5247 u102 102),Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z6550 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7437 u16 16),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z270,(R Z4739 u76 76),Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5639 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6785 u16 16),Z2242,Z2242⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩,⟨⟨(R u26 Z454 26),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5753 u107 107) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z7798,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5065 u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z6030,Z1814,Z1814⟩,⟨(R u62 Z2790 62),Z7210,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3931 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4554 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z5275,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R Z6646 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7473 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4766 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5667,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2259 48),Z6811,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3546,Z7674,Z3546,Z3546⟩⟩,⟨⟨(R Z518 u27 27),(R Z4919 u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5784 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R (R Z6944 u16 16) u116 116),Z2611,Z2611⟩,⟨Z3775,(R Z7825 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R Z808 u112 112),(R Z5128 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1831,(R Z6111 u16 16),Z1831,Z1831⟩,⟨(R u120 Z2920 120),(R Z7253 u28 28),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4617 u107 107) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5309 u117 117) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4837 u76 76) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5700,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u126 Z2393 126),(R Z6845 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3617,Z7727,Z3617,Z3617⟩⟩,⟨⟨Z626,(R (R Z5003 u102 102) u107 107),Z626,Z626⟩,⟨Z1729,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1729,Z1729⟩,⟨Z2659,(R Z7053 u16 16),Z2659,Z2659⟩,⟨Z3806,(R Z7851 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z864,(R (R Z5148 u84 84) u107 107),Z864,Z864⟩,⟨Z1855,(R Z6314 u16 16),Z1855,Z1855⟩,⟨(R (R u57 Z2948 57) u58 58),Z7283,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4252 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R Z5181 u84 84),Z924,Z924⟩,⟨Z1930,Z6450,Z1930,Z1930⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7388,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4702,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5617 u107 107) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6762 u116 116),Z2187,Z2187⟩,⟨Z3437,(R Z7589 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z415 65),(R Z4862 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1563,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1563,Z1563⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R Z6879 u116 116),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3670,(R Z7760 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z699,(R Z5034 u109 109),Z699,Z699⟩,⟨Z1773,Z5966,Z1773,Z1773⟩,⟨Z2722,Z7148,Z2722,Z2722⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4514 u102 102),Z35,Z35⟩,⟨Z983,Z5256,Z983,Z983⟩,⟨(R u7 Z1993 7),Z6570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3205 126),(R (R Z7449 u16 16) u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4747 u76 76) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,(R (R Z5649 u117 117) u127 127),Z1203,Z1203⟩,⟨Z2246,(R Z6790 u16 16),Z2246,Z2246⟩,⟨Z3505,Z7627,Z3505,Z3505⟩⟩,⟨⟨Z462,(R (R Z4890 u76 76) u117 117),Z462,Z462⟩,⟨Z1640,(R Z5759 u107 107),Z1640,Z1640⟩,⟨Z2573,Z6897,Z2573,Z2573⟩,⟨Z3733,(R Z7806 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z740 71),(R Z5071 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7222,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5281 u107 107) u117 117),Z1082,Z1082⟩,⟨(R u48 Z2032 48),Z6674,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3323,(R Z7479 u16 16),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4775 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5672 u107 107) u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,Z6817,Z2282,Z2282⟩,⟨Z3564,(R Z7691 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z548,Z4932,Z548,Z548⟩,⟨(R u65 Z1700 65),(R (R Z5791 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6988,Z2620,Z2620⟩,⟨Z3782,Z7831,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R Z5133 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6154,Z1836,Z1836⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7267,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z4631 u109 109),Z158,Z158⟩,⟨Z1118,Z5593,Z1118,Z1118⟩,⟨Z2151,Z6739,Z2151,Z2151⟩,⟨Z3380,(R Z7527 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4841 u76 76) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5707 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u48 Z2404 48),Z6858,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3632,(R Z7737 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5008 u102 102) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1736,(R (R Z5827 u109 109) u127 127),Z1736,Z1736⟩,⟨(R Z2663 u116 116),(R Z7070 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨Z877,(R (R Z5153 u84 84) u117 117),Z877,Z877⟩,⟨(R Z1865 u116 116),(R Z6334 u16 16),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2955 121),Z7289,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u27 27),(R (R Z5188 u84 84) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1937,Z6502,Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7405 u16 16),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5623 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6771,Z2198,Z2198⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4867 u76 76) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),(R Z5741 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R (R Z7764 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z703,(R Z5046 u127 127),Z703,Z703⟩,⟨Z1788,Z5982,Z1788,Z1788⟩,⟨Z2741,(R Z7165 u116 116),Z2741,Z2741⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4535 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R Z5262 u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2007 71),Z6602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),(R Z7461 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4755 u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1208 u56 56),(R (R Z5655 u102 102) u109 109),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2250,(R Z6796 u28 28),Z2250,Z2250⟩,⟨Z3512,(R Z7632 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4903 u76 76) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1655 u128 128),(R Z5766 u109 109),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2584 u58 58),Z6910,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3739,(R Z7815 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),(R Z5117 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6074,Z1823,Z1823⟩,⟨Z2839,Z7232,Z2839,Z2839⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4587 u127 127),Z87,Z87⟩,⟨Z1092,(R Z5287 u109 109),Z1092,Z1092⟩,⟨(R u120 Z2062 120),(R Z6702 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3341,(R Z7485 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z328 71),(R Z4826 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1375 91),(R Z5678 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6829 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4982 u107 107),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1712,(R Z5802 u107 107),Z1712,Z1712⟩,⟨Z2635,Z7016,Z2635,Z2635⟩,⟨Z3787,(R Z7835 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5138 u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1840,(R Z6194 u28 28),Z1840,Z1840⟩,⟨(R u57 Z2940 57),Z7275,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4084⟩⟩,⟨⟨⟨Z163,(R Z4643 u109 109),Z163,Z163⟩,⟨Z1125,(R (R Z5600 u102 102) u109 109),Z1125,Z1125⟩,⟨(R (R Z2161 u46 46) u58 58),Z6744,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,Z7553,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z364 71),(R Z4847 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z5712 u102 102),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R u48 Z2411 48),Z6864,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3644,(R (R Z7746 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5013 u109 109),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1746,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1746,Z1746⟩,⟨Z2670,(R Z7078 u16 16),Z2670,Z2670⟩,Z3833⟩,⟨⟨(R u26 Z884 26),(R (R Z5159 u84 84) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1870 u116 116),(R Z6362 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7300 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4188 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5166 u84 84) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6410 u28 28),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3020 57),Z7337,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4648 u109 109) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),(R (R Z5607 u102 102) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6754 u28 28),Z2171,Z2171⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4853 u76 76) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5719 u102 102) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z6869,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127)⟩,⟨Z3654,(R (R Z7752 u28 28) u116 116),Z3654,Z3654⟩⟩,⟨⟨Z685,(R Z5020 u127 127),Z685,Z685⟩,⟨(R Z1759 u102 102),(R (R Z5859 u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2681,(R Z7097 u28 28),Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4480 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5241,Z971,Z971⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,⟨(R Z3121 u116 116),(R Z7420 u16 16),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z267,(R (R Z4733 u76 76) u84 84),Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5630 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R Z6780 u16 16),Z2213,Z2213⟩,⟨Z3456,Z7615,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4874 u76 76) u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1606,(R (R Z5748 u102 102) u117 117),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7780 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R Z5060 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,Z6010,Z1794,Z1794⟩,⟨(R u62 Z2780 62),(R (R Z7200 u16 16) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4548 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R Z5269 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),Z6630,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R Z7469 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4762 u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1228 120),(R (R Z5662 u102 102) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u48 Z2255 48),Z6805,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3531,Z7668,Z3531,Z3531⟩⟩,⟨⟨Z500,(R (R Z4912 u84 84) u107 107),Z500,Z500⟩,⟨(R u1 Z1666 1),(R Z5778 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),(R Z6939 u16 16),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩,⟨⟨(R Z805 u76 76),(R Z5125 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1828,Z6098,Z1828,Z1828⟩,⟨(R (R Z2877 u117 117) u127 127),Z7243,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6724,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R Z7499 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z333 71),(R Z4832 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1387 91),(R Z5694 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2318 u46 46),(R Z6841 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3614,Z7722,Z3614,Z3614⟩⟩,⟨⟨Z621,Z4997,Z621,Z621⟩,⟨Z1723,(R Z5809 u107 107),Z1723,Z1723⟩,⟨Z2656,(R Z7043 u28 28),Z2656,Z2656⟩,⟨Z3801,Z7845,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z6262,Z1849,Z1849⟩,⟨(R u57 Z2945 57),Z7280,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z6434,Z1925,Z1925⟩,⟨(R u57 Z3032 57),(R Z7375 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4691 u127 127),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5613 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z6759,Z2183,Z2183⟩,⟨Z3430,Z7585,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4858 u76 76) u102 102) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2459 48),Z6875,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3663,(R (R Z7757 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z691,(R (R Z5028 u107 107) u127 127),Z691,Z691⟩,⟨(R Z1763 u102 102),(R Z5868 u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2689 u56 56),(R (R Z7135 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4498 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5249 u107 107),Z977,Z977⟩,⟨(R u7 Z1987 7),(R Z6554 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R (R Z7442 u16 16) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z287,(R (R Z4740 u76 76) u102 102),Z287,Z287⟩,⟨Z1182,(R Z5642 u127 127),Z1182,Z1182⟩,⟨(R u48 Z2243 48),(R Z6786 u16 16),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4881 u76 76) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1635,(R Z5755 u107 107),Z1635,Z1635⟩,⟨(R Z2556 u117 117),Z6894,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3715,Z7800,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z733 71),(R Z5067 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1815 u107 107),Z6031,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2792 62),Z7211,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4556 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5276 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6650,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7474 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4767 u76 76) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5668 u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2260 48),Z6813,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3547,(R Z7676 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4920 u84 84) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1694 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),Z6955,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3776,Z7826,Z3776,Z3776⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5129 u84 84) u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1833,Z6114,Z1833,Z1833⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7254 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4618 u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5312 u127 127),Z1112,Z1112⟩,⟨(R u121 Z2119 121),(R Z6733 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4838 u76 76) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5701 u127 127),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R Z6846 u28 28) u116 116),(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3618,(R Z7728 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5004 u102 102) u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1731,(R (R Z5816 u107 107) u127 127),Z1731,Z1731⟩,⟨(R Z2660 u116 116),Z7062,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3817,(R Z7852 u116 116),Z3817,Z3817⟩⟩,⟨⟨Z871,(R (R Z5149 u84 84) u109 109),Z871,Z871⟩,⟨Z1857,(R Z6318 u16 16),Z1857,Z1857⟩,⟨(R u121 Z2949 121),(R Z7285 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4422,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u27 27),(R (R Z5182 u84 84) u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1931,Z6462,Z1931,Z1931⟩,⟨Z3071,(R Z7390 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4703,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5619 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z6763,Z2188,Z2188⟩,⟨Z3439,(R Z7590 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z418 65),(R Z4863 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5730 u102 102) u109 109),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6881 u116 116),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3672,(R (R Z7761 u28 28) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z700,(R (R Z5035 u109 109) u127 127),Z700,Z700⟩,⟨Z1779,(R Z5970 u16 16),Z1779,Z1779⟩,⟨Z2729,Z7153,Z2729,Z2729⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4523 u102 102) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z5258 u102 102),Z986,Z986⟩,⟨(R u7 Z1995 7),Z6586,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3206 126),(R (R Z7450 u16 16) u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4749 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1205 u56 56),(R Z5652 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2247 48),(R (R Z6791 u16 16) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3506,Z7629,Z3506,Z3506⟩⟩,⟨⟨Z473,(R (R Z4893 u76 76) u127 127),Z473,Z473⟩,⟨Z1646,(R (R Z5760 u107 107) u127 127),Z1646,Z1646⟩,⟨Z2576,Z6898,Z2576,Z2576⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5072 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z6058,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z7223,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4571,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R Z5283 u107 107),Z1086,Z1086⟩,⟨(R u48 Z2041 48),(R Z6682 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3326,(R (R Z7481 u16 16) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4776 u76 76) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1372 91),(R Z5674 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6822,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3566,(R Z7693 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z550,(R Z4933 u117 117),Z550,Z550⟩,⟨(R u65 Z1701 65),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩,⟨Z3783,(R Z7832 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5134 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6155,Z1837,Z1837⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7272,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z159,(R (R Z4635 u109 109) u117 117),Z159,Z159⟩,⟨Z1121,Z5596,Z1121,Z1121⟩,⟨(R (R Z2157 u46 46) u58 58),Z6741,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3382,(R (R Z7529 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R Z4843 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1475 93),(R (R Z5708 u102 102) u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u48 Z2407 48),Z6859,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3633,(R Z7742 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z652,(R Z5010 u102 102),Z652,Z652⟩,⟨Z1738,(R Z5830 u109 109),Z1738,Z1738⟩,⟨(R Z2664 u116 116),(R (R Z7072 u16 16) u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3824⟩,⟨⟨(R u26 Z879 26),(R Z5155 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1867 u116 116),(R Z6338 u16 16),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2956 121),(R Z7292 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4466 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1945 u46 46),Z6510,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7408 u16 16),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5624 u107 107) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6774,Z2207,Z2207⟩,⟨Z3449,(R Z7594 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1584 91),(R (R Z5742 u102 102) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2512 57),(R Z6886 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z7765 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z704,(R Z5050 u127 127),Z704,Z704⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨Z2744,(R (R Z7192 u16 16) u28 28),Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4539 u102 102) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5263 u102 102),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6610,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7463 u16 16),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4756 u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),(R Z5657 u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2251,Z6799,Z2251,Z2251⟩,⟨Z3517,Z7639,Z3517,Z3517⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4904 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1656 u128 128),(R (R Z5767 u109 109) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2585 u58 58),Z6911,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3756,Z7818,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5118 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,Z6078,Z1824,Z1824⟩,⟨(R Z2848 u56 56),Z7233,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4590 u107 107) u109 109),Z88,Z88⟩,⟨Z1095,(R (R Z5288 u109 109) u117 117),Z1095,Z1095⟩,⟨(R u120 Z2075 120),Z6713,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3351,(R (R Z7486 u16 16) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4827 u76 76) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1376 91),(R (R Z5679 u107 107) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6832,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3609,Z7714,Z3609,Z3609⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4983 u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1713,(R (R Z5803 u107 107) u117 117),Z1713,Z1713⟩,⟨Z2637,Z7018,Z2637,Z2637⟩,⟨Z3789,Z7836,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1842,Z6202,Z1842,Z1842⟩,⟨(R u57 Z2941 57),(R Z7276 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨Z164,(R Z4644 u109 109),Z164,Z164⟩,⟨Z1126,(R Z5602 u102 102),Z1126,Z1126⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6746 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,Z7557,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4848 u76 76) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5713 u102 102) u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2413,Z6865,Z2413,Z2413⟩,⟨Z3645,(R Z7748 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5015,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1752,(R (R Z5837 u109 109) u127 127),Z1752,Z1752⟩,⟨Z2674,(R Z7079 u16 16),Z2674,Z2674⟩,Z3854⟩,⟨⟨Z887,(R (R Z5160 u84 84) u107 107),Z887,Z887⟩,⟨Z1879,Z6378,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7301 u16 16),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5167 u84 84) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6418,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7358 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4675,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5608 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6756,Z2173,Z2173⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4854 u76 76) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5720 u102 102) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6871,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3656,(R Z7753 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z687,(R (R Z5021 u107 107) u109 109),Z687,Z687⟩,⟨(R Z1760 u102 102),(R Z5862 u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2682,Z7113,Z2682,Z2682⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4482 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5243 u117 117),Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z6542 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7421 u16 16) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z268,(R Z4734 u76 76),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5631 u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2214,(R Z6782 u16 16),Z2214,Z2214⟩,⟨Z3458,(R Z7616 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,Z7787,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5062 u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z6014,Z1797,Z1797⟩,⟨(R u62 Z2781 62),Z7208,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4549 u102 102) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),Z5271,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),Z6634,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3235 u64 64),(R Z7471 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4763 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5664 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z6807,Z2256,Z2256⟩,⟨Z3534,Z7669,Z3534,Z3534⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4913 u84 84) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),Z5781,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R Z6940 u16 16),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3763,Z7823,Z3763,Z3763⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5126 u84 84) u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1829,Z6102,Z1829,Z1829⟩,⟨(R u120 Z2908 120),Z7244,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5302 u127 127),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z6726,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3359,Z7500,Z3359,Z3359⟩⟩,⟨⟨Z334,(R (R Z4834 u76 76) u117 117),Z334,Z334⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5696,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2319 u46 46),(R Z6843 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3615,(R Z7725 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z623 u29 29),Z5000,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1724,(R (R Z5810 u107 107) u127 127),Z1724,Z1724⟩,⟨Z2657,Z7048,Z2657,Z2657⟩,⟨Z3803,(R Z7846 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5146 u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R Z6306 u16 16),Z1851,Z1851⟩,⟨(R u57 Z2946 57),(R Z7281 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨Z1927,(R Z6442 u116 116),Z1927,Z1927⟩,⟨(R u121 Z3046 121),Z7377,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z194,(R Z4694 u117 117),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5615,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6760,Z2185,Z2185⟩,⟨Z3433,(R Z7586 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4859 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R (R Z5726 u102 102) u109 109),Z1553,Z1553⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6876 u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3665,(R Z7758 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z692,(R Z5030 u109 109),Z692,Z692⟩,⟨(R Z1764 u102 102),(R (R Z5871 u117 117) u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2690,Z7146,Z2690,Z2690⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z5252,Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z6558 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z7446 u16 16) u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4743 u76 76) u109 109),Z290,Z290⟩,⟨Z1193,(R Z5646 u127 127),Z1193,Z1193⟩,⟨Z2244,(R Z6788 u16 16),Z2244,Z2244⟩,⟨Z3501,(R Z7625 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u26 Z457 26),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1637,(R Z5756 u107 107),Z1637,Z1637⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3716,(R Z7801 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z736 71),(R Z5068 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1816 u107 107),Z6038,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2795 u56 56),Z7216,(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4559 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5277 u107 107) u109 109),Z1077,Z1077⟩,⟨Z2024,Z6654,Z2024,Z2024⟩,⟨Z3321,(R Z7475 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R Z4772 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5670,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2261 48),Z6815,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3550,Z7678,Z3550,Z3550⟩⟩,⟨⟨(R u91 Z531 91),(R Z4926 u102 102),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1695 65),(R Z5788 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6961 u28 28),Z2613,Z2613⟩,⟨Z3778,(R Z7828 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5130 u84 84) u109 109),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1834,Z6126,Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z7255 u28 28) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4619 u107 107) u127 127),Z141,Z141⟩,⟨Z1113,(R Z5589 u107 107),Z1113,Z1113⟩,⟨(R (R Z2131 u107 107) u109 109),Z6736,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3376,(R Z7520 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R Z4839 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5703 u117 117),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2401,Z6856,Z2401,Z2401⟩,⟨Z3619,Z7729,Z3619,Z3619⟩⟩,⟨⟨(R u93 Z631 93),(R Z5006 u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1732,(R (R Z5824 u109 109) u117 117),Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R Z7068 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3818⟩,⟨⟨(R u26 Z873 26),(R Z5151 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1859,(R Z6326 u16 16),Z1859,Z1859⟩,⟨(R u121 Z2951 121),Z7286,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4436 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨Z1934,(R Z6486 u116 116),Z1934,Z1934⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7398 u16 16),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5620 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z6764 u16 16),Z2194,Z2194⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4864 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6883 u116 116),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3675,(R Z7762 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z701,Z5042,Z701,Z701⟩,⟨Z1782,(R Z5971 u16 16),Z1782,Z1782⟩,⟨Z2735,Z7155,Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4531 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5259 u102 102) u107 107),Z989,Z989⟩,⟨(R u7 Z1996 7),Z6590,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4750 u76 76) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1206 u56 56),(R Z5653 u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2248 48),Z6793,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3508,(R Z7630 u116 116),Z3508,Z3508⟩⟩,⟨⟨Z484,(R (R Z4899 u76 76) u117 117),Z484,Z484⟩,⟨Z1649,(R Z5762 u109 109),Z1649,Z1649⟩,⟨(R Z2581 u58 58),(R Z6899 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3737,(R Z7810 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z745 71),(R Z5115 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,(R Z6062 u28 28),Z1821,Z1821⟩,⟨Z2825,Z7226,Z2825,Z2825⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4575 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5284 u107 107) u127 127),Z1088,Z1088⟩,⟨(R u48 Z2045 48),Z6690,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3328,(R Z7483 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),(R Z4778 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1373 91),(R Z5675 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6823,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3568,(R (R Z7695 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z555,Z4935,Z555,Z555⟩,⟨(R u65 Z1703 65),(R (R Z5794 u107 107) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z6997 u28 28),Z2632,Z2632⟩,⟨Z3784,Z7833,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z6162 u116 116),Z1838,Z1838⟩,⟨(R u57 Z2938 57),Z7273,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨Z161,(R Z4641 u109 109),Z161,Z161⟩,⟨Z1123,(R Z5598 u102 102),Z1123,Z1123⟩,⟨(R (R Z2159 u46 46) u58 58),Z6742,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z362 71),(R Z4844 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1487 93),(R (R Z5709 u102 102) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u48 Z2408 48),Z6860,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3635,(R Z7743 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z657,(R (R Z5011 u102 102) u127 127),Z657,Z657⟩,⟨Z1740,(R (R Z5831 u109 109) u127 127),Z1740,Z1740⟩,⟨Z2668,(R Z7075 u16 16),Z2668,Z2668⟩,Z3825⟩,⟨⟨(R u26 Z882 26),(R (R Z5156 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1868 u116 116),(R (R Z6342 u16 16) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2961 121),(R Z7293 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4146 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4470 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R (R Z5192 u84 84) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1948 u46 46),Z6518,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3107,(R (R Z7409 u16 16) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5626 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,Z6776,Z2209,Z2209⟩,⟨Z3451,(R (R Z7595 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4870 u76 76) u107 107),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1585 91),(R (R Z5743 u102 102) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2516 57),Z6887,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3691,(R (R Z7768 u28 28) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨Z1790,(R Z5990 u28 28),Z1790,Z1790⟩,⟨Z2745,(R Z7195 u16 16),Z2745,Z2745⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4540 u102 102) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R (R Z5264 u102 102) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),Z6614,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R Z7465 u16 16),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),(R Z5658 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2252,Z6801,Z2252,Z2252⟩,⟨Z3519,(R Z7647 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4908 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1658 u128 128),Z5774,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2586 u58 58),Z6913,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3758,Z7819,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5119 u84 84) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z6082,Z1825,Z1825⟩,⟨(R Z2850 u56 56),Z7234,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5290 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6714,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3352,Z7490,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),(R Z4828 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1377 91),(R Z5685 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6834,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3610,(R Z7716 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4989,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1714,(R Z5805 u107 107),Z1714,Z1714⟩,⟨Z2651,Z7021,Z2651,Z2651⟩,⟨Z3795,Z7837,Z3795,Z3795⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5140 u84 84) u102 102) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,Z6214,Z1845,Z1845⟩,⟨(R u57 Z2942 57),Z7277,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨Z165,(R (R Z4645 u109 109) u127 127),Z165,Z165⟩,⟨Z1127,(R Z5603 u102 102),Z1127,Z1127⟩,⟨Z2163,Z6748,Z2163,Z2163⟩,⟨Z3390,(R Z7559 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4849 u76 76) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z5715 u102 102),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2415,Z6866,Z2415,Z2415⟩,⟨Z3647,(R Z7749 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨Z2675,(R (R Z7080 u16 16) u116 116),Z2675,Z2675⟩,Z3858⟩,⟨⟨Z897,(R (R (R Z5161 u84 84) u107 107) u117 117),Z897,Z897⟩,⟨Z1893,Z6386,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7303 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4181 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27075 ok27075)
