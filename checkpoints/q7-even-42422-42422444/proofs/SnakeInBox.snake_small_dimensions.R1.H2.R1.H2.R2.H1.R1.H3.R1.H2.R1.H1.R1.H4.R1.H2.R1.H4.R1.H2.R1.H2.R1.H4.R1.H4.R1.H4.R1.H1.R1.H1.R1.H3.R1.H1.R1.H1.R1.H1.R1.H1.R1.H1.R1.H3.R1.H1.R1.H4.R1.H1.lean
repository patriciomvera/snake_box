import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s19579 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412634137495366893632) (lf 155653) (lf 155653)) (node (lf 26391299260428) (lf 738667311682322444) (lf 26391299260428) (lf 26391299260428)) (lf 119311307530389) (lf 3178821)) (node (node (lf 1695903) (lf 8855446078252865290324) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 104465953521726) (lf 12148170915) (lf 12148170915)) (lf 57731139264581) (lf 119860995244116)) (node (node (lf 119859250954386) (lf 1130525561388253192) (lf 119859250954386) (lf 119859250954386)) (lf 869299194036617376) (lf 140203773452495) (lf 7527082324569524437036)) (node (node (lf 1351717) (lf 1130534359494672422) (lf 1351717) (lf 1351717)) (lf 42336231399437) (lf 2056411) (lf 8412634130898297126964))) (node (node (node (lf 2483101701) (lf 8486484164185122619456) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 972878684514615316) (lf 7449485359) (lf 7449485359)) (lf 16711950553) (lf 3228009)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (node (lf 64875347197990) (lf 7969903271426765963326) (lf 64875347197990) (lf 64875347197990)) (lf 4353927054535982596134) (lf 125359358771296)) (node (node (lf 4228112407) (lf 1130496974890811412) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 974947) (lf 8265060173910305767468)) (node (node (lf 12148056197) (lf 138001461477438) (lf 12148056197) (lf 12148056197)) (lf 6375989319) (lf 3162371) (lf 126455917625396))) (node (node (node (lf 1122313) (lf 9150539935839179931724) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 765702103586127908) (lf 16040583343) (lf 16040583343)) (lf 123710025195727) (lf 98967589650476)) (node (node (lf 46732801187861) (lf 8855446081551400173658) (lf 46732801187861) (lf 46732801187861)) (lf 4362592315) (lf 1621357445551800420) (lf 8855211860285916020764)) (node (node (lf 53330676293661) (lf 1130512368188047382) (lf 53330676293661) (lf 53330676293661)) (lf 179225630400578) (lf 2056371) (lf 136350985551916)) (node (node (lf 12416589991) (lf 138002266128458) (lf 12416589991) (lf 12416589991)) (lf 1974479) (lf 3244301) (lf 9371981916323250487348))) (node (node (node (lf 112711552966797) (lf 9150621000632472748108) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 792726999885283370) (lf 11879686289) (lf 11879686289)) (lf 15101321433) (lf 116560715481146)) (node (node (lf 10604437650) (lf 9372063007504822370404) (lf 10604437650) (lf 10604437650)) (lf 1144019871287689374) (lf 1957999) (lf 9371864809538799108124)) (node (node (lf 8265006124671624773776) (lf 1130500274499485732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14564237449) (lf 17114800375) (lf 9372062976718496792620)) (node (node (lf 102816082665643) (lf 5903624713299868942348) (lf 102816082665643) (lf 102816082665643)) (lf 6107586579) (lf 3178789) (lf 139650460008506)))) (node (node (node (node (lf 548899) (lf 8412670166292385923136) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 972878683977744396) (lf 130303739125901) (lf 130303739125901)) (lf 9002984002601856041108) (lf 3162439)) (node (node (lf 1140957193) (lf 9150611997831264501844) (lf 1140957193) (lf 1140957193)) (node (lf 837768498751226002) (lf 1071965575314260038) (lf 837768498751226002) (lf 837768498751226002)) (lf 57181383442468) (lf 136353669906516)) (node (node (lf 2147721236) (lf 1130485979237498892) (lf 2147721236) (lf 2147721236)) (lf 5033730115) (lf 1080995317645164718) (lf 8412526040109193527340)) (node (node (lf 55528357404677) (lf 1130512369530224682) (lf 55528357404677) (lf 55528357404677)) (lf 5167939596) (lf 16779215084) (lf 9371864822732938641460))) (node (node (node (lf 4630618117) (lf 8486511185782886891584) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 828753600967917590) (lf 4228243495) (lf 4228243495)) (lf 51683154083914) (lf 3285391)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 8781650082664010203198) (lf 16711622837) (lf 16711622837)) (lf 131407143297191) (lf 136354743648356)) (node (node (lf 10805829783) (lf 1130507970007253012) (lf 10805829783) (lf 10805829783)) (lf 13758931139) (lf 811059) (lf 9371864818334892130348)) (node (node (lf 125905692565637) (lf 138003608961118) (lf 125905692565637) (lf 125905692565637)) (lf 1695943) (lf 3285391) (lf 8265123228703135580212))) (node (node (node (lf 17716813828) (lf 136353133035596) (lf 17716813828) (lf 17716813828)) (node (lf 62125695672337) (lf 7231979450987862016036) (lf 62125695672337) (lf 62125695672337)) (lf 140202699612367) (lf 1409068)) (node (node (lf 117110136283283) (lf 9150612001129799385178) (lf 117110136283283) (lf 117110136283283)) (lf 69823350956063) (lf 6644391979) (lf 98966515908636)) (node (node (lf 87046201075363972919820304) (lf 1130534358420930582) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 13893165251) (lf 9224480056518695862450) (lf 9371927868729675431980)) (node (node (lf 11879620745) (lf 5460866824533992112136) (lf 11879620745) (lf 11879620745)) (lf 1679505) (lf 3244303) (lf 8412580091001303466042))) (node (node (node (lf 918828892453732493) (lf 119860995244116) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833297) (lf 7231979454286396899370) (lf 132503030833297) (lf 132503030833297)) (lf 123709958062240) (lf 1572928)) (node (node (lf 10671595667) (lf 9372063014101892137072) (lf 10671595667) (lf 10671595667)) (lf 1581121) (lf 69826572574823) (lf 9150539909450900865052)) (node (node (lf 2885984291) (lf 1130514568150859812) (lf 2885984291) (lf 2885984291)) (lf 5302231115) (lf 2039929) (lf 8855274923874838855732)) (node (node (lf 95669055742114) (lf 6493920523659648335884) (lf 95669055742114) (lf 95669055742114)) (lf 14698569923) (lf 3227943) (lf 8855464078357723643962)))) (node (node (node (node (lf 1597573) (lf 119859653066816) (lf 1597573) (lf 1597573)) (node (lf 1062946280693907620) (lf 828750302298767380) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769429) (lf 3293511)) (node (node (lf 3288473609) (lf 9372026969911710318676) (lf 3288473609) (lf 3288473609)) (node (lf 29140413874196) (lf 130854232637544) (lf 29140413874196) (lf 29140413874196)) (lf 1099004218327990436) (lf 1867876)) (node (node (lf 10805813389) (lf 1130500272888872972) (lf 10805813389) (lf 10805813389)) (lf 14161584323) (lf 1974385) (lf 7084387488397454164012)) (node (node (lf 12148056227) (lf 1130534359763107882) (lf 12148056227) (lf 12148056227)) (lf 15906480325) (lf 69826908110910) (lf 8412670159695316156468))) (node (node (node (lf 10000343173) (lf 9371981922920320254016) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 855766399552307222) (lf 11879702695) (lf 11879702695)) (lf 14967070931) (lf 94568469331996)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 1071978764487688286) (lf 34638576115755) (lf 34638576115755)) (lf 1071983720075411622) (lf 139654083887216)) (node (node (lf 1564831) (lf 1130534358286712852) (lf 1564831) (lf 1564831)) (lf 125907840311491) (lf 2056437) (lf 8412670155297269645356)) (node (node (lf 1324114368627269666) (lf 1130525565012131902) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 14966972619) (lf 3178761) (lf 8412724202890844700724))) (node (node (node (lf 1155085) (lf 8412724216084984234060) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678096) (lf 855785095410728998) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 9371954918371161129118) (lf 136350985551916)) (node (node (lf 117110136283269) (lf 9372026973210245202010) (lf 117110136283269) (lf 117110136283269)) (lf 106115691405471) (lf 6577274922) (lf 8855274910680699322396)) (node (node (lf 123708011454623) (lf 1130500274231050272) (lf 123708011454623) (lf 123708011454623)) (lf 1630405) (lf 2007221) (lf 8855464070661142249516)) (node (node (lf 96768164659336) (lf 6493974564656153624584) (lf 96768164659336) (lf 96768164659336)) (lf 1843345) (lf 3162391) (lf 8486421110491804434490))) (node (node (node (lf 647185) (lf 136353669906516) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 8781505956480817807402) (lf 132504104607889) (lf 132504104607889)) (lf 843875) (lf 139650862661696)) (node (node (lf 14698127507) (lf 1130491476527284232) (lf 14698127507) (lf 14698127507)) (lf 4362469408) (lf 69826438291535) (lf 131951865233436)) (node (node (lf 12013838499) (lf 1130500274633703462) (lf 12013838499) (lf 12013838499)) (lf 120410416455883) (lf 8121139288) (lf 105565196386356)) (node (node (lf 1417261) (lf 7305577262904345001996) (lf 1417261) (lf 1417261)) (lf 48933972369429) (lf 3162411) (lf 9150620990736868098106)))) (node (node (node (node (lf 106663500726404) (lf 136352327729216) (lf 106663500726404) (lf 106663500726404)) (node (lf 1433647) (lf 828759098391920660) (lf 1433647) (lf 1433647)) (lf 189124053827673) (lf 3277145)) (node (node (lf 11879456909) (lf 126458467762266) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 7453376422963449479230) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 61029942616103) (lf 2080894)) (node (node (lf 1302559) (lf 1130534357749841932) (lf 1302559) (lf 1302559)) (lf 15235342531) (lf 16175194349) (lf 8043645201829859950636)) (node (node (lf 125906229436579) (lf 1130514568956166192) (lf 125906229436579) (lf 125906229436579)) (lf 1695823) (lf 1148555360443678942) (lf 9371900851529957670964))) (node (node (node (lf 13221601413) (lf 8265096220299510841420) (lf 13221601413) (lf 13221601413)) (node (lf 12819226795) (lf 7969849211738563002400) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 1277980)) (node (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (lf 12819325107) (lf 62129454243941) (lf 7822194192156302082076)) (node (node (lf 14966841503) (lf 1130496975025029142) (lf 14966841503) (lf 14966841503)) (lf 14295801989) (lf 2023635) (lf 9371900847131911159852)) (node (node (lf 126455515504802) (lf 1130525565549002822) (lf 126455515504802) (lf 126455515504802)) (lf 16040845519) (lf 3293449) (lf 8855464075059188760628))) (node (node (node (lf 9887797112474236461060) (lf 8855464088253328293964) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12953460911) (lf 972878685722574886) (lf 12953460911) (lf 12953460911)) (lf 53332690018337) (lf 125356405981236)) (node (node (lf 954862087049461892) (lf 9372063005305799114848) (lf 954862087049461892) (lf 954862087049461892)) (lf 140200551866543) (lf 15906676941) (lf 112160655638556)) (node (node (lf 123708011454609) (lf 1130514567882424352) (lf 123708011454609) (lf 123708011454609)) (lf 1630345) (lf 991351) (lf 9150620983040286703660)) (node (node (lf 1400875) (lf 999900281473581064) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3178785) (lf 9371900854828492554298))) (node (node (node (lf 1302673) (lf 8486484175180238897236) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1071957878195994672) (lf 3959857203) (lf 3959857203)) (lf 15504007363) (lf 123158993305676)) (node (node (lf 14698373267) (lf 138001058430984) (lf 14698373267) (lf 14698373267)) (lf 106115288670369) (lf 132507192058063) (lf 8486529180390187106332)) (node (node (lf 15235080355) (lf 1130512369261789222) (lf 15235080355) (lf 15235080355)) (lf 113263389532354) (lf 136905708437688) (lf 9150449850652492824628)) (node (node (lf 26941055082509) (lf 8781316788803793485836) (lf 26941055082509) (lf 26941055082509)) (lf 48384216547348) (lf 3244337) (lf 7822338327135587500096))))) (node (node (node (node (node (lf 286725) (lf 9150503900445091135552) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 828753600296828940) (lf 97318390292645) (lf 97318390292645)) (lf 119311307415701) (lf 3195205)) (node (node (lf 1695919) (lf 9371954912317672259668) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 1071961177267748926) (lf 12148170899) (lf 12148170899)) (lf 57731139264549) (lf 123159530176596)) (node (node (lf 119859250970770) (lf 1130534357481406472) (lf 119859250970770) (lf 119859250970770)) (lf 106115221553312) (lf 140203773452463) (lf 7822230229749414133804)) (node (node (lf 29140078338083) (lf 1130500274902138922) (lf 29140078338083) (lf 29140078338083)) (lf 5167988804) (lf 2056379) (lf 8486421107193269551156))) (node (node (node (lf 4630585349) (lf 8855419045659984740416) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 999900282278887444) (lf 3154468903) (lf 3154468903)) (lf 136354476007636) (lf 3309929)) (node (node (lf 1319057) (lf 126458870415456) (lf 1319057) (lf 1319057)) (node (lf 64875347197974) (lf 972881980096708670) (lf 64875347197974) (lf 64875347197974)) (lf 131407143526567) (lf 139653010145376)) (node (node (lf 6375596055) (lf 134702523645972) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 974931) (lf 8412634126500250615852)) (node (node (lf 15369412773) (lf 138001998348358) (lf 15369412773) (lf 15369412773)) (lf 7449731143) (lf 3187075) (lf 131953475846196))) (node (node (node (lf 145136608681988) (lf 9371900864724097204300) (lf 145136608681988) (lf 145136608681988)) (node (lf 8781505959783715651750) (lf 792723701350400036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140202833862875) (lf 105564659515436)) (node (node (lf 10182981046450943836164) (lf 9371954915616207143002) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 69823350956091) (lf 1621361843598311524) (lf 9150359765465805717532)) (node (node (lf 53330676293649) (lf 1130514567211335702) (lf 53330676293649) (lf 53330676293649)) (lf 1468229558850871362) (lf 1859795) (lf 139649520484396)) (node (node (lf 11879637129) (lf 1130534361910591562) (lf 11879637129) (lf 11879637129)) (lf 16175079631) (lf 3260685) (lf 9372026952319524274228))) (node (node (node (lf 774704907479523460) (lf 9371981929517390020684) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686381) (lf 972878685991010346) (lf 16174686381) (lf 16174686381)) (lf 123710025179297) (lf 1523770)) (node (node (lf 10604437650) (lf 9150666050922397696102) (lf 10604437650) (lf 10604437650)) (lf 9371810785588751483038) (lf 7584211047) (lf 116558702215196)) (node (node (lf 1008911880453079184) (lf 138001058660388) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1777801) (lf 16712130791) (lf 7822257255745224917044)) (node (node (lf 102815948431523) (lf 6051198665889813790732) (lf 102815948431523) (lf 102815948431523)) (lf 14698586323) (lf 3195173) (lf 9371927876426256826426)))) (node (node (node (node (lf 1161964990027153412) (lf 8486457142587358347328) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390243469) (lf 1071957875780075532) (lf 97318390243469) (lf 97318390243469)) (lf 1098995421161226388) (lf 3211591)) (node (node (lf 2214731789) (lf 9150621005030519259220) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 999917876880851032) (lf 1482805) (lf 1482805)) (lf 55531914428452) (lf 139652204838996)) (node (node (lf 2147721228) (lf 1130493675819008012) (lf 2147721228) (lf 2147721228)) (lf 5033746499) (lf 1144046262788145326) (lf 8486313016404165951532)) (node (node (lf 10773132750418740527108) (lf 1130514568553513002) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13758980293) (lf 69826975096895) (lf 116560312827956))) (node (node (node (lf 2483200005) (lf 9150593972437638709312) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 972878684648833046) (lf 7449468967) (lf 7449468967)) (lf 6308978770) (lf 3252619)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 1071961172301643838) (lf 16711688377) (lf 16711688377)) (lf 135805189808295) (lf 139653278580836)) (node (node (lf 12819112095) (lf 1130514567077117972) (lf 12819112095) (lf 12819112095)) (lf 14295802051) (lf 679987) (lf 116559775957036)) (node (node (lf 125906229436549) (lf 138004682702958) (lf 125906229436549) (lf 125906229436549)) (lf 1827023) (lf 3293443) (lf 8486484157588052852788))) (node (node (node (lf 17716871177) (lf 139651667968076) (lf 17716871177) (lf 17716871177)) (node (lf 62126769446929) (lf 7969849213937586257956) (lf 62126769446929) (lf 62126769446929)) (lf 1144037465621479630) (lf 119858310889516)) (node (node (lf 99516339626117) (lf 9371972930014716657754) (lf 99516339626117) (lf 99516339626117)) (lf 8523341883) (lf 7382777930) (lf 8412526031313100505116)) (node (node (lf 10625756967207516225552) (lf 1130493677161185312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15503777987) (lf 2040053) (lf 8412724198492798189612)) (node (node (lf 12416491657) (lf 5903588682303826657288) (lf 12416491657) (lf 12416491657)) (lf 16175079629) (lf 3260687) (lf 8486367067296275890234))) (node (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460881) (lf 7305766430581369323562) (lf 12953460881) (lf 12953460881)) (lf 1859683) (lf 119859653066816)) (node (node (lf 12550660253) (lf 1130480481410842632) (lf 12550660253) (lf 12550660253)) (lf 35738356162593) (lf 8523735143) (lf 9371900838335818137628)) (node (node (lf 2886000675) (lf 1130525563267301412) (lf 2886000675) (lf 2886000675)) (lf 6107537483) (lf 66528440295513) (lf 9150422829054728552500)) (node (node (lf 102266259734699) (lf 828743704692031500) (lf 102266259734699) (lf 102266259734699)) (lf 14698569875) (lf 3260711) (lf 9150611983537613340730)))) (node (node (node (node (lf 1335443) (lf 123158187999296) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 7969714097152671875092) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1549304248956297300) (lf 3342663)) (node (node (lf 3288604689) (lf 9372062998708729348180) (lf 3288604689) (lf 3288604689)) (node (lf 3557064724) (lf 7969876249829001691198) (lf 3557064724) (lf 3557064724)) (lf 1099008066820014244) (lf 1884262)) (node (node (lf 10537312397) (lf 138001058463756) (lf 10537312397) (lf 10537312397)) (lf 15235326147) (lf 62129856913457) (lf 102266124582956)) (node (node (lf 15369281699) (lf 138001058758704) (lf 15369281699) (lf 15369281699)) (lf 13758931085) (lf 69826907979838) (lf 8486457135990288580660))) (node (node (node (lf 13221568645) (lf 9372062987713613070400) (lf 13221568645) (lf 13221568645)) (node (lf 12819243183) (lf 828753601639006240) (lf 12819243183) (lf 12819243183)) (lf 14967070923) (lf 98966515908636)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 34088820293674) (lf 1108012517094375590) (lf 139654620758136)) (node (node (lf 1826975) (lf 1130491477466808342) (lf 1826975) (lf 1826975)) (lf 14295867589) (lf 2007267) (lf 8486457131592242069548)) (node (node (lf 11745419427) (lf 138001460822078) (lf 11745419427) (lf 11745419427)) (lf 16040714443) (lf 3211529) (lf 8486511179185817124916))) (node (node (node (lf 42333143932933) (lf 9150593979034708475980) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702701) (lf 882806693175001126) (lf 11879702701) (lf 11879702701)) (lf 1144037465621381278) (lf 112162266251316)) (node (node (lf 810733704834072708) (lf 9372063002007264231514) (lf 810733704834072708) (lf 810733704834072708)) (lf 140200686117051) (lf 16175177957) (lf 9371783744745506291740)) (node (node (lf 106113677893777) (lf 138001058627616) (lf 106113677893777) (lf 106113677893777)) (lf 14564253893) (lf 2023543) (lf 9150611975841031946284)) (node (node (lf 101166211170440) (lf 828753600028393480) (lf 101166211170440) (lf 101166211170440)) (lf 1974417) (lf 3227927) (lf 8412670162993851039802))) (node (node (node (lf 647199) (lf 139652204838996) (lf 647199) (lf 647199)) (node (lf 8855301943827497320592) (lf 855785096081817648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15504023779) (lf 116561923440716)) (node (node (lf 14698373277) (lf 1130494775062216712) (lf 14698373277) (lf 14698373277)) (lf 106115691389105) (lf 69826438291503) (lf 136349911810076)) (node (node (lf 15235063971) (lf 134702523793446) (lf 15235063971) (lf 15235063971)) (lf 120410282221763) (lf 8121024600) (lf 8043645206227906461748)) (node (node (lf 26941055131685) (lf 7453151215494289850380) (lf 26941055131685) (lf 26941055131685)) (lf 46734814781461) (lf 3244331) (lf 9371981919621785370682)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 7969786154746709934100) (lf 3288719403) (lf 3288719403)) (lf 15101272277) (lf 3342681)) (node (node (lf 1187981) (lf 131956025983066) (lf 1187981) (lf 1187981)) (node (lf 1098977826827436180) (lf 7969885257028256448574) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 65427989127239) (lf 125358956118106)) (node (node (lf 2214846487) (lf 1130485979774369812) (lf 2214846487) (lf 2214846487)) (lf 14161633475) (lf 16175194289) (lf 8265006130714777223212)) (node (node (lf 12148121765) (lf 1130525564072607792) (lf 12148121765) (lf 12148121765)) (lf 5302214727) (lf 1148555360443678910) (lf 119858847760436))) (node (node (node (lf 11074183301) (lf 8412670172889455689804) (lf 11074183301) (lf 11074183301)) (node (lf 16040452267) (lf 855771897110446112) (lf 16040452267) (lf 16040452267)) (lf 69825498701915) (lf 125354795368476)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 12819325099) (lf 66527500755045) (lf 94568469331996)) (node (node (lf 1318945) (lf 1130500273559961622) (lf 1318945) (lf 1318945)) (lf 15369543813) (lf 2023603) (lf 123156845821996)) (node (node (lf 11879637157) (lf 138001997692998) (lf 11879637157) (lf 11879637157)) (lf 1695949) (lf 3326217) (lf 9150611980239078457396))) (node (node (node (lf 9887797121270329483268) (lf 9150611993433217990732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 999900283486847014) (lf 16174686383) (lf 16174686383)) (lf 6510329944) (lf 126455917625396)) (node (node (lf 7822230220957683957892) (lf 9150621013826612281444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 140200551866527) (lf 15906676909) (lf 8412634117704157593628)) (node (node (lf 864779649745649808) (lf 1130525562998865952) (lf 864779649745649808) (lf 864779649745649808)) (lf 14564253833) (lf 8523800679) (lf 9371981911925203976236)) (node (node (lf 3154485291) (lf 8191210127429340741640) (lf 3154485291) (lf 3154485291)) (lf 6107603027) (lf 3211553) (lf 125356808634426))) (node (node (node (lf 1433745) (lf 8855419056655101018196) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 8191327243009885143088) (lf 3557187603) (lf 3557187603)) (lf 15504007331) (lf 125358016593996)) (node (node (lf 102265185861778) (lf 1130507969201946632) (lf 102265185861778) (lf 102265185861778)) (lf 106115624272048) (lf 132507192058031) (lf 8855464061865049227292)) (node (node (lf 12013887651) (lf 1130514568285077542) (lf 12013887651) (lf 12013887651)) (lf 119860593524939) (lf 1121531563521802424) (lf 7822338320538517733428)) (node (node (lf 26391299309604) (lf 6493929530858903093260) (lf 26391299309604) (lf 26391299309604)) (lf 46734747664404) (lf 3260721) (lf 112163071557696))))) (node (node (node (node (node (lf 548869) (lf 116561118134336) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 765688909446594572) (lf 97318390292621) (lf 97318390292621)) (lf 1098997070630109380) (lf 3227973)) (node (node (lf 113261375897744) (lf 8486529211176512684116) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550824099) (lf 972886383511928902) (lf 12550824099) (lf 12550824099)) (lf 57731139018789) (lf 125358553464916)) (node (node (lf 1286173) (lf 1103463281961631756) (lf 1286173) (lf 1286173)) (lf 1597507) (lf 1144046262788341966) (lf 98967589650476)) (node (node (lf 29140078338053) (lf 138001058709546) (lf 29140078338053) (lf 29140078338053)) (lf 5167988748) (lf 2056429) (lf 8855355988668131672116))) (node (node (node (lf 1409392645) (lf 9150566950839874437184) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 101165002719252) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3342697)) (node (node (lf 1450129) (lf 131956428636256) (lf 1450129) (lf 1450129)) (node (lf 12953526453) (lf 8781623061066245931070) (lf 12953526453) (lf 12953526453)) (lf 127008828350631) (lf 126459138850916)) (node (node (lf 6375858207) (lf 138001058529300) (lf 6375858207) (lf 6375858207)) (lf 11953868503918561476612) (lf 974899) (lf 8486421102795223040044)) (node (node (lf 15369281669) (lf 138002266783818) (lf 15369281669) (lf 15369281669)) (lf 7449862223) (lf 3195139) (lf 136351522422836))) (node (node (node (lf 145136608681988) (lf 123158993305676) (lf 145136608681988) (lf 145136608681988)) (node (lf 1450033) (lf 972878685588357156) (lf 1450033) (lf 1450033)) (lf 140202833862863) (lf 112161729380396)) (node (node (lf 99516339626131) (lf 8486529214475047567450) (lf 99516339626131) (lf 99516339626131)) (lf 4362592303) (lf 1621361844068098148) (lf 7527082315773431414812)) (node (node (lf 10625612834976808796176) (lf 1130525562327777302) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 179227241013314) (lf 1859763) (lf 8855419034664868462636)) (node (node (lf 12416508041) (lf 1130525566756962392) (lf 12416508041) (lf 12416508041)) (lf 1843405) (lf 3162383) (lf 105565599039546))) (node (node (node (lf 918820095555379332) (lf 9150666036628746534988) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106114751766673) (lf 101166479114282) (lf 106114751766673) (lf 106114751766673)) (lf 15101321377) (lf 136351925076026)) (node (node (lf 1237138) (lf 9372026979807314968678) (lf 1237138) (lf 1237138)) (lf 1144019871287591070) (lf 8523751535) (lf 8412670146501176623132)) (node (node (lf 1008911880453062800) (lf 1130507971080994852) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 118760544960648) (lf 17114783975) (lf 8412553066105004310580)) (node (node (lf 102816082649251) (lf 6124985642184786214924) (lf 102816082649251) (lf 102816082649251)) (lf 14295916739) (lf 3227941) (lf 8412724206189379584058)))) (node (node (node (node (lf 1204357) (lf 9150539929242110165056) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 7231979437793722482700) (lf 130304007577741) (lf 130304007577741)) (lf 1098997070629994644) (lf 3227975)) (node (node (lf 3288473613) (lf 9371981933915436531796) (lf 3288473613) (lf 3288473613)) (node (lf 3557179428) (lf 118759604682840) (lf 3557179428) (lf 3557179428)) (lf 1099008066820260036) (lf 1785946)) (node (node (lf 1946320908) (lf 1130494775330652172) (lf 1946320908) (lf 1946320908)) (lf 13356277955) (lf 9372026984762097385646) (lf 8855247897879028072492)) (node (node (lf 10773348923200854310916) (lf 1130525563669954602) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15906480331) (lf 69826438225983) (lf 8043735278220454035508))) (node (node (node (lf 4630683653) (lf 9371972915721065496640) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 999900282413105174) (lf 7449600047) (lf 7449600047)) (lf 6308978762) (lf 3187075)) (node (node (lf 10134659219) (lf 131956697071716) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261812) (lf 999917871512141912) (lf 136352328261812) (lf 136352328261812)) (lf 1108016365720846534) (lf 131956831289446)) (node (node (lf 14966595743) (lf 1103503964429336596) (lf 14966595743) (lf 14966595743)) (lf 15369543875) (lf 64877763379250) (lf 8043735273822407524396)) (node (node (lf 8412526040113556504708) (lf 1130512370872401982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1958095) (lf 3318163) (lf 8855419039062914973748))) (node (node (node (lf 1122437) (lf 8486484170782192386124) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681342992) (lf 828755801064947750) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1008928926708908190) (lf 123156845821996)) (node (node (lf 117108525670533) (lf 9371981937213971415130) (lf 117108525670533) (lf 117108525670533)) (lf 8523341871) (lf 7382777898) (lf 8855247889082935050268)) (node (node (lf 106113677910173) (lf 1130494776672829472) (lf 106113677910173) (lf 106113677910173)) (lf 15503843527) (lf 2007269) (lf 9150593961442522431532)) (node (node (lf 12416589961) (lf 828743704423596040) (lf 12416589961) (lf 12416589961)) (lf 15101173905) (lf 3293455) (lf 9150449853951027707962))) (node (node (node (lf 253969) (lf 125358553464916) (lf 253969) (lf 253969)) (node (lf 16174817457) (lf 7969849217236121141290) (lf 16174817457) (lf 16174817457)) (lf 6913040483) (lf 123158187999296)) (node (node (lf 14698143901) (lf 1130484879457419272) (lf 14698143901) (lf 14698143901)) (lf 4362584112) (lf 8523735119) (lf 123155772080156)) (node (node (lf 11208532131) (lf 1130534359360454692) (lf 11208532131) (lf 11208532131)) (lf 5302214723) (lf 66528373178456) (lf 7527136372163099492404)) (node (node (lf 102266125508770) (lf 7010429357724455305228) (lf 102266125508770) (lf 102266125508770)) (lf 981901281160872082) (lf 3309863) (lf 9371972912422530613306)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 828753600833699860) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 189122443157588) (lf 3178841)) (node (node (lf 9731940489) (lf 123159932829786) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 8191237178713918963774) (lf 99517816152213) (lf 99517816152213)) (lf 1892455) (lf 1966192)) (node (node (lf 88521223348365) (lf 1130507969470382092) (lf 88521223348365) (lf 88521223348365)) (lf 13624729795) (lf 7584202856) (lf 9150422824656682041388)) (node (node (lf 99517413499043) (lf 1130507971886301232) (lf 99517413499043) (lf 99517413499043)) (lf 15906480269) (lf 140204310257855) (lf 8855392017465150701620))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 16040468655) (lf 972878685319921696) (lf 16040468655) (lf 16040468655)) (lf 14698569931) (lf 105563585773596)) (node (node (lf 1237139) (lf 136354877866086) (lf 1237139) (lf 1237139)) (lf 4161232946) (lf 1108016365720617126) (lf 6641602571436743295004)) (node (node (lf 12819095703) (lf 1130493676490096662) (lf 12819095703) (lf 12819095703)) (lf 15369609413) (lf 2056439) (lf 8855392013067104190508)) (node (node (lf 15503515811) (lf 1130534361105285182) (lf 15503515811) (lf 15503515811)) (lf 14966972615) (lf 3227913) (lf 8855446060660679245876))) (node (node (node (lf 42334217805837) (lf 9371954907919625748556) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 891813892429758502) (lf 106114751783085) (lf 106114751783085)) (lf 1144036915530023070) (lf 1474612)) (node (node (lf 954848892909928580) (lf 9371981940512506298464) (lf 954848892909928580) (lf 954848892909928580)) (lf 140200686117039) (lf 16175177933) (lf 7822284264148849655836)) (node (node (lf 123705863938193) (lf 1130507970812559392) (lf 123705863938193) (lf 123705863938193)) (lf 13356277897) (lf 8523817079) (lf 9371972904725949218860)) (node (node (lf 101166882275464) (lf 7305703361494888349704) (lf 101166882275464) (lf 101166882275464)) (lf 16175079569) (lf 3277079) (lf 8855392020763685584954))) (node (node (node (lf 647215) (lf 8265123246295321624660) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 972878686393663536) (lf 1466419) (lf 1466419)) (lf 15369789635) (lf 1671244)) (node (node (lf 12550660243) (lf 1130496974085505032) (lf 12550660243) (lf 12550660243)) (lf 106115691389089) (lf 110621361578709332299202606) (lf 139648446742556)) (node (node (lf 11476983971) (lf 138001058676774) (lf 11476983971) (lf 11476983971)) (lf 120410416439491) (lf 136905775325369) (lf 8412580087702768582708)) (node (node (lf 26941055131661) (lf 8191020978444014092300) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 3178801) (lf 9150666026733141884986)))) (node (node (node (node (lf 872488965) (lf 8265123235300205346880) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 882806691967041556) (lf 3288719399) (lf 3288719399)) (lf 136904298930389) (lf 3318163)) (node (node (lf 10805715081) (lf 136354072559706) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296204436) (lf 8191246185913173721150) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 57731273252903) (lf 136354072559706)) (node (node (lf 4228128799) (lf 1103469879568367636) (lf 4228128799) (lf 4228128799)) (lf 15235375299) (lf 16175177905) (lf 9150449846254446313516)) (node (node (lf 11611185285) (lf 138000521297968) (lf 11611185285) (lf 11611185285)) (lf 6375989323) (lf 1148555360443547838) (lf 123157382692916))) (node (node (node (lf 13221666949) (lf 8486457149184428113996) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 999887085186564128) (lf 12819226791) (lf 12819226791)) (lf 69825498701903) (lf 136349911810076)) (node (node (lf 29139004465171) (lf 139654620758136) (lf 29139004465171) (lf 29139004465171)) (lf 1126004372998078634) (lf 66528037642343) (lf 8412490002516081475612)) (node (node (lf 35736342749213) (lf 138001058545686) (lf 35736342749213) (lf 35736342749213)) (lf 125907840311429) (lf 2056419) (lf 125355869110316)) (node (node (lf 12416508069) (lf 1130534361642156102) (lf 12416508069) (lf 12416508069)) (lf 15101190349) (lf 3178765) (lf 9371972909123995729972))) (node (node (node (lf 95118293049477) (lf 9371972922318135263308) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 101166210678822) (lf 132504104607919) (lf 132504104607919)) (lf 6510329888) (lf 136351522422836)) (node (node (lf 954862087519248516) (lf 9371981942711529554020) (lf 954862087519248516) (lf 954862087519248516)) (lf 864796144299262110) (lf 15906480301) (lf 8486421093999130017820)) (node (node (lf 1008894837821505680) (lf 1130534359092019232) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1777861) (lf 1040503) (lf 9150666019036560490540)) (node (node (lf 3959791659) (lf 855758702970912776) (lf 3959791659) (lf 3959791659)) (lf 5704933395) (lf 3244321) (lf 131953878499386))) (node (node (node (lf 1695889) (lf 9371927890719907987540) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 972881985465417790) (lf 483379) (lf 483379)) (lf 1035953273856082082) (lf 136353133035596)) (node (node (lf 119857371906194) (lf 1130512367248523272) (lf 119857371906194) (lf 119857371906194)) (lf 106115624272032) (lf 140203907735759) (lf 9150611967044938924060)) (node (node (lf 15235113123) (lf 1130525563401519142) (lf 15235113123) (lf 15235113123)) (lf 119860593516738) (lf 136905573990584) (lf 112162266251316)) (node (node (lf 26391299309580) (lf 7305631306099873546252) (lf 26391299309580) (lf 26391299309580)) (lf 48384216432660) (lf 3309873) (lf 8043699256020504772672))))) (node (node (node (node (node (lf 548883) (lf 8043735284817523802176) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 792710507210866700) (lf 95119232770189) (lf 95119232770189)) (lf 1098997070630109332) (lf 3342661)) (node (node (lf 1187857) (lf 8855464092651374805076) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 108864000032838) (lf 12550824083) (lf 12550824083)) (lf 57181383442500) (lf 131955623329876)) (node (node (lf 18143888187405) (lf 1130484879725854732) (lf 18143888187405) (lf 18143888187405)) (lf 4765294659) (lf 1144046262788341934) (lf 8043591158634331406380)) (node (node (lf 55528894341157) (lf 1130507971483648042) (lf 55528894341157) (lf 55528894341157)) (lf 42336164282380) (lf 2007277) (lf 9150503893848021368884))) (node (node (node (lf 2483134469) (lf 9371927879724791709760) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 1071957876316946452) (lf 7449468971) (lf 7449468971)) (lf 52232909905995) (lf 3244399)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (node (lf 136902151184565) (lf 999903577860980798) (lf 136902151184565) (lf 136902151184565)) (lf 135805726941351) (lf 131956697071716)) (node (node (lf 1319071) (lf 1103486372243030036) (lf 1319071) (lf 1319071)) (lf 11953940565910645915652) (lf 811091) (lf 9150503889449974857772)) (node (node (lf 99517413499013) (lf 134704671424600) (lf 99517413499013) (lf 99517413499013)) (lf 1695947) (lf 3252619) (lf 139650057355316))) (node (node (node (lf 145136608681988) (lf 125358016593996) (lf 145136608681988) (lf 145136608681988)) (node (lf 62126769446957) (lf 101166076461092) (lf 62126769446957) (lf 62126769446957)) (lf 140202833862815) (lf 116559775957036)) (node (node (lf 117108525670547) (lf 8855464095949909688410) (lf 117108525670547) (lf 117108525670547)) (lf 8523358271) (lf 7449698347) (lf 7822230220953321111580)) (node (node (lf 10625756950164884652048) (lf 137998776467478) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1468229558850871362) (lf 1728691) (lf 9150566939844758159404)) (node (node (lf 12416589989) (lf 1130534363252768862) (lf 12416589989) (lf 12416589989)) (lf 1974477) (lf 3211535) (lf 8043645209526441345082))) (node (node (node (lf 918828891648401540) (lf 9372062994310682837068) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607917) (lf 1071957877793341482) (lf 132504104607917) (lf 132504104607917)) (lf 15101272225) (lf 116561118134336)) (node (node (lf 1294487) (lf 9372063008604333998182) (lf 1294487) (lf 1294487)) (lf 1144019321196232862) (lf 7584210991) (lf 8486457122796149047324)) (node (node (lf 2617548835) (lf 1130512369127571492) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 139654621749478) (lf 8486340042399976734772)) (node (node (lf 837765199746654370) (lf 6272559594774731063308) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916691) (lf 3162407) (lf 9371954898024021098554)))) (node (node (node (node (lf 1335429) (lf 9371900858127027437632) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 8191210129628363997196) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777753) (lf 3260743)) (node (node (lf 2214731785) (lf 9150666041026793046100) (lf 2214731785) (lf 2214731785)) (node (lf 3557179412) (lf 122058139566174) (lf 3557179412) (lf 3557179412)) (lf 1099008066820260004) (lf 1835104)) (node (node (lf 10805813397) (lf 1130496974353940492) (lf 10805813397) (lf 10805813397)) (lf 13624713411) (lf 1144045712428351662) (lf 9150395803058917769260)) (node (node (lf 11611185315) (lf 138000118644778) (lf 11611185315) (lf 11611185315)) (lf 13758980237) (lf 69826908110942) (lf 8265096207105371308084))) (node (node (node (lf 9463472261) (lf 9150620994035402981440) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 101165136936982) (lf 11879702699) (lf 11879702699)) (lf 6107578442) (lf 3219847)) (node (node (lf 1220755) (lf 136354743648356) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 8781650096957661364312) (lf 1531963) (lf 1531963)) (lf 1108016365720846502) (lf 136355548954736)) (node (node (lf 1302679) (lf 1103512760522489876) (lf 1302679) (lf 1302679)) (lf 117111747289283) (lf 2023669) (lf 8265096202707324796972)) (node (node (lf 1368103) (lf 1130514569895690302) (lf 1368103) (lf 1368103)) (lf 13893198023) (lf 3326211) (lf 9371927873127721943092))) (node (node (node (lf 1187977) (lf 9371927886321861476428) (lf 1187977) (lf 1187977)) (node (lf 11216124826914795126800) (lf 828759099599880230) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1144037465621479582) (lf 125355869110316)) (node (node (lf 117110136348821) (lf 9150666044325327929434) (lf 117110136348821) (lf 117110136348821)) (lf 106115691405487) (lf 7382581290) (lf 8412553052910864777244)) (node (node (lf 123705863954589) (lf 1130496975696117792) (lf 123705863954589) (lf 123705863954589)) (lf 126457663250626) (lf 2007253) (lf 8486529189186280128556)) (node (node (lf 101166882275492) (lf 6272613635771236352008) (lf 101166882275492) (lf 101166882275492)) (lf 1974497) (lf 3195157) (lf 9371810782835944980538))) (node (node (node (lf 385041) (lf 131955623329876) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 8191210146121038413866) (lf 16174686353) (lf 16174686353)) (lf 827491) (lf 125357211287616)) (node (node (lf 12550643859) (lf 1130485978969063432) (lf 12550643859) (lf 12550643859)) (lf 4362584096) (lf 8523735087) (lf 125354795368476)) (node (node (lf 11476967587) (lf 1130496976098770982) (lf 11476967587) (lf 11476967587)) (lf 6107553867) (lf 8121139304) (lf 7822284277342989189172)) (node (node (lf 102266259726498) (lf 7231790286609372577804) (lf 102266259726498) (lf 102266259726498)) (lf 1744981) (lf 3326247) (lf 8855473085556978401338)))) (node (node (node (node (lf 1597603) (lf 131954281152576) (lf 1597603) (lf 1597603)) (node (lf 1062946280693858444) (lf 7969759133148945661972) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 189124053770324) (lf 3227993)) (node (node (lf 10805715085) (lf 125358956118106) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 8781532989073698357310) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 61029942616135) (lf 2031736)) (node (node (lf 87971467526284) (lf 1130512367516958732) (lf 87971467526284) (lf 87971467526284)) (lf 14161600707) (lf 7584202800) (lf 7822284272944942678060)) (node (node (lf 125905692565667) (lf 1130512369932877872) (lf 125905692565667) (lf 125905692565667)) (lf 1062962225558880396) (lf 140203773386943) (lf 9150539922645040398388))) (node (node (node (lf 11074117765) (lf 8043735291414593568844) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 999900283084193824) (lf 11745452199) (lf 11745452199)) (lf 1126021967331868874) (lf 112160655638556)) (node (node (lf 1466515) (lf 139653412798566) (lf 1466515) (lf 1466515)) (lf 3959832618) (lf 9076870067985174806694) (lf 7527046286976412385308)) (node (node (lf 14966579351) (lf 1130494776001740822) (lf 14966579351) (lf 14966579351)) (lf 15369674949) (lf 2023651) (lf 9150539918246993887276)) (node (node (lf 15503581351) (lf 1130514570432561222) (lf 15503581351) (lf 15503581351)) (lf 16040714439) (lf 3260681) (lf 8486529193584326639668))) (node (node (node (lf 9887652997286160605188) (lf 8486529206778466173004) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 132503030849709) (lf 909828290939273254) (lf 132503030849709) (lf 132503030849709)) (lf 1843297) (lf 123157382692916)) (node (node (lf 954862087519248530) (lf 9150666047623862812768) (lf 954862087519248530) (lf 954862087519248530)) (lf 140200686117023) (lf 16175177901) (lf 8412580074508629049372)) (node (node (lf 123708011454621) (lf 1130512368859136032) (lf 123708011454621) (lf 123708011454621)) (lf 1777863) (lf 8121147495) (lf 8855473077860397006892)) (node (node (lf 101166882259080) (lf 7453277314084833198088) (lf 101166882259080) (lf 101166882259080)) (lf 1080987069697327248) (lf 3326231) (lf 9150539925943575281722))) (node (node (node (lf 1216014783430770704) (lf 8412697198885266473044) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 434227) (lf 101166881767472) (lf 434227) (lf 434227)) (lf 15369789603) (lf 119860458373196)) (node (node (lf 14698373279) (lf 1130500272620437512) (lf 14698373279) (lf 14698373279)) (lf 106115691323553) (lf 140203907735783) (lf 8412724189696705167388)) (node (node (lf 12013854883) (lf 1130507971215212582) (lf 12013854883) (lf 12013854883)) (lf 981897982156300482) (lf 136905708437720) (lf 8486367063997741006900)) (node (node (lf 24741897609229) (lf 666609717644263436) (lf 24741897609229) (lf 24741897609229)) (lf 48384216547396) (lf 3211569) (lf 9372062984415078187066)))) (node (node (node (node (lf 1409359877) (lf 8412697187890150195264) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 891813891221798932) (lf 4228259887) (lf 4228259887)) (lf 16711885013) (lf 3178857)) (node (node (lf 1187977) (lf 139652607492186) (lf 1187977) (lf 1187977)) (node (lf 4228177943) (lf 8781541996272953114686) (lf 4228177943) (lf 4228177943)) (lf 61029808136231) (lf 139652607492186)) (node (node (lf 6375612447) (lf 1130494775867523092) (lf 6375612447) (lf 6375612447)) (lf 8338874188302428700867) (lf 132507124990128) (lf 9371810775139363586092)) (node (node (lf 15369347237) (lf 1130534360165761072) (lf 15369347237) (lf 15369347237)) (lf 7449731147) (lf 1148555359906676926) (lf 125356405981236))) (node (node (node (lf 13221798021) (lf 8855392030659290234956) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 828753601907441700) (lf 16040452263) (lf 16040452263)) (lf 69825498701855) (lf 139648446742556)) (node (node (lf 29139004465157) (lf 8412724223781565628506) (lf 29139004465157) (lf 29139004465157)) (lf 1564735) (lf 66528037642341) (lf 8486276978811053899804)) (node (node (lf 53330676293663) (lf 1130507970141470742) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 2056403) (lf 131952938975276)) (node (node (lf 11208532105) (lf 1130525565817438282) (lf 11208532105) (lf 11208532105)) (lf 1843407) (lf 3195149) (lf 8855473082258443518004))) (node (node (node (lf 112710479093893) (lf 8855473095452583051340) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 1071957877524906022) (lf 12953460909) (lf 12953460909)) (lf 6510280736) (lf 105565599039546)) (node (node (lf 152834129715218) (lf 9372026978707803340900) (lf 152834129715218) (lf 152834129715218)) (lf 1144019871287689390) (lf 1080994217999302828) (lf 9150503880653881835548)) (node (node (lf 1008911880453079196) (lf 1130496975964553252) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1613961) (lf 974951) (lf 9372026947921477763116)) (node (node (lf 10994520702001000833058) (lf 5534689831825006821388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6107586627) (lf 3277089) (lf 136351925076026))) (node (node (node (lf 1433759) (lf 8486511196778003169364) (lf 1433759) (lf 1433759)) (node (lf 12550840499) (lf 999903583229689918) (lf 12550840499) (lf 12550840499)) (lf 1876069) (lf 1736788)) (node (node (lf 119859250970780) (lf 1130514566271811592) (lf 119859250970780) (lf 119859250970780)) (lf 106115624206496) (lf 140203907735727) (lf 9371972895929856196636)) (node (node (lf 8338730055520019054755) (lf 137999850209318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1679437) (lf 2089211) (lf 8265060178308352278580)) (node (node (lf 24741830492172) (lf 7453205258689818394636) (lf 24741830492172) (lf 24741830492172)) (lf 119311307530437) (lf 3350935) (lf 8265060184905422045248))))))
set_option maxRecDepth 524288 in
private def p19579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c5b4896f0b0221944bc83a30a6a14f425b8b61126e16142c182e905ea253408d8b3d0a3e25fc0ee8513092e1fba3abc58110ca25e41d189370b0615fc5a182df02562d2c174808304722dac4b78b4916bd179e48c814913322cec2c2853d0a6a147c25785e716ae27022f3c58110ca26ec4c787570bce2cba4c7c58110ca26ec5b486ad0a26266c0ee898e96d3160c2c0857f047207bc00b837d16cf020417349178b0221941bd838f122d2c6e049809111e124660a484c7029226645b4891916362cec2c2853d0a6a147c257898f16af144c24c86ac923324645ab8149073e2664110858503e22cbc5b382110396263c47a8513012217ec08c811b162a253a48cc149133a160c263891912712d5e4ce893d16862d2c041812b0b0615fc16f8b6f024616042bf8b5713512dbe5a18b4b0472160c2bf82df05d204ac0a4839f133226145a48b151225242e0f9890a96db007c0214b6b8b0215fc091897d16af2d5c5954b6982922cec5b384c712dd2d9e2c189189697160c2bf8b4a96cb25ec24f89b696c718bc2df45fb8bf6093a5b0c08d16bf179c48649bb893e12644dd475b82ae0c0a3abc57f0eb613943ab4b5d8b8a18b42de4b5b805e018a4cdc5830afe13943f945e7874e266a2d6c39f074626da2d1c5e70bda168c2d685b10c222cfa5acc5c900ed169e03b85c50b92168c2d385b10c1a2cfe59f804696ab18ac3064b4f82d606c24cec13501cd266e2c08b16933326744cc88f7011e2d3c4a849998292266c0988b55133a021c4c9802f130616140e5821100ce0e3c26389989687160c2bf8b4296a30c2c1a3499d8262266c59d897102922d444ce4b558b062bf411c8b53802607ba4cec75f0456160c2bf80770b92169c2f482e70472260c0b5899c969f160c2bf8b4f05bd2d465aa8b4d962a25424cdc1490ebe2cec4b8822b0b0616042bf8b2f12222c6c4c182df16a22d4c5a6807705ce020c5aa8951161e24ec0918b2b13362d5e0ab845096ab046c587893a96a705ac11585c90b4e17a44cec1b1093226725a8c5830afe0b7c488808b12a22d3e17a8992969b04640958077011625423afc581073e0e8c4cc8865132d1d5e2bf875f0ead2d2e09582e68ebf13ac3af4b4983ea023459e4b4780ae09342df862f0bed2d161d3808496870c0c16f4b418c56174a2fec5ad0bf92cfe0028342967b08845864b3b847a2c2a59ccb3912c52c1e08a8b06967307cc4c24b378c5a174259ac0211647023c588c0430b5301dc2d485b085c712541a341498292267c2c1857f16460b7a0a4c2e3029216142c182450422246611c891885c72c4408c82e30292081c4c8820b133e086c09c89c7160a04ac4ae809300ee17142d185f503e209342c1857f05d20b7a588cb11020a2caa58ac11116552c4658a8b11166a240a588c2e30292082c4cf85830afe0b7c1748b10966b072c4d54b338c5a179a171c13102922cbc11985830afe2c8c171491983de004c48c4b2f8b0a160c109821704722cba598c217165f05bc0f74b2d8c5a18220a4c14913552cae2c1858101fd2ca62d185b1008505260a48b0a964f01dc2e485a70ba6037a48cc13115f905260a48b1b1322160c2bf807b0466267c0f981f512da246401b8063020a0b7c17482f512ba2c440e5890281c302b40704b1181262c440a285dd164b169c2da804a8b9f176c31785ce96470bcc4d54b1b8b062c6258bc38f06f5052609885830b0215fc58d89c702920b8c041845482932c6c4e38131162e16042bf82e91616020c10c8233133e0524565895c964315fc1734b1b8262160c2bf8b0516360ba417385810b0603fc58b8083043208cc4cf8149161a2574046811112312c7e23784ca963b17b403b85ad0b992c6e2c1857f05bd2c3e2c18581161d2c6611c81ea962f2c4458ac95d1356160c2bf82f505bd2c4608c85830b02046c5884b1388aa271a588c949161f02d40814b0d849a17ee03b85f50b5318b42e241498b0616042bf8093049a17d42fd85a30b5217142ef8077160a271c22884570292041407f4b0b8b0615fc584c13105cd2c1e01a8062960b16041d0839d137a21944e14b0380f60b9a580c55b0b212bfe0d1885e95fb160c2c0810295f70ed422a42e18aaa15ba16fc2e100fe0b7a57cc4f70b3505e62a78333080905de0bb81790a912bde2b085798a960aac2bc4af58a96107c2bb4af387a60212578c54b0af12bbe2ae859295db05041774aeb8afe15842cd4ae981460c0a138c54b0aed0976138825d01092b9e29e85330b11079e11c81e695cb08dc0f44ae38aba0b1c1504865875e0c541be485f8aa20a9414b485990b2217c25c84bf10c1217e43284bb10bd216642d8859097a215a570c24f0bce18b42fa4adf876a04dc2264add8afe162256dc07d0102057256cc6290ba905ce13f829682e305c40b9854895af15842254ad58aee158c1a74ad387720212568c3ab02cb04b4226415f82ca01e40af457d884215f2567c54b0af92b3611a850c959315440d18492889f0c3c564444b889e02042254acb825a11941d5845095930e2c1d38376833306ac0cc8018958f0dac2144ac5847607aa561c36b085d2b062548ab2957f0efc1e88084957b02e407e4abb914a10444374ab98ab215c255bc3e507ce0062292c5710a4a0a3255ac27d05820aca559c175046e06e20fdc24703f5) (ReplayFast.packedGroup 6 0x25be4b78b05853e24e24e3c22912dd270e5958103015e021404c80a1022d26e659685b093470eb44d149b5808216042c1898716a6040a092c121024a2c3c4a2499f88aa26c23e3c7e30f8d257617587c68cd716042bf8969138e2b2c17f895d05d619aa3afc75f133d26ae1d683a9137926261d48988935302944ce49a38afe08d45b7499d845e02124ccc0770b8a18b42d8804700062452134c269010918362c0857f132d001603b85c50b9218b431585b10c1a00141a04997959625524c8c23101090b1611f82c4800b0014023498d96ca252a4c5c21f045225c24c2c22f170525b61e4808492d70e9c052808492d305244da4967874e0df22d3c0910736169a4afc091011224424adc091074212742d34959892a24524abc3ad0a7a14d42bf8b7704762c2a1a1c22506850b162bf82c48b5b16b44de839b138525462e28076929f174410f8986929705ac48a491f8b020e741d089af10ca26b248bc917045608b44bb4917930208a44da4915963a06c23f1c5810afe160c16082c70fc51f1e2c0857f0b06209c16587c691fb16d42fc46098042010a2e8c22504362652020c5d1024e04cc0988119010201fc2c0804112fa26c44ad8b77011e26344d48225037a25ac0108b35008616c4316860911fa26fc432837d1372005c18281b9092a0d1247ec08100fe15fc1cd839f1372271c162c4a90a1d01062e881270262046403f85810b0601045a18977129a076c3ab88fd12de2d240f781f10026040408282c50c5e16fc02b890d170625c4175821f16190b162e385db00ee0b140a248fd8ba21d5c0ed813112ee2d0c08c822516211d5e00e801f121a2cec48f42e3804601120edc5810ead0106040807f0b0215fc2c18b7700820e741d283a1160a2674287850b095226dc1be89170a36005400e8997020207d40828b7c8083049c09882e30c1218b42d881db004201042ea89548083076c01082e30c1218b42d88b77024e01044a785d5811e010a1a1c22d13210106171860d0c5617240938119008208944af8077011e2c6c0e0895083b70b8c306862b0b92049c098811903b606f44ab8965129608944ac41db85c6183431585c916ee049c0988119130a076c4af896483b704c448a8b77130a0b8c30786290baa183431585c90c1218b42d885bd024e04cc08c808100fe01042bf816d037206ec1a189a5098e25b428584a90a22257c4aa8999132a023c0ed88fc92bf08944a98959811e01da49fc2eb04a10d0e040807f0b0214f429a857f10ca12b428580810b020f1c1bd42e3810201fc2c0893f05c625640b681bd0372269424a886506fa268c182834292b302042c0896910ca0df44d5896692af2ddc4c281bd12bd0b8e098893f05c62ddc040858112ae262c4ce89ab06f90b8e040807f0b0226bc432837d05c626b24abc93f024e04640408581044a2cd44ac886506fa255c4d5c305068124fe5bb81270262046449f84c7130e253c1168985037a2cd44af493f927e2cfc24a8b5112da12a44b381bd134525b64b681bd13552cfe040807f0afe06e4287816d12d924fe5bb812702620464040807f0afe2cfc2878b77092a2d4425489ad12ae24fc4c44b3f936a25744c8893f844a2cd248ac5d1024e04cc0988b0f023224dc499893f128a2ddc04789151272089403b85c50b9218b431585b10c1a2e3c4a184c7167e25225c7c08100fe1604432837d12820b8e00b830505c606e259fc08100fe15fc28784a9092a2cfc4a04b8d874a2c122e8c5d1161e2e34484801d0266251448a8131127e08a40938933011e04645884b29965217125c6cb0f0266251448a8131127e08a40938933011e046403b85c50c5a16c459d8b6d123524562c0839d0742250c43289408ba3049c098807f0b02160c14f8b3d12aa023c02185b10b6618b431785c50ba216fc4cc821d044626544c38b49170607bc0f889150026015c0828100933304c408c899912522e2e05480de933304c40938955011e04cc4d88119010216042c180af0202041403b839d074226644d74b89932a0a7c49d4b878afe160c5c2c233161104de09b80e28c0b18ac30246138bfe184a5c1c583040a07aa5aecb5d00ed2e062e380769687023c044894d168624325bfc32d03312df60448057008a2dee2da85c0918b23141b5885696f308bc0f74b778b062dd60ba823703dd2dce30e85aa96e30034017811702012dbe28d850a8b9b173403b4b6b961e24fa5b4c279051d2d864ca85810b060ba417f8127020603fc58a8013015e041448a8929011a009402b85bf0c5e17dc1268219043607bc4c34b5f84f20ada5abc2c705d92d2e0ab82fe9693160c0f681eb002601fc57e4b43824e2c52587c12f161d2cee2c0858316752cf62c08583003a007c48a8929167702bc08981008bcf090411985e6960f025c5834b2f8a7a14d42bf8b0b8966143a4ddc3ad010923f64dd821b0bf623f402589009377012c47a48fd87420e7447e89bb136d1d5e1d0839d0ead270604a8b5a92f325e41208b0a92f309142f3490f84f20a322f8c62d0be1242e4bc890b121d26ee48b801d008526762c0898b10ca26224ccc58106f6245c1bf801d00b1263e31585e892ff024404688ea92f307e40fa895e923317742dac62b0b691fbe2c088ff10ca23f23abc97b10ca25e22f3c5830afe0b7c2f38b3b123225ec0a48999133a)) (q (ReplayFast.packedGroup 6 0xbac59c8b0c83d72c3c3af8077858a2c3c020807711fe26bc4a181c5053e25ea0edc08d03f2009c02b4077961e14c42a08585056207140e58077024e2c5404e8b2b042e04140878b490536076c0f585ad12160db4174815716c216042bf81210aee2c341cc839d08a20a7c4be4577811a0a7c486436d8a6214d40b182ad084215da0f5c9371276251c49a89091236242c0b3808d004a015c2e085bf0c5618bc2f285e90bee06340d884b9049d01de158857f00ee2dac4bb8955132a26cc4b2811b043a024c0b381eb15fa01fc04081331362247c48a84950932143c4b441eb82ce087405380af125200ac0f5891503620db42e541eb893a0d644d6407785fe0ac44c587c706de0dac26485c700fe01e42f6812113162c3c0f585ad01260bac03b8b0d0b8a07c43168b5b0bb204140a241eb8cd607ac30682eb12162c32306c91112c2260c0fb802700b5171e4c584c90b8e17b614f894c8b97002c5b985ec8b8f2cac082812113162c3c2d6809305d601dc2e2862d0bb205122d6cb8912e113265878933127624d408e809305d62c340f881f3169224e2158cb0f008223ec47b88ef08aa087c09082ff163623c415882eb169207c43068b0c88ab049c595810f020a2c5458780410b0215fc47b88ef12fe23ac476821f0242009422a80570b7e18bc2e38077073a2b2c4804455808207c40fa8b4911e90ac6587804111ee2c6c47788f102420bac15888ed015211540998901073a2c9a22ac0410b0215fc5958105028a177c31485cb00ee0e641ce845512010ac602088f511ee16042bf85850b062cec05788eb04262bf40fa871902661c7c38884c905622402162c041058a07040e188f88a7f04cc25b42c5808214fc1628b0f024e16042c1810300261f8c3af81cd0b591f8e2c18b788ebf1d7c49e4757808223e22d6c04111fe23d426389a3120514fe02082c50a8214c42c085830eae1f8c0e681c9052e16b44c2822f03de004c080853f022d16b64d185ac8a7f14c429f835f01b20d8c20245ad8eae073458785ad13491f8e01885810b062dc23afc29f12e91d5e587804111e60a7c477466b8126022c488460d86de25722fac55d0a59179e11d850e83d716142c18b3103d5174e052858b8752021225bc0a506870eac042405b96ba016a162c2c511f50ac62c582b116a10b160e689a0840f096c04241db83b60894111897683b7271c4c3404381060b9a020c0430bce160c0208b210085049611982e6808701042c085830086040c00a89b500862dac2c0896b12be2cf42bf812512ee2ddc4c385d1098e25a40ed8b110246046c4cb89b083b70e641cd82c5135904960218b6b024a048c08d860d136104964b58043132a16042c18041020602bc494895f16da16c431685c5043a15fc03b8399073a267a021c0430b0201042c18103002a259a021c1db00862ddc5878b1d03b6010c5bb85810b06010408180af12d6257c1a1857f024a24ac00f8b2900ee0e645c68455137d04960ed804316ee16042c18041020602bc4b5895f068615fc092807707320e741cf8b12824b2ddc2e2862d0b6204942638920824b171431685b116da24c2021c4b7008216042bf8b0f008604840928afb1281010e5878b3f03b6245c4b585d300861d7c1ce839f06de19aa021cb4912be2c3c03b85c50c5a16c44c08945040e1d5c021420780ee171431685f50b7a07c41278b0d09c61f8c48a836b0006059c14f805b126a081c484494592760a7c4b845d3961e16b64db8980896f076c4b584b716ee2c3c4af8b1d068616b22e4c2eb028916b62c085830082040c0538b0f067e16b44a280770b9218ac2e980df161625224a2cb27128512de25b81250756270a25bc1db122e25ac587895f0b02160c0208103014e0cfc2d680770b9218ac2e98b2f03b625ac48b8b0f12be0cfc2d6894517122d240f8833f0a6a14f425b89ab161a17ec24f82c113352516587895f067e16b44c4896f131a26aa0edc0410b02160c1d681db047e2cac0818085015e2d0a0edc3ad13860eb402085810afe11544b5895f131625143ab897d03b62c424a2c96b075a253c58780411656257c2c08583020602bc5a6823b002a262c5828b53069e2cd40b58959073a0a7c4a24b4d80822d325a9c29f12812d46213852c929f0eb402085810b062cac08180af129e08fc5a6c0851687028c04d8116929f0eb458789c312d6257c4a7823b13122cfa4e1c0410b0215fc22a812492bf01040478091169a257a4c4c30b0736262c2c085830082040c0538b0f00ee17142e385c90c5a18bc31585b10b4a174c4c489c3165f037c49b49c38b02160c0208103015e029c587816b0016007c14f891a931316042c18041020602bc490cb6d1241253e19f8b2e8ba317444a7898292d701042c08583134625ac4b48103002a262426389b592ce26ba4c4c96b136a08bc4c3496b808225ac4e182311311270e4b580410b02160c4e1837d002a040a4e1c9a312d601044c4822f161e2d0a4dbcb0f098e25ba4d5cb0f130126262c08583138525ae020808316a22ddc4c4896b1355262604189a30b02160c0208103002606e429e8535067e12b24b5c989098e25ac1d489b696a3020c020896b1346020c02085810b062c3c081801303de2d0e4b78981098e2cfe4bd8b35853e250a4c0c949053e260258ec1211292250c585c4c71271) (q (ReplayFast.packedGroup 6 0x2442d14bd383e60b12498c3b3047614222d1c9310b452f461918ae0979f0c8c4da4bcd91160c8c4304431817210c2494c09512512f2e35b86bd06461ae23a5c74b06461cba5e4c13301b92b9623d801882eb05d4572450782da06e2282c5050106141a2b7c5570add2f1e13b852c978b04440324bc387b60fda5e0c43301f92efe08d8093164d16f62de8058977b048c06f4bbb848e0bc25dcc539080d2ede2698b60976b077455a4bb389d20b1c5804bb1812208742ef8b270b6200040224b4f84462d3a5d7c4d70b112eb6239848e896b050c48a44b1896a14dc2584bab8a3a07525d4c5550b1d2e9e0b38b8c926300240018930974b09dc5a14ba389a612325d0c5af0b652e7e1338302973b136c2c44933860e24ca5cdc51b03a92e661c68588972f0b1c5774b95848a07425c9c2d305fd2e461b58384971f11cc2594b8d843a24522d1c5a303612e260b3822b036110c62188102970f0c742a44b8382ea07a25bec3b3063a0de25bdc6590c7603043424b798ac209c25b9c5830b112dc627b8b6f8aca15ea5b6c62906c905e620f817896d704ac5664b658852149c26543f38a4e0fcc2454b6188e612325aec28301920a6a214c43b08512d6e2718b5388e2132a5a8c32d067600625a6c2c705dd2d265268a57098e297a5a3c19b0539266e26c899a9687157c238852c8b3b15942ce4b3f857e166259ec27d059605f259dc56115e12ce62b18af0966b0c8c2434b3189a61622597c0bb16392cae20d8404965315642b74b2184ee0a3a58ec41112d524ee1cd893a963715442c44b15887610aa589c2c105dd2c3e2088ab8961b00e403342b389d62c020bec1dd056505ee0bd817d0a912c2e229807907ad2c1e05283d6960b0e7c185849f068d272e1ce85de811b023404989ca840b0264102806695fb028457dc12b01092be6050812d01092b9e095823305ee0b72570c46f09152b5612382ec95a710642e5c5cb0b752b4625481b8959b08e40424acb87ea10521cac39500ce135c1eb4abd83ea093a4e3c16903ee077a4e1c3a3092e0d1a4dfc12f01cd26de09882bb04720b724dac055071126ce26682bf03b20af24d8c09900cd26be4768302935b0ee456649ab88da12224d2c2a90531268e1558ace9343066c14b40dd815e03ea06bc0dd001a035a4cfc4e50b21266e19a848c932f150c246499587c610124c9c09b00cd26361388537091d262e13b828c93130f8c203498784da147a4c2c4110ae1260e19b840c9303068c14e497f84ee0b1c151497d89ca133a4bdc15705f925de21d842c92e315542b8496f84da0c0a4b5c3f912d3148c2b8496588ee11d400c496387c610da134c539086d095e12b826892c313fc042415582aa053c042495f819e0a6a0fec24703f92576060810c821704ec085495b83460a5a4acc337080925560b781e892a7154c2b849518282042a4a7c3ab129b0f54042494988de13424a3c3db085d251611c82bb1611250e5aa8b5892830e7c2ef493f812e021249ec03900c924ee1858930927304b40518342926f041c02b4935804602440234933804624c61a3892b93720112494c02f00c9248611a851b075a142248fc4311579246e03e807b0a151fbe02b87ef028d245e0578127021e03ea489c0fb01fe02e421b49118a5e1622486c3ab08a508365838115006a083410588eb1217153c2c44909846609ca312c20d0c49240e27e857a920314dc57848ff82560b7247dcb7b00b123e617982dc91ef01fc0ad48f58a3609ca479c46d0915147628e858891e304e416e48ef85a20212476c233027212da3f1c1390fc523ae06a80dd01620a5a09ac307068104a609a81288fdf2d8c2ed466b877219aa3f1c24115a519ae2cb866a8f8f09f415a475f8a961622388c21d0932144c57081b08cd70904286462f818a064400c462b8c560b72316c171035918ae120857a8c530ea41a74625872a019a311c3b7010918862cb824105c9187619a84d915ce123230dc2af05d20b7230cc09b0726019a30bc09b00c5183618983110a9117ce2d88b3701bd178e0c585e30be5181e046802703f22d1a301c21d12b517fe10f893e8bef152c56a45ed8236037a2bec54b0af917a631586208bcb18ac30b45e38c5617922efc62d12a1168631685a08ba317fc31245cb8bfe186a2e3c5ff0c0d171630e86228b8318a430c45bf8c52177a2d2c62f0b4916be31786028b5b18bc2f1400b8b5e002a2d5c5ab001516962d2800a8b431684005459f8ac62bd22cec57f15f1123e2a6848e8537154414d459b8afe167a2ccc57f0b3515ee2bf85988aef15fc2ce44078a9e101a21bc581086d12362a6848c8927153424944918a9a1242206c54f081910262a78408880b153c202440b8a9e102a14cc55105310a762a8829c852f154414b45318a9615ea15ec583057901de1b38076808301043f744c98ac609c20b9c55102e5115602088fe88a3010447b436f808223d2094c2411375038609480e086db02b407242c5843e024c175824c856304a407341eb88ca2b4203bcb8700b701dc4d2805b00ee268202dc2b1024e2cac0878b15161e01dc16282fb08aa1f1c1b7836b03d62ddc2e8893d02420db40df890b12c62494489802b011a016a1b6c2c500ee264a158c07713420b1403b875705f61f1c1b781eb16ee06fc2e884c90ba2264c4a981210126) (ReplayFast.packedGroup 6 0x3cc11385250dd61b1c36a89c70dc91b561b389270dce2fb458f84e1096206bc4c386db0da91b5e1b383848a4b271c11380db0a4901ae01b806a8a4b0d9c5f685250dae1b8437fcbf70e9620ea370c9270e621ccc58f84e109621b844c387168dc306bc36dc27715c51b5e4218bf70e7114963818bf70ef5089e4e380db01e6089c42e83670a4a21741b3895d0dae1b6c39186ff0dfa249c5ec86f88db71b6c370885b08de061c1f985f584ee17d236bcbed06ce2e1c39186ff0dae1bf449383a70df20de42b1831d095a13845fc4b8797da0d9c36f86db0dc20e9c58f892706f2138436e831d0fc925761b386b717960e0a292c0f30a4a257258ec6db0e97061c4c545258a4a1c8c37745258db6061c3a5852507ea2b824aec0f30d6e178c35e485d8d6a271c1b3885c929314ec2bc485d8d8a1b2c391c32312920e1c0fb8bd087f70c6c5c34227938e089c06d83fb0e46030442d805512b9216e1b38851124e1d2c42bc85b099e215a391c0c106ce1c8c2f187550ea6249c267874e8e472fb41b387230e521c9c58f892709c21c943f2831d17c10fee1fd836717ee1c861e7872090a321743a5c18705251c8606085290526061c42843fb879e0fec294872087f70304294828f0e960fea113c227138f2c745f0492788e213ac26545e386460e0a029c0531291089e06d836718060abc600892700a70c8c58f8227070e2f4402a805302d2178c4e3492798020d9c5f68789124e2c7c27084b10a3e0e9c05280f7132130061b38c0098072524600c7810e122fde02a838497bb0ecc0424435886a07a25edc03700c925ae576878e8353091428f40db81b603cc0d4896a96bf098c4c2452b81820a3c1fdc52b07f525ae1318211042606742b9c09b00c914962b885230aaa15cc29283f7090a1bfa493c7810f0622162758b1e899f132420786d28353036c26781e3074e0de400a8b51091a124c18e81a900311bde0c0828c8a6724a410b43718b060b4c1b844cf83b203cc1b384cf12922dc429986f717ba221237bcbdd02c21be2299c94917ba1eda267c1d906ce133c4a4886c899f160c3af81d906ce252426780f306ce0f3c0ec853317b622ba299c1d90a6603044b58b5e8a67249c37b44cf86ce036c0ec8bed16e614bc2998949099e1ef427084eb095a1eda5f9c41112e12fb618a83af06f12f6e208894911412d7e4a488ae930b067c10848cb97b615da464c4e1163d036e06d838f04c6084a463c1410d4122fe2a78b728f8b0204172442f80220c3c2058429815e034a06dc0db085210bc0818013002a07bc041837c885f01fc0408bec8853036c21485830f8a07641b38bf7085e231a214c0db03b20d9c5af8bf3117e2324214886d03b22522214c367085225241e588a091930d9c4a488b0917f2d7c0ec83671192232c45f894910ed22fe2aa83cb03b20d9c4a48985117d232e1b38949119523262c1875f06ce25244644bff81760a3a5fec263042d2fe62ae82c70b212fde15d8bfc97e7160c15d837097e3005400880d8918f2524463897d119510be21784d0963b0c7458e4435845e10d25f6c1ef002e0df25f5c33516c12d7e2c187c4963b0c3c246492f85a62ff2496c3b30a15249e4a484d10dfa14844c24911866a1b42367c25f0d9d1f962b184ac8fbb139427587be88530f6c21447658ac2240a1b8c9110aed036e06d837106e603c407680610eca085c130899c8ecb05bc2c6c19d00310b0e16187dc8a53030458e42b78b0216220b0c0c11641036e0b082b70fca2fe406d858106ce07641b883cb17ee2fa45f687650b1215344a48529124e16340608bea924f2d7c3f6458d925a249c2c6892e97df13a45804bed87962ff215bc36703b216042c487e50a9a0ada3f2c371079a2fb2170c4bf05c105860b0858117e21f143f24a1381820a3a3f2c36703b22fbc4a48b5f0fc9247606082928da3067c24946cf833e085a294cb5f0d9d05865f8816106e22fdc5f483c717fa07641b38beb0f1505865f88bf901b6058221ac23b0a3d05861b88bf717d210d41b98581078e14a40b0891117ee2fa45fe875f0da21f162a685888da31d945ba81d906ce0adc5f9891d17f61f1450986d0923b2fe40ec836717fe1f1436880c1028224725ffc17b08fa152405b801897fb166c2bb856512611f165af87c4942703040a08a1297f70d5c258452997ee097c2944bf9801e00340f7807f01f52fde03d807903de004c07d4bf58ac215da06dc0af01b52fce2088b5f0fbd0586093816097e30e3c1b8837301f2078c5f68019014a067410b4bef92921ec25f6c1e101ee02125f5cb5f0fb225f43ea4be9847204c404246d387f214ac14746d196be1b444be86d28ecb08ec285452997d20bfa15bc4d10a5211bc15b876497d3049c0ae4be78282117a3f7c08b0fdd18be0d0862e8adf12ec2b74bc1811e051a585c3ab16152d962728b64872b026c1ca4afd84662bf249bc025126d17fe04985fe95a304cc5e0408d812202324d5c4b91355260611f8ad08c4304e43104625854a2602080c09b0c4903fe2c085830202005407f808106fa04c402d4be584fe0af2218c1330861247e099891e97c70dec1bc83e3061e102a217c527085d2f861d3837897bf0ee411d808497bb11c42684bdb8a760af21a9caf104e212bc2568353037a12425ecc5630af12f5e2a284b297ab)))) (q (q (ReplayFast.packedGroup 6 0x13945fc87190aba1d942c8843f087a145428b82cd0492130a25ac745104609dc25a898a80bf1c0442486dd00be13b443e88cd07b62e94453886289db1b74276496789ca2fe2466c8d1119a1d2441384e30db522264bb843b11120dac267883c80bf136402f8335067a12324aec18113151c0641a85830e0113be42588a710e513b63fc881117f213ac44c44b597f22e5c5718b4d030613bc276843f0969251e29d8af08ff325dc444843b06d62e5c3fc487d908621f4446889106d62d6a464c33b0921212607986dd1092218643584cb1129215642a88a71185213611782bc909320d42c184d90ebd20d607981848def13942c74185830a1e940c2879d0dba2c3c3c546578ef61ce43cc41858dbe061432b468191922d0a32bc6811139130e32b84c28d031a0437b884906d60e0c1fa8b208def1a045e183db064209dc5a18ac30dee2182340c6dd10e106160c28895161e1a02397c4b3037e0d9237fc70910991bde23986f68d031b7434041858dbe061458784cb914e21121c3c4d3175906161c3818506d609dc14681810dfe0c84248846b0a6e132c270842d087215ea1f0c4d3092506161c381850dba0dac4bb868a870f1b7441a41858dba11fc397883906d609dc146818503062b0c29383df07c213442d081f70c020c9c1c3492f92d20fda479c889128e0dac43348a787b62b0a444c3db16290e5e0d28492867b11dc23a87ba80bf1364008805f067a0e5a394c01307da1ca2442c2870579155e2aa855690bb1584169878715d60ee437346dd8dba09fc06781a305351b7636e865490b711c427184cc90af12cc25681b70a1521463d3843b0f3520ee1a584b08f531ea4561877e8dbb0cdc36e47bb81de0062143c285050e00623c8c36b0ce90e5e4b383968dcf04cc22646dd8dce150c36e45cf81061132061c0c30b9e051a3c3c2d30aed1e062a68b308ecb13942ae858e8eab13945d4473986d625da394c54d0b060a1423b85488e4306f4578470988e213ac4d98b008e03134c3af43ff8a720ffc13846f78dee124237fc36b070514861b5897d03b20af415f85208dfb13645f546e78d6e102a372c55904ee15c4147840f0176260a290c4e5099614842c846e18a8612ba36fc54d09b22dca36ec98b0302124236dc2470a2d1b5e23984908a4b24bc29246d589b21232362c4d716e51ae61878be080a7014c362442f8876225a029c05301e60f8c21786b917c11b1635c80da8d87061c14846bf88762e5a35ec43b114d1ae602984d5117d155e2ab88b68c6f103c2b84291852218dc24546b781762c8235ac4770326123a0cbc477032e123a31bc3210176102a308c03b0815178e26a875e8b0f2e94431456f86460fda267c4eb0ab6163a029c053078e036a157c53b0a8a12b206dc3a706f5014e1b380db0b0e135c26984d500a60abc5b884cf01e6178c37286e70ade1ba22f1cb710bc6184441d88888c232dc436286ff0ade1cca2f1c7910f2615bc3cb42af855e036c07980530bc6134c37284d70e961ae22f1c2af00a6036c26a84d30bc60d9c37f45e389ae134c26a85e317da0d9c39c8b1f10ba138438045e386ce1bfc39842af81b6135c26a80f300a61c0c3bd86c700aa135436b877a80a7036c26a805301e6161c26782af0bc6184426a84d306ce18dc37e87230dbd18de5b884d506ce18dc391856f0db918de5b884d301e62572308c4d70c2203cc36146118c222dc426b856f01e61afa308c4d309ae03cc35e45e38b0e13542678b7109a6135c1b388f30bc61e1c39187ba8bc7178c39186d48bc703cc36544cf8b0615845fa87650af60de45be831b05721522157c0db00a60d9c0b08b7109aa134c26b82af099e1c8c36a86e08a4b0b4c46544cf8db6216a157cb7109a6135c15789c70e1d0abe26b84d316e21492029c367055e133c39180db09a603cc029827716f60a3a294c5c50c21133e06d80f3099e135431b44cf80a60abc06d84d509a6133c2f180c106ce249c3908856899f135426980c110a10abe157870901b6135c26a80f300a6058435b42af81b6135c0798053055e134c35e80c10a52133c3a94529879e14a2157c367055e1ad4384c32306ce0e0a35ac4d509ae1c944428728855f134c26b8755124e1d3a029c0db09aa03cc269836700a60abc39186b48e0312c407b81b7074e2bca35ac4d50ef90abe3c086cb00aa0e143c0405381e6036c26b8367055e134c26a86b50e12014c38049c78ac215ec2708b1f10b5247620887b291e71494387485d8e622214399471784da0bea32bc5e916b1178e0c3891c81b70f1c06d45298a5222821b8c23b0579081e13782068353050432b40db81b603cc4e385e303521ae4372874b0d8d089e2b0857a8353036c11389c70bc60dc41b381a90e2e2fdc3fc41a986ce06a241dcb1f09c215ec2b0874b0e6d06a63628b1f09c2166c15f81a905d91b1641d8bf70e61178e06d822710ba178c3624783830e23ca2f1c36701e62dc458e8b710f06178c3a586b68f071be43c186fc963b25742f18b1d0d6d257637c84710abe09dc5e3857111930fc414746c581e60d9c36285e30d95217606d822702c22172210c561084209c242ecb7106ce1b6c5b886e10bc6216e3db87bb0f0711c4375c5610af6138426546e18f0e1e042b088c90af51b6e2928bf70dab1e0c2b787808a4b1c242b7870a844f) (ReplayFast.packedGroup 6 0x18661408283003100e601c86188e4701ec03e850e8e3303b4486470785961f32380cb5d05360a0400c46ff89d61fc237bcab70032031c20346eb94fa29d41758a348aab155434740b1816202cc2a446df859e23ba36ec53908090a4e05d82928d8701ec03c82e48d7f0ccc206469f8b120f1426f4657854a25ba2f1c43f052d16f615382fc8a430aac2be44ef85b213fc2cc442b879e017a142c3db10e109261e683bd010907f64b887bc831309dc2158ab880bf017c34881fd0492151c0c4840f080e0334202828506561eea0c4cab9031110ae2078bff080d06260c48741085607f4237824904ea151c361442b849209fc21544d188f22b92124c24909a207f4324840f030e0a4c57080bb09dd1346268865484932ae412444ef86421032124c18909a2092421544d189a207f2273cab7080d1346067829b01de06840c8843f099f2adc195840a887f06440d08018887b090411e84b0885706243d2442785420bb40d78b94852313dc5b888ed0a3d09263a5874083fb1a3c33f8189161e1a5a0fdc4df0b1106260c4824900be22820c4c0f308de09240c4885d03f607f445488950e761e7442281870aba09dc1b5852d0e460f64148886a83fb07ec0c4854b00be09fc1538299021e2dcc181826d09bd07ee12480f3031221740fd88a90b06178c44a846f0f3a22942ae827709ca1d942968427163d07ee2c185e301e6062442e824904fe0a9c14c810f05fa0afc45488a50aba267a0c4c2490e7609240c4874b0f39062613f8521049203cc43082490e7609242c185e3102610f45f281d906fe11bc082842b09a213bc4528bbb09ce07ec0fe811d0312022c4a085bc887b160c2f182bf08572b54452433d883e2de2124c05f067a03cc12488b10aba10bc44b85830e72163c27288470bc622b219ec43f099e03cc2c1843d08561ce429185e30679148e3a5873e899f10fc124874b0e8510fe29182490b061a7c21f80f310a2195c2f186bf099e2f643d546bf8e721df232bc55d0b1e13943d1443f8a46152c02f827f054e0a64079810f06062dcc1228657087d1a7e12487a7049203cc32b889e8cef10e42c946578492148c13f82a70532043c17e82bf0d32191621d8aee887f191421f84de8c8b160c2f1889b09ca145a291c05f049203cc29186450cae225c35f88b08caf20b44008739103d191629182490cae191433b86bf0e861d2c3d346458cae148c12480f30d3e19143a4874b0f5d1a7e3b988270ffa1c640c38527099e2f44410859f100d195e29182490cae1a7c13f86bf10961d0c1b587230a4221ca34fc657049203cc322889e8caf195c12485230cef206c39c87fa8caf03cc408442b887610aa2c3c2a90a61148e2c380f30c8a148a325c43b113519162aa8b968a47160c2f188170a4e2044215c42b0a461bda2c3c2490d31155621d868c8a4f10ec4084521819e2692277c46f099910f621e898a849303ac0798249010613ba124c24901d6132a277c2d9089a2fd2276c3b10899132e1dd896c8987005c1f64353830e0a32124c4c306a6092402f8b79083e03cc3c6872d0e9621da261c3530492017c079879b0cee225c5e8843d830e192a1a9c24900be0d4c5bc841f0f161cac3a5886c86a72de41a9840f17860c8c34843538cf6194c19ec74b0c8909261548b3a830b0d745d1405f81e61b7c2c187810dba061402f8249106a21743c58561067a1c1c3d687730db6138427187ab08e60d4a19ec7a30ca60f6c3b887050db62b1c2708439044d0926124827f03561b740c2843d10ea20e4440833d06d6068c5ad829b10fe0314248856516a20cb4394443d84922254265824984fe2bfc124827f03561b740c284ef087a130c3968807067a1b6c27084e310f215940d184af053612440da80c516a110f636e84ed0ce609fc0d5843c89df1b7443784ed8492130e13f81a3165e0a6a124c24909861a7225ac08107ad092612486dd09861a22124c4c3114e19f20c2c6df09da15a40c284b5049213b42b4818504fe13bc46188c112ce2bfc40e44ef8dba09242778855110513be12486dd09da15a40c284ef04fe148433c44ef8aaa2aec2b842498dbe13b42b48185096a1b742768569030a0924277869f04fe13945f9872d0db62bfc40344ef90f62fcc46842498dba13b41248698887b0dac19e843d070509265f9843b0eaa092441f44ed89da13bc0c2874711a6149c25a88ce8a4f09fc27286db15fe2092277c05f09861e6a276c6df09da13bc0c28853096a09fc46c852111ad13be36e805f09861e3c1ed87a889db1b7c36e84ed09de23cc44944ef80be1b7427784c30f3113be02f83db09861e244288ac689db1b74276818509de21041b58b65096a223a277c8f309db017c36e84c30cae0f6c21d8ac70ef9130e13f84c2896b09fc0d5833d09a62e8c25a848e89870aa44ad44b581de2dfa21ec321085b068c24841ab819606ac14d405f81e60a2c41a805f15ee10b436e828b106a017c42486df087a21a41b5897709dd10fe155896e887b229c44f85790a76158c3848898885b1b74145883500be212457b86df17b210b421e884f12921bfa21ec3db1112161a216c843111220da124c8910e7221ea02fc0f3106a017c34686df0cea0dac561842d0a4e10e4375405f81e6212441a86dd0e02017c24a86fd04921a7c24a84ef049315a423f87f9096a)) (q (ReplayFast.packedGroup 6 0x2662137c233047227a44f38875129505ae30d89df17ae093431485f30c36277c0c689e1023609bc24a8233036e08e44f489e513ce21d40b54bd793da0a7c254c4a913c917ce2f98359139117ce2f98071009517ce05380730c3617cc4ef4629802a18a25eac04716212e3649a89ee970707044f24b35966a27da3e6c24d010e26ea30dc24d01cd129625284ab0a910a1e05189e084df027c2c540479706011c4fc82210c35011e1d68b830432004c1268085050e07bc4f3821b13d209bc0238bca84df09bc284428784322e0c00a800d0026241c4828287017206e4251c4a30f992e0e4f28223845627e412683ad044524ee11a89ba840705bc10181e8849b09344f2812f026224ea5bfc17b03dd2a1e2d8804a9277277c44ec29f13d921d6049809113c206344e4424d93d60714098824d024e2782128c22104a1186e0e089e8849b070403f89e9043f27244f682eb043e023c5b089e3049a07c40f98b8313cd07060e089ea84a3144c12843af810a2b3411e823313ce27944f48091098e0ebc4f945eb876e0d3a2d6c07500de086418585ad092a141c4f180210bd516b6037893b00422f2a294c9ef060e14a20c6c18d095307144f5418d93ca063443a838b80fe09044f6829f16fd06361af89f713ca27e41c58b8703190e2e4fb8513172906364f18a87113905ae0b58b8c808f011c04f89c8808f05a40c084a913e227dc24a808700fa0084023893b0b6627cc05285ad13d207cc0c68a87061e0e2c1bc41df843607cc126861b03bd23e647c89ea979727ac0de89e293532e1c4f14223843a088c4f489a913cd2f061d6859708c2114a08cc11902362dfa5ddc49d13ed2ea609189bf13bd0be617c89ea972b27a40e689ea926308ec1d9893106f2005c0f786c503d12e2e0f9824e8a53125c54389c30a5213025c4c9ef0d730e2c35c4b3589322cd21d7c3af09322b344f3816b169e1c4459981f30b62278c5f6838b13de24d44e48b87839627aa5bfc0e713bd2d9614f89de96c306f44f54b5d8232039a5adc49f060e0e8c1a34b43810a28be1d58902905b09f40be47f389ae098c51747cb8f960b043f947ed905a0b043f647c9858e0b2c3e44b41858e1f2a3a4c50703ad1c1e38387488c8f023c0a246418c8e18c40608640967f0c1c4e148db979a236a59ac22b13312cc60038340903704c415e480f816e03ea3ecc7d90582203a3f0c7e10582206a440c5430a722202597c1a3070d265e19b89971655260e20d89828d9f136c3674b1d8ad20ab258ac4d704c6147a587c2a91671174600e84c511de17442dd472189a6147a259c4730ac612cc3908bac95f314ec5eb4ae586c62b3a570c35f08092b0e1b18b78950f278c24289ee950300541f488c1918210da51ac1e3110928be0cd821084f709ec05e828e82cb10cc0b249c7965a18524dcc9b910a924f60ab8468872726e4024409b81360e4c49e49bd82422e2a353c4bd0d4d109e13b855d058e262c0c08426936713fc28f49a58d2212fc34a499389f6147a4bfc5550d3125f62ae82cb0b2125e652e8a2f053e2a024bbc2a50e2d25b616082ec92d32f2421b496789c22cfa4b0c19f09b6123a3fec3b90ff9256e15681ce8ecf1c2c0ee87669293005c0078884849b093430449438a9e0ada49bc22711da2baa061c0a90236030a04ac02f012924ae01b899288df11bc59a4915807a101247ec4e50999209626d882489b3136424948f384762042418c373063d1f2e41882cb0f9523be044804691b3141428483b90aed235e11d81ee91a71fec2bb48d1883a09c2161c817058622ea467c2410a15015e00e8056919b109407e424d91fa0932461c41b080d230609980fa914f00c406c489f875e0c541a7489d89322e242f785d1098100264a1834700122452338c669028218e231fc6710d46050431f489b89a6261a44ac4d70421223e5a08b8a888311041d3843691131b7c5f2899d05f5220e11f8506910313dc256403f807e06b243ec4b106b207523afc5810ebd21ee55b840490ef0d7c0e84875824e2042439cbd9055621c655981ce90df099c17f486d893e12645434869843a2f52432c12701462d12430c12701f521761d0813490ab0e6c185834090a7116408f8bc0816b02d4568437781360e9c1c7806500220dda428ca59053e29f206fc3371745000600080de909f03041fe484984f214b2422c4d704ce147a421c065042d20e6269833716c120de2698396906b136c3684833811624da0cbc4db032d05262c089bd0292219402d45eb92560d02001c5eb0b6e011400181b084cb0f2c1bc425584ca095404248278ac215ec1208bf4904b067c5d64823883611a2410c5650a06166240fc9210b350a4626982910b39207624686b516a1204605189ba900f05643fd480189fa25823fec23515f11fee16b82d501091fe603f80810a15025604a80668f9b129c2a447af82ae045a3d6c4fb03dd1eae09381028e931d24419445192f211423d4c1f305d91e6e269848e8f1b298c53a81f514111e265228a0903f229d23c0c27f05311dce09881028ecb0c3c00c472d8e5a1c3a18dc31b06ed1af635e889c8ec30904287472b8e561d823aac55d12fd1d2616087f68e8f03c400c4285850a2272383c2c70e0d1d1618686188e7f09e40be473994ea29140f98a628e5b07743b5472b83ba1fda394c0c50031) (q (ReplayFast.packedGroup 6 0x12e428a4121866e10242a18ba281df101c1ae840a810f04e422940758d7a163a036c24115f5011e3f082c70596197a00dc01b14c207dc521401b83f207d45204005846a23d2001c01b13ca070400d89e502422724001807500da021c4f4821b000a279c4f88ab30b5a12544f989331711006e1118002800b000c10d89e7044227e410e8ac113c9000e03680a3000a04844f0800313e2011c5e58121139203bc4f4806d010e01ec12686090b6216e42f885fd0296279c5e9801b13d9052e2dc85fd01de27a4002800313e201b40438ac113f227dc289824f03e205d2001c61b13be01b409083a30742028c4fc800313e9048e13f829a800b0594002401b82d2077a002c12313ca03bc4f4806d010e04844e48b110036008c010800513dd048e30d89df00da052c091416580da186c4ef814b82360a1a091c0ef13d2186c4ef812117622722077c0a500d900164f1816d00da01ec09089c9000a06e424a80190eca0c344f985a713e1038e23180ee81431044402406d82ca038c4f880a10296279410e8121139221d40368b590b6a24d41a889ee80db048c07189f107520934042824100da27b2091c9f901c627c41d481650142052c4f2821d0242272443a824d02462cd44fb85f90c4e144c24c83af04a213d416489ec82cb038c4f880a10296279409089c910ea09341cc861b16ca27b456689e702ca27e41a889ef004601142d889f7166612645a7416582ca27d40a589e50c362d943f189ec82cb052c4f2861b16ca27b412683a5073a27e44f982411689038e002824d02ce01cc071816482cf04844e480a110ea052c4f2821d1776168a0b2c0a10296279410e887502ca27e41d1816a82cb277c050814b13ca04844e48875049a27dc24e88690c0627d400188f30be5052e0a5823713ce08fc4fc80a110ea04844e489f70a262d844f18119098e17e44f985b50d722e320a5c24d168a27cc0b2814b13e10596126858a829709340a5834313e9052e4fb80a1024227241268085075a27e424b82211752169a08cc21b171502864f489f7170602841268499093a27e44f882350c4502865c1814b13f2093408c899d010a279c0508b4f166616c4090804b1391046611581211392093404183990232168c2e989f08233048408c89c8829709340044121972a2e1c09089f9013e09340a583a9010a278c25489f70a26086443a818d13c212640b381b10e22263c0f985f913ce17fc11c89ec8243027c126814b07520214002823f0482279409089ec8297027c0c689e1049a27c40a5816513f20eb4042823f047609044f289e713da2d3c4c785f917a626a20b2c9f113ee144c5c3835f0a51052e04f89f7049a127424b89e513f208fc4dd412390ea2c9208cc24d0142023c4f0808702322afc0b1411990ea27a404782f913c1028630d89df10ea27a411882f313c9011e1a889ef139209344f28223008e27cc05089f9001227a449a85b1023227b4002824d0243038c5b24119849a00244f4887507520904408808509962afc4f083d3017227d42cb8b0a8173047c4e540a1808e27cc4f289c9075209341cf80a1010a021c0518b3502322782050c9f713ca0e7c4e4824d00f60ebc4f684c713ce08bc4f48875166a01b60908b5d13bd011e4f2822313920d444f7802313ee011c4fc849900da02844f4822f13ce2d3c59985b1009102864fb89e5093227241228875126a144c0e885b10b72060459985fd169e07fc127406d849a01b2023c315049a011c036c4cb17d9011e4e4835113de093400489e9126a16c4599823b13ce2d3c24a85ea8013029449d4003849a000c11a84b6800727844e489e9000627940238009043d011e1cc824d0012165c229824d157d000e004807100e601d4126829f13da1884174804708ae253c0a5866b0b7e125400140478b2e0e642294009847e090444e89e4800b005403689f1000a0e641d0839b13ea27cc219837c800b186c4ef8047014e093405089f5024600144fc83b9010a028c29f89e1177e27a2002c06d13e200144f2849f014227d409180b90c36277c0238009023624e44f04123800a279403689f10c36277c091816513f2127c14f89ed0472279c5a785ef0c262c145ad89f3089e27ba0b2c00507162792091c00513ca186c4ef812313f2090444e4123814227d421989f3000a279430d89df053e27b4263823913cd0016002823113d221d430d89df047a27b4090826e81df0ec40b24005814227d405c861b13be093449c83ab13c2021408d809f139201b44f88047000902e612680870685028605089e50c36277c09181c113d227ac43a81c5037a27244f1802117a9028605089e1017227a403689f105ea27e424f861b13be011c4f580ef011e0732077c1230011028605c89e901de186c4ef824d01420a7c47c89ec81df186c17989de814303bc05042f384662272050c0b913d2028430d89df049a0a7c4f689eb05e6056a17ac0b913d208d43e6861b13be048c137c047014e2c9a0e6c1cd139105ae24f8008817321d430d89df024601b44f880471776002205bc231037101b648389050c5201b44f280b701721292036c16b139218a424a861b13be0a7c13789ed13d601b408d89e105ea26dc2f9c9e7169e2ccc543426f8c36277c14f89ed008e18a424a85f304de09344a585d313d1252e0b589c90be618a424a804710ea) (ReplayFast.packedGroup 6 0x204a19dc559014215c2172c7cf105a1c7a168c2e504fe05cc4aa82bc852302fc32b897702560f3c1e9815c851f01fc0f4810b85a22f9205fc0bf02160a3c1e78559052220e42b88653131d0a3e05f810b176e0cb419d83c1070e0f4c44d84fb12aa1b7c41c8291113613841e789470ab2194c2b8410b817e25741c340bf8caa02fc37780bf0e961aea05fc10b017e0f3c2d38188817f042c1e782770ab20f1c24a85110c8213042b885c5051e103c05d80bd017e0a344c486ab07be060c32743df8cf61a8434d843b0b560f7c563464184ee1564146848312fa14b22d3c59d16e204e444083e3069a11320fec59d05ae2642085c3c703fa1904363810b0b3a2dc415f813913220f3c4b5876e82171c0c3bd8799167a1d8c0858971079e263a085c05504da0b3c08582fe859f0b44167834283fb19043198641078e07f42ce8b71057e04e44c883cf0cb2169c191876d15da1dfa2d3c5a705de1dd232cc92f0ca710443ce41fd8c8219640fe83c70c822f4432941fd8c8207f4208898483fb07f4242892e8c8319044c5499185aa0d0a4c7c7990ede257c3c7464184ee19041474985879e1e724bec3d9031125a626c821092bf2e5c163845905dd19de163867692b31fe4173494f80721eba4a5c3510961251e3cc897d0ec5250e0a6886e8fd32cf43f4493d82ae017a2e7c07f0b9d24ee03e82728a6714cc0e84935846a0752198c3310da9245605880d48ed311dc20283e507ce064a384c54508d613340ee87090ed1064e0d281930031124617e88ed08d111de24885430809073624881cd08ea11dc068491180f6020c1eb47ff960e2ba41eb471b8e3601543ff490792fe2a2a050c0a1102513665ed821282cb2e7c42284d902c91a1635084110d091bde19586f68b270034033454f914210bc2c940418a9e053417f851b00821472482c3e312d119065bd81870c81097612e89930109240e2a7858107c6152247fc4af0962150c23d847901a223fa2b9c5430ae603ba47fcbfb06a2102247cc08f12650d0e1e08af281a303441a148f78266114a47ac915080d0d0e064801882b305641a148ef83421e04471c0af01a91b7e36f888491b325dc32b88d382562c0c0ae467785de04ec33b45f3819e17ca33bc67708d117ce2f984068a03055c280893c9193153c362489d8a7e017a44ac93f041d1fb646c85988c4f189c2bd41a788720afc128419588161fb41f383e5034e065400c426184a60984042487591fe166a434c5ef0a111eae4c4840707ce1eaa402c4471009216e2b08627044d214612781310aed207611a84a88f0f028c0ae42d38756166a04cc44305a501a604c806884d309a429244dd8aca0bd4469423983de235c11c859889ab135458d421589ba2b72030c4dd00c20852261c0130985180e365826b0c051496221857a85a71e1c297853905a609442cd88cb086e2b7429284d51261204622184688f571eac08b480f824e043c0ad432f865e1012394c0cb0e51202e0528990900b14242cd47fd860e0c923f6c7c705351f362a78adc8c4709fc31147c991a210745dc47c78a8e102a3d4c2c10f522ad23d8c06109ba085a3b2c85114551d26067840b0e23151c14c46cb8ff60b2a33cc18105e519ce29c841f12b119ae5ba821080070154001465f8af60b9a32ec34b055d191e1fa826e8c7b0fd401683268c5716042a4862987d60fa400c46278aee136423442b982620ae4407462385a60af2310ca9110da297230dc003142e07d450d460991ce23a425c88e0888b007c2ea43b1888a0ec21c9c13500460e4a301c2fb100e0c0a2f9c54707ca0f9c21f895e8be3258c1bc81bd17c517be03e808102b517ae20d8b2b081a0f9c069458d831e16322f2c6890c7a030432e45b985821f1a2d6c4eb1015169e3d886cb02821dd2114cab3041d089611482251499168e3e487ec89b3028c26c459782722f021b7c37315010cfe08d864684cf13744884005814a0012115c2671129007600e88ee8293043c11540418a7a14d42568359095e0cfc020814916ee131c1b7458f89b62d7a2c5c74903a9025e04b8bc482db10cc0b6405783ea015a2b9c0cd018e1342164cb710592167229fc4d7121513b6276805e82f305e429c8af48a5309ac0a983028a2b11244814501935e25ea27ac9950d72258a276c4dd16e513a62a68b9c89b30eb403644b78326086a254c23f03a9129626d825f1309127e1cf8ab30579118e5338a0b03ea29e2222c4e509d6238a1d8c8e709c623a2100c05504010ebe1e78422829713a40a5439f847a06e2172c13105c90e5e1b9896285970b2c2bb438b85a60b2c3c3437d84ba0bfa1a1c26b06050be608d814685eb159422285010af50bce19a84d885970bf417d87fd0b310b2611e88f0850f01ec47b4071882a18542f28b2d0bba0d040398071028d09be1d084590682271c20a42518aca15da127c62b0aed0936242804917420c9a11dc1dd10b508de26b8942845f02bc07e4035806a15ca115c0af024e03f2111c9470531087e15d8430843b04e42ce421b92ca12420ffc4d7033a2ff20fcc25b1365077e40e86b512ca2d441cb41cd8922151414d41c188e623220dec0150022034a0d8c23f17b906361d38b168037006c5038a0103e628120b5c16b0d2d05b609984ec82d71a3c208867e82cf19cc33c84110cf9059613382fa8297))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3a05ec4110f15002e0c180f503b2058455c86e3097a09dc25f8b21131600ac05e8181030e1ccc005883c830f15ac0208565032e11cc36b81c1065a0d445c784ad035e05d41d682a1160e0f5c15f80a3110a0bfc33082c10ccd058655c841102c21bb20c1c0f50082061c23f87a313162c8401586f102c209ec41f8735001701544da8183070a0c2400585c7064d061e07a8041030d076606e8257066a1b5423a846b05e6060402086fd07920eec07a81a5058612f44c587c10e161f7447e86db03b21d9c36f8776858706044c5870d0f861efc3ee870884af037412b82678ab20cdc21542578caa095c2ac826715722c844c586f509ca267c28b8bf9059a181c37183f507121b62133c277142619fa12bc0410f461bc40b0868683ff2ae42078266830f061c38687850f72095c3ca418784ee262c0ff8187090a1b04295873484cf1adc35f4257979e1b3211bc81f05fd07fe4438a130df5069e1df83d10ff613742238821157d03d607a80dd106a026c367419d80821a520cbc04100b906561d583ad0cbd03d607a8197034e065426d8996832b08dc0ca83c5008215a442c819d03fe0c8412b84bd097e23141c14237883615943138447157e140c410823d042612c42a18351165506561e284430329069e0cb8237034e109a12bc041116612ec45641a7834e12fc34841a781ea010445288170de2050457681a708b9065e0cb83c504ce095a0cbc0f5008215a406e8825106a25840cf809b0a6e065c129892105862afc3f681390af50b0e490853700822c1c1d5857a84bb1ed4208879484af010402e8ab88243139446e40f581ea048411bc33710690486090842683ff106c5b683e5165503d6090856901ba067c41a809b01ea065c1228041046e095a0cbc20f1566256a07ac1ff077e0f4406e88350242065c5a884db033e15a407a8527057e091412bc04105da205425e881683ff037441a835f0242136c2a6804116e607fc11bc4c1097a0b0a0ffc0410aae15c455d81ff097a0b942c841e196421e8a0cec04d06be17aa0cac963074e17c2090c82501bb01044d240cf86c60752063c3ad0a15017655d84bf0d090106090825d00ba0104067819506720cac0cd870080830484020805d078e13e202ec121079e010412e84d7078e0f4c1e0805d046e211406d80c70a66242c3b0805a818f03743fd850704ad017609082630082097426b8569033a0174293818f156e03bc06382ad0b1a0cac43d83630eae242a0cec25d024215a426b804104c60f1c2678527033a063c55b83d3078225a455985e711ae095c0f0858d06562c740ea836301a61022267cb15024108ae26b851e842712c45fd84af06a21b72020c3c7008104f606984cf00310106090825d09ae0f4c2aa84f50426211409e822b02620102115c26309ae08ac26c87ac842704842b4855504c6097426b821300ba13ec2ac818f156e03bc063858d065618dc43d42138aaa04841e9825d0ad215cc0ce8bdb031e2adc1e9826309ae084c4b48b7509622fec1a884048ae7098c26b84fa8aab0484464825c89eb135c131819b0fe613d45ba83590962255c58d454f84c6135c412819f0da2163c55988768a67095c3fd89428a4f256c559821083ff1a2c20888a880bb01740ff4507824e21ba27cc26309ae13e43f944fb8cd6256a27ccab3033614ca27ac66b03a1084e13184d7042e084c0c787ac89b3003c0c788428457135c26c822a83c30b6c07ac015001a22140f080f50109095e26b82571002147a06ec0dd108913065a087ca8243097405084d30ab20cdc5648571081e195435b812088b70ab42c5442b8c6e1da2050c0a1084f1a4425d869287bf1f4c3988bb510110e1e44c843b11450cee152829085cb0cec172437d866e1da206ec50f0ec201fc06e433b92be109c3d94123834602bc09142f1923a1e4a172c829082216b2164c26d0313075c0ea8507047a0bea06ec15d06f902fe15c813101ba0a62050c0a104ba02fc21581fd09ee15941648573095d02fe1e780a104ba2ae420785f304ba2ae40508839017e1a6402f840f0ad619540c48b69121e02ec4c4840707b2212424185a30a9d06263ed874b0e2502fe12e8ab9081e0f1c050805f017e1a6417280bb0caa2da40c442e5881a2c343d541898caa20e43ed818907b2262c24185f48523033c3a4829904430ce419586188197032c0d08191044104262588bed021109761e7816681970a5c14e80cb0c31088639486190531059e2b4816b157104f612e84f9130d04361368717060604ac17384fb036e21f2084c4370a721b8205fc07b00f201f40a982e706f9028605f8b2f017e0a44050810916e2167409c856509de0d0a084c3cf09ee2dc421c85650ad20b2447f816b08b61a3a050c3cf01421bd4084856912e2103c0b3816a82130a4431a80a1879e15a40508109081e05ac0b38698821325c45f386a281430a4409e85590ae2103c05083c7017e0a4408480bb024606440d084e68213042408686710e3504f614882e5027a2ae420781670c7e011c1774167972e10e427a8554827b0b941488ab905e204f40b38aed0b721f9a0b3c2c10fb210443f3413d8ab214445cb82c712be16445a683a50442024c09e83c70bf615a40b38683179e231a178cb5705da0bc416081410fcd0b96148833b0ab2011c2b882e515de103c21c84f50a4e) (ReplayFast.packedGroup 6 0x14ec5788043078e09b44b7871711b2054c0f38291021a019c164836302d62a34050878d0e81010e152805d053214ec57882830706068430c85470f02064409080870086059c1cf81990522108c0b5822f03aa013c3b9843706e60f5a0ccc121054a017415c829882cf021c2a2853b0696215a090c2a500ba066414c853b15e20e0c0d086190a8e0484148842302d6059c18a8349045e0c040a68453086e241a117c25904d6021407683c482cf108c17d81bb045d05762a2853b06960abc1d6885682430a9402e8199053214ec57882830706068430c85470f020644090815d02ce06e411b822f0e8a0d242048b0702d60dbc1e2423790c20c02117c1c906ca0cac0b5876482cf151429d834b15f2215c0dd82f482bb0a9402e82990a762bc42a384230442102a090c25902b90316433889317a2238203ac44b045d0176152805d12de043c152805d0e2e25bc095878680bb0e0c0cd816700be0e0c0c881670e52017403a829503420a942a880c50b0218a448b8301054e010c2b383fb086d03161528167018a01d43b982fa8213138c090405d8706059c0cd805f0706059c3178075054a08dc076805d021e0c04021829305ce08f4084423782ce0cec1528b390aa20e0c0d08295018a18bc0b584230332134403a819b089603741c483c9138a29ec55682370a2614e455784a305261d9211bc34b0c1a1cba0b3c3830342059c471422f87922a2a101c1d509560d920b3c38303220a9409180c902ce0cac2028203083e159c064838303220a940b3812300ea0a540cd822f12060c74482843701ee2432117c22f04cd080e064838303220a940b380750346066c2a882670b06080c02e81fa84070e0c0c8819b046d049643f864510f101d61c1819b00ea017c1c18075067606ec15281990406268c0b583c501da04943b241ab829a06aa101c0750676108c10180ed122e0c9a101c2a5070601d419d842315e2068c59c819903762b5c101829b024a0bc403b829e85e3094c14f429b8676108c0a681310b79080e03a833b08460a945788ad705e101d61c18075015e10fa03bc077021612e421788b082170e1c45b407780ee12e44504077870e235203ac38303920a540d08551002a0354091832b00ea268c03b836480eb0e0c12c82030706068400a80d5083e09640918551052a072403b82a5081e068c0cd80750b06042c0d5c589018f132c26f40778696227c18c856700ee152203ac01501aa0cac0dd825903920a6c2b383e7018e24140d5800b076201d20d5c44b03560ec41e48ab08823145c45c43e7863a1d5c2a443c98d7a22f203ac8bd0aba01d21e2c44b120d0e263ae87f5167a23a21c2c3ad160d0e0e15282970a762bc41bec0dd0d2d0cd65bf820e86631d443f488de80ef016c22a807708a10c9e15381250b790a3e14b81d3050206e2117c2370b0615440bd810b045d08de147822e83d31fec11b407b83d207b403d807f010622220aec15d06010bd656d830285e71c4420442f192fe2a3a172c1c315f10b3629c831e85870b0c24c849d15110b0e52a849714bd0a9e1538302853f29fc516829f14b50a86475829c82bb01ec03f815c853711e4258892d063d0a4e1208958850f075413dc39f05f5099e18188d305f509761d5846884a7094c45242578a8a0c7a129c64b1175021e0418b66808704e40218086849b08d4284420b9512297c24e8a90807b00f414e4201802a03ea0ffc23f0b3107be190883483b3110c5b741cd850e24fa0d4c4d3159103a60d4863281cb039407480e6838318ec463866e835715642b641a78b06227202bc08900ad067623a833080430084126403d807a23aa0ccc36d01ca0a0c14c406180c21ec412981ee830f02f4595417f96e20b5449c416781a210fc14e416182d6108c546414f91de05ca091c2a50a8e0f9c1f285e281bb002c59440bd86720cac0688ab7118502c605787ae80bb11e41a5832907d220c2005c0dd04ce002c0b340418aca02f2005c0410016069c2ac8571081e209432a8b21131602ec0c086d7129e19a433b81610d31010602081a3030e0a6c06281ab04362d444b28aff034e06d40bf805d1572103c3348699172e10e4234814f11e6252a020c199030e2bfc0d1854d033a2ae40d38473104a01045d685850536035405881230cd219242b2840f0ab219dc3f08ad4834f067425e869283330cdc4c18b2b039a03241f28198834b224439a8b3d0fa9065e46f84bb11c9061e2a2828105062d442164183841626c207ac2a50aca0bd430140bd8a0612ba020c1a50381002e05e800b008212f432d404180821e8a005c0bd001603d455c840f03061b9425e84bf008215a437c874f03fe2c8442c80bb17ee262446240bd808202f437e81870f4612fc3cf4187817a07fc00540bd8caa002c55c840f06fa03d40058ab9030612fc377840f017a0cdc36b81810526103205ec40f164202ec4c4873d108e02f444b418380161b9407a80410a4622b202ec6d706ba0582005c04100160f140c18ab900ba0bc425e825c8307002c1e28ab9131619e40cb405d878a010437e805c8017061c36481870016060c25e8ab90f42103c0ec80f5034e03740b081810efa1dc438282470401061e0c184bd0d262ae420781d9001603744ae816188e6159436b83510c4e12b42238503157d02f602a8b908017002c55c80bd0ca6)) (q (ReplayFast.packedGroup 6 0x1ee00b804305be01ec05080c501b6066c05e80be81b701ec050804306b2056448885d30b1502f605e8296818b010c02340bd8a7602dc1ad858681430d2c03dc01700b600f406d80c5014201ec4d0819b0a7602dc1b0858680f7036c062804306be01ea050c015002e2d44148804301ba0b7c38383b10142066c05b83610179031600a801701b62d44189803d0522010c06e805b0fca1974256870713420a5c2a983890302267c06240db807a0a4406d805b01ea0a5c0d1815f01fa049408a8586824b00f406d80f5052e010c4d0805b02be0a440d180fd053202ec0c0840f008e0494480831e80f7244403d858a824b005c00883d90c520fe409283df135606920afc479059a12b208ac5390a6e0c7a07ec04301ba0ec4383801705be03d454b89a111b607b41c48a7117de1caa07ac54704ad036e02d831d01ea1f9407e804f01b60dd41eb40fd874e2c1c488858a81eb00f41878749063a0d9c02180dd00b60b7c383842d01920ec454b8aab11b6249c03b40c9861e1d2418e84b10cba12b414b8423037e06ec10140bd82d62a92050c70701fa028202dc03d019600f402d80bd076e005c4c080c901ea2b3c57885630a1e0d6c49a40f5802e235c3f9804301ba0c5c16f870702be03d2064c05b0696141205ec3150195016e02182df0192045402d84d50179061e3f588e1167a1d4a0a7c3fd07e60fda05ec0bd161e141205ec04305be03743fc8707017a00f408a80cb002a0c440af8102817b00f43a484230179045606483c7007a032c1b980150ff2040a064c04305be032408a8af10a7214ec4d08297032207b4023815f0cc6053c324415f886e0ee447b414f95ae25fc0ee8a6e822b053c4d0819b0502045413187f30f5a21c208ac043007a06542f9814f1342151c29d816b168e15140cd82df0192016c2a88961030e057c0e7823f066a045437580dd1031057e2a382e5135a10dc0af4187870a075a0a7c043029e0b7c064805b0aa2062a0a7c195029e0d7c0c34197846a09ca0a7c04305be032402d803d0aa20d940cb8039075a00141eb814f03ae028c25380cb0c1a0a5408b4187875a061a0cbc81d0a1a24ec2c54195807a0a4421140c9807a032c1d98b7d008615440648297034606542a9836709c2011c2c88b1f1161065600880170c560dea064c03d01960c3c1d985510a8203240c3818b8a3216220c3c3d7009e0d92064c53b007a032c18787490191053e258800503a9048e1d088f880f70294139402781ba1cac38382df05160a5c52482750906009c0fb816900f6062c2ae85e10a5a0f742d040fd81ba0ec438380fd1602224c03b846f10cd02de0eb80b703a503f606e83b111ce2fe441740f58792112c5378aef0e5502863f5827d0fd605f43a9407b81ea1cda01ec0a1029e00f42be804300f6268413a804701ba0ad4332407b807a0f3c03d81a30d2e1a5434882e10d3102fe06e8505017d01de03b860880f7010c05082a1009a00f40eb81d300f608c455f403d81fa00f405081230445057e546805d15150496092888c81ff122402e8aee81fb03f405088ef007903f607e80430142011c16f80bc81a312e4357403d81420a5c01e80d081fb028421140d18a8a10b4021817305be14ec0af80d10b0e011c0b58a4b152628e455184850381034629d80c995e2108a05ec16b14f902860ca81910342028455b8186814306540508191034202f414c8ab7019102f62a38295080d02861b180bd032a064413f8583008602840cd85510a3a075424f81b705a102f60ca841f0086066c05e40c981a20cac20240a1814206540d0819101fe0a6406480d1156e0cbc195899501fa048603c84b481ff0a5411082f28143065c14c80c9008606540d1819b0322154405085830b12034426f82d100fe020c229839701f902860cb82990192010c20f81950342068c0cd81910aa203fc05080dd0e0e0f2409040ff81fe07ea0cbc221032a0a543e34195852e088414b8547080a059e20f837c82b301fc03d858a82a72a8453684c7154903d60be87d681d71c1c05fc3b1150502f606e866504fa0374023865102fa199203dc07f00f209ca021c2a5008601ec0ac812d01ea0efc3fd82fb04b202fa03dc2a500860e0c0cd81a30afe154403d8529025a02f407582d505ae132a096c717018f0f043fd407b854a010c03d85650706066c0c881a30aa2031c164857f0b12137c143825904d602fc04084ca817f1fec042824d05fa04b42cd407b80860a9416582d705aa0e0c0cd819100f6188c05f8529032a1b2a075c0430706066c0d1857f0aa207ea05fc2a50706010c0cd819100f6188c05f82ca818f013c0e482f50ff60bea05ec2fd05f609640d540a186de006203bc197097a12fc46e405d80ee094a021c05d079e010a02ec2a50086154402e8625168e0a642a0869e80bb02840d1819b054a010c2a880bd0eb6096402e80eb018e2dca091c1a111c5048657786b2817b02840d080430322238c05e81231655028602182a50aa2217c0b985470a8214ec2a28281030e017448a804d01420a940eb40a180860a94050812105ee1242090c25905fa054455f40a1854a010c0b9855110be15142a38281030e14ec2a0805d122a013412c8245051e0a9442f853b15e20d5c20782af09c22ae4208405d92f62e143ad4043854a0e0c0c8819b0346068402e82990f02) (q (ReplayFast.packedGroup 6 0x28cc02e89d30052294c003801d06ba296200ec089020a115c04f801d0b6616dc5b185bf028e214c08e8a5b14a20eac5f488ed149a015c527405d805201661af8a528053001c22b80290112022c4e98a3306c6119452c8a5b06b2295406e81fa8053001c0148a5900b228a41b1810508ae274c2338a3300ba0be202cc02914b2001c0828457015a04dc52d805913a6119c519811f028e017606885dc80b3106c06c40298462001c207850100520414039860f0b86017402c8a5506fe0e045f68a5680e7041400384570b7e0be411c405d860e00a422b897310ba0d141a0885514b6125403983a314ae119452f8a3305f21fbc2ed81f116c6001402c8a4f06fe07d44988a4c800f25cc4ba805d1732001a0bfc01d011223ea003c05d074e027c1eb800712e625d40bf83631755017652b81e700ba29620f3c1e714a60d8c1ab89d314aa0e6c1c9405d881e001c02e41e7800e0d740bfc05d14b10366056803101b103462da82e28123116456985d480db01b435386a880db12ec068400780da05fc52b8091132a001c3c8868c812301b4529817f14ae0c2400383ef06c6107c4e98a5d004228fc0488a5712e6002c33e838106d6280c34e8963089200da048c1eb0122258a0bfc00717c205fc52c836313a60fbc0368a53000e027c1d38a5d06ae29541838021147e0f5c0f3840112ea005c013853f007d07ae225897f14b505fe00383a700da103c4ca831b080904a609b8a5a80db1ae4036409182662432036c007013e0d4452a8a57061629741af840314b20fbc005806d07ae0eb452f89c3138e105a036cb9b14ba2b3c25882c3001622d2003c091041a29541a883a902fe027c5298405132a14e42a1853106b20d3c4e98213000e2b7c0948248800f14e42988a2900da001c519406d813e07ac036824994b615dc06e83c8841b024452c83ef041a28cc1998a53132a0c1c1378a5b07761b9a106c09112ea08341c8890a848b26e400e420d932a0522048c37f07de25d41b1840313a6294c011824506ae29543fe85c70b7600740228a0301220834527424594a60d8c4e982451465001e1bf83ef004617542d885b3166e16bc19280070bd90916047802306ae011452a85b30b5e1ff211cc10f146508de01380d681b3009c06c4231937e28a204fc09f014a0752117c11f023a296c2cb8a508453158411388f10b31088e0d980c484430afc2bb85990872138422e82eb0a2d080e06e85e48403071c56741ff888614bc29285770262090412441fb90ba183c2e08418820300bc080858883ef009c3cf41ed884a112a0f3cba308ea2f820f1c39b16b1077608b80af114d075e01382ac806f00dc1ca82b683a72cdc59683a116622ef20b8c4c302e1072635182c70cd90706338868e8377146c49b41ab84662baa0d4c013001a06b20d2ca550742296a075c40f0a0205aa035c0eb044d01a64e0806900d6075a0d1c5e501ae186a01fc1ad007e18420d0c67108bd033606683390815067601b8616833700ec0d6419983c625220cbc07f0102143a0cac6f710f502c60588102809316cc0244191804e19520c5c0270f45061e5b588948307003c25b417f87ca0cba0bec67315e905ee0bf859c82ef009c316415f84022f8203bc44100ed02c62c980b1020505762c4853d0f350566099808482a7130c0bb414f875a0b4a092c1dd022b05f44b384cc821700dc0c141098afe05ec11c40ff8abe22d207ec2d701f503d603f808105ae2012075c8270a11036e16c8342817f0cdc23b4027817e009c05f80cb96760df202ac7371082015437440c984520742062c1b9073e07fa05fc2a906f902f65628b190b310286160871480f704cc2bb407781da0212033c0a51212213413940618b1211841c684368087147c254858a807b027c2c54027804e0f3c0308173008600f40d180270afa03741d88505152201dc3498669176622e2030c03d004e010c16f80dd0a0a15f4075403d807a010c030827f0196268416881b71076020c467837080c300f4065834b00862c3c06e8061052e2684033870705be19a432488b9048e29ca033c1bb0962246c0cb4061807a05740654027807a009c13f89a100bd0176567816a80b7020c3e24027807a032c02e80270336098c3f98b75039d009e02e8061007a016c148804305be031401383c7159e2bc4207853b0ac60a5c54181810cfe019c03d8323029d01ee45582b31161019e03384eb1095019e39287d1167a218a030c32d0351009e01e804305be016c00b81ed018a02fc06e8187004e0c84187830d00ce0184050846d090e125c54c84c714d5019e16f8aab14e22a7c39580bd09361642013c03d0086016c02e80dd05220b7c062801703da02fc1e9830500220f1c16f818700ce0324030807b014211b406d8323090e29a42458a0d0302009a06dc803176a1c9a064ca9714e22f34580872a817f0a441a580c902d6108c0a940bd8fe202863ac8b3d11cd01ee44584eb1125018637f87f680bb01ec194805b00f600f400b8061033a028402180c500ba02f40848330817b010c02d807b007a0b7c06280a100ba03741d880bd06ae2b3a05ec19d017a112c05f8a9d154e2a5424b8485090203fc45b40bf84a6138c085405d833a0b7c55580bd00ba112c55440bd86e60fa438c843680c3066c03040a180f6016c01e847906520d2c0af87e50191) (ReplayFast.packedGroup 6 0x14e421b89bf024e028c0d880dd116a0194036897880cb2fd40eb4063814604ac01280650482018c16e40658256019411e85250a72110c1138027004a10dc44f82ad003b001c06e801d11690196221802500ca0212014c3cf004a110c0148437024e14e4127801f0a4a03cc4344029888600a42cd822701ba22d41e7858110ca0b6427486510cca08ec357406f82220732032c0830bde03cc43a4029879e0ecc2848443104e13841b3802880c703cc0ad402981ba2d4c45a40258052110c01281570132054448988070aee218400a83790a5e16045cc40258052110c04c802500ca166c16b80630ff5019601280990886019403c8063879a018a032c06500521fec17f40658886146c052800909ba03d2012c44300ca2d2c2bb859b046a0294012406580520f443fd402980ca110c04c808300fa02041d383bd029e0eb4014891280cb110c04c806500de10dc1d3806500e601c2032c0ed00ca0b5455f407383fe0852038c443013201bc21b8379002a03ec430807909ba07a2037c53907d603f42bb40659696053c12a406382be244a02ec493091a11d40c94059943e0a742f2405785861882028c16f086901260b58a20805b09b40bd83028053197c05880258a7201da011c09503b9008600b80110359007e2218525048215da00ec86d0415001e0118051000e285401489d3003e01240038a15005a29641fa802913a6009452b8309003e29740108a3f003a28cc04f85af064a0dfc1c08a0302222f6a016c357004500a61ac8023803a28cc1588a29004a295c52a8855000e28540548025013e25cc3078ad9177a26f452d8a510fc62d2410f894505761654084401d803a047c0128a57000e28540118a53005a00a402b836306ae274c52a808f008a16d40f1405794b2009452b802314a600741ce811f005201944e98007142a0fd4184835904de2952014c06f0052274c0038a150046294c016802514ae00741ce80450b6216dc59685c1026a29541ab8a5908b22b2a014c02514ae008c5298309003a001c50a835906c629543238a588047008c0978029004a295c00e8007142a027c00f808f008a16c459680b9043202141d4885514a9008e00e8007142a28a41af89d3003e023c02285b103a6017200ec02514ae00741cd8a55004601461a88a52804701440128a57003a29640038a150046274c00f85d50b6616bc1fa830906d20c92011c02514ae00741cd8022803b016452f805714a2047452d8007142a027c00e89d3003e023c0398070803b016452f805714a2296c04f8063003a01ce112813317bd018e4b989750116024c5018101149d007652d805914be0ee402b8a51023a014452c809f170217342ef8b630bfa17640448a03005e0074082806303e204cc0428235058a293a00ec11d17022d8c2ef85d90112280c5ac8605003a293c1af8a5d00e6294a044c11d000e28540838833003a05140f88a4f05d2001202cc05714a208b408e8007142a01644e9801f164501c62d485d480b301640288a5900ae294408e822d00ca274c038808b0126280c5278a5d00e618045968b3f004501ce0128a570612001c50a83f5005a18f4192848506fe042c51f4071804a295c08e822d00ca274c1848007142a0fd40168b59128218142ec832506fe0e04501802f1252041400e8a4f040a131c5264065811e16a4068405794b604e404f83ab159a00943f18b4880a3296c1ae802514ae0d5c52a839b013e294c1d5836313a62974047893305c60b0c2d8822f0bbe08640ac4025804a0d5c0388a0300ca28cc0038a15020e0144529802d004a015c1bf836302fe274a038c38f00ca28cc012835700ad01960288a53004a001c50a82b1145202a40718a5b00e229540d2806480e30d5c0124065977a175c309813480a30d74012c0251406027c1d3838f00a204140324051813e0094501838f074e0144032c06500220de2028c0251406014452d838f074e29640888a3306f211640038a15060a0c3c18a8a5314aa0fd4038405188660632012ca59000e2854028802500e628cc04581070112296c219844f14a60fd40488a290186115c0b64091822e02d2039c09106ce01cc52d846502d9024652c8007142a0d7c5298a5d07ea2b3c206800b0d1102261b38073000e285452c808b023e041c22c814706be17745298b5510ba008a039c9d30112295c0038a1513a6007c03980450b622cb435c8a5310ba2fb452a407392e625d45cc405d86a2295202bc05706c6274a02bca55000e2854047805d0b6216dc59685bf00ae04140838a0306ee10cc52d81d30461015e1d3809f06ba294c03983d714ba2cfc52f851b045e015c5278b45003a02b2039c45708c2051c08f8a5a80bb001c2228a1480af08d41208a4f003a2942011c35914a9007604985c8800f001c02e80730166101402b400780e6017400e80070292245c4ca803a800f035452d805d14b2001c52a807314a628cc1ac89d30046037404840d580e6017400e891f1792101401dc0d701aa00ec0b940d180461752003c07300ba296400e800708ae015c1f784050166034451484150c2a2cb40e9885514b62b4452b40d180ae01cc02e840501660fbc529830714b20384519826f025102b60988a5080e700741a88a550136280c35c8a5706be09144e9405d800e106c02bc237003b00740898a0280530d7c4e9401d821e)))) (q (q (ReplayFast.packedGroup 6 0x46007801108f9023629a8578805700ac590402d819a00b202ec05d0039022e003838a8113009c3ba4085804e1ef203bc0dd0e81017e2a5837c80bb156c2368bc717f22c84163875505de2d5c05584f309e22efa00fcbb3003d0136238804c800f158406e80270f4a158406e8051000e0a142b28ba51169014602e805112a501762b0869680a315840b540438afe054c0624039807204cc02184d30ac228bc0fc8af2808700e41e7890d026600e6269854d02ba134c01c8043038e2bc429b8184808708044c6403980720d8c01c83570072134c35a84b3008615d4155851f075a153c2b483cf0a9a11fc28880510926123441b8475078e24ac02e8b730e8e017c3b0804712fe01da02fc4d30a9a2dcc428405d87a6134c28f805d00de200202ec4d30966010c02884930302147c2a783c712560eb43b0805d00be00e41e782ab081e06840e4405f804e0f3c2b4847f0a2201dc32a890f12fe03e4331405186ba00e6269851f075a153c1e78511131a13244d18271159e2de40e58537174600e41a88051032e1c8c28786b901ce058c10c89a316f215a423f81df00be1a4c159869880bf029c042804700be03e40e0897f14790216262861f0bd22cb459b85f9010a02242ff85ed13f502264fe885513fd021626285e90bf2174404289cf13a2023455e40858bf204742ff808b13ae078c4ea4077941e276c2e88aa6803b2fe45cb83a5058e09dc17682ef13162b8c049801c80170aac0054073954e116451d405581ba22d4269805500ee0c842498181004e03744c587a480ab01d401380dd079e21ac03987970e6e20343cd84710a6e01343eb805f078e1ba402a895080ef03741e78089010a213c379805f00ee1d02044c027010f03743d2408589a614dc4ae848e80ef11c402687de80eb134c3e640738302009c4c5879680e308745b8406f826204cc5fa40598a9615fc5d7404f824e2e4a026c2790249012601287ba807b00f41b189a2807b2ce412f818880531e7413b80288077135c3af403387560562016c41b032900ae05d87c88017002c16787168017002c016810c80170b24136802b039e0d8c005402b805600bc027812d037e0d641e080570ec21c5a017c0dd116900ae59c8ae5059100a6146879c804b066402f401b829a0bfa005c1c50036002c0e18303013a0bec11e812b02ca02140bd83c315b624f4043400b803600ec0e181c5004e002c0db835f004a0c0c0a884ca804b0c0c20689a3004a0534265402584060122005c01b0076070c0e28027037e268c0db81b500160094280803301ba02540b587890ca10096012801b036a00ec0e28027134600a449189250b1100960df81c3038a009c01d801b036e06d400584df06be1b5a005c025007a00cc28089a30016084410b802f02d6269c56e8945012e0c02005c0330a020414012849513460bec18185290262002c0c38399009a0d34072816b144229d45228a2b150a00ac0548059060a0d1c3058b630b4a076c0b48a090412298a02cc019075a03c449c8b6f00e900f64d1892905f60c0c1078033013a2dac1018a19075a289c28981e0804b268c5128025005300cc1014025934614040198160803706bc4d18ab3004a006c252802900ca037445a803d0d5d00960e28058803703740128ab3038607140df89a300360f1c0328651148e29dc0f98a648037009455981c3038a06fc4d180950036019402cc0590e2d006e00d865080b301bc0d981c512de04ac1a1402580de06cc559803b0386071401381bf1346009406e82fb06060d5445a812b013a021405f807101d6179402c83ad144a125c51340718e721942037c1c3038a09ea019c40d0066139a01dc1c3038a0c0c0188027007602cc08780d280770714570803a80db247c47a8429080d01ae1da85f6801b003400883791181019603686ad0d4a12fc45a4063846a06aa01dc0af122e043c01d40618c62190c0a0864c80a70884176403d89c611c4250401f858e2d5c177824b003d00a62ac80fe804b004c0c1401f84ee2fe45cb898b15c60e9400ec11f174d005612f84a5033e21ca003c00708860764281825102622afa003c443000e15845fa8827002a0f540988b42802b001c221801f00d50026050871c800f0094013801d002a001c4088443055a002411f88830372003c0098823079e2afc1ae836306ae086c01480ed0405002600e801f001201fc1e785088053289451189cd143a287c508806d0245002600e8009004e00941568007019e204200ec01f004a110c11385250b36009c29c8437113e04c4156801d101608f401e8b44803f110c1d383ad04d1005600388110b0200541e583bd003e14e42978060803f007c2848524802b00540298525075a00a2029c4430a7210dc01381bd17c100a62218577003e1494098894d0a11005600388110886160400a85390a5e10dc01383a700c20de44118bf0802b110c2bb8025026203cc12740078886001c233885a800f009401480dd0886009c45a80150256019429280630a7210dc029889f05ba08f4156886d000d019600a812b004e009401484fd0482200457e809d08b5018e0958027004a037422185810a4a14e4297843700a626dc57382dd01060ab40378baf08c61d0200ac0270052110c2bb859b0a7213f427f843702aa014c430801504c900a601480250886018c5fa85770b36) (ReplayFast.packedGroup 6 0x10429d802f04ba11a4000813304c2011a004c0950012044c01a400780060f3c04a802b005e008c202835f0002001c45f802d0036137a003c017000600bc234802700d9000e012802302ce1014195840711ea00f40038001001a02040018049004100360118167080a0cac20388f5007a02540158007000202bc00c800d02420f5c466803f001d00360b3802311ea101c05780070002069c466807f001a00a4214400d8002027c2c1817512aa02640e84007800e003400080310b0600540548013004e06f41bc401380461ae42054007802a0004003801308a500c60568000804714e40b380368023198c05886488003004c00b80010872010c577869880030004018804302ce00dc011853900221012012c16706be0092011c073154500060218000802f059c02240018062059c1f780370a7203bc202836d002e00441af8aa31462277451d80e3011e046c30a8023166e0002012c0250809011600b8407004b14e401b401781460112007c017001e28d404e8025079a137a025c42106f900e601c837c8007000c02d40478006019a022c003101d010e0018046808323441be403f80061b0a01ecb7906f900ee2cf837c806f09c41be40338ac20df2018c00305bd00be20e837c804701142e580e0802b020403e8083075600ca009c33d06f9002e001866880131f241be400386fa0aac005803f01961a4c34c800302961a42001c37d0322004c0048639018215e429b80270062035c00a899b0c9201a40018674802700c433f400b80161a52004c37d004605340ab800b13462ce41ab8b3b15e2243429c80370ffe24441d383ad016a00ec0048013005d00ee1be802313460d8c59c800b02ae00dc488858b05ee2bc43ff83ad0a760d5c15e8ab3008100de1be89a3007a008c5788539029a055c59d890d00760d8c59c80270122187405480b5006e0022017c1b90081008e181825f06fa010c0568031011626fc290804d020a009c174802303da00bc4ec8a37145a023c0258919067d010e17e83030466010a026c37d05fa0c0c11985210122010e1be8b3b1611010602b86928017002c1be403f97b20df201dc08d06f900de00981a9016d00ce5a2800c80630df420f89a2805f1a6421d868e805705f41be402984fe206c4664021815e2332008c01106fa0d74264401b831e0322008c37d0042006c1ae833907fe0014008835106421a4c01480270f4e1e0c02f874280532bd429a8029004e1e743c1853f0e7500a64d18af50aa6009c014842901dd00a633482c7000a069c16f895f1536125c2c84021803600e4348401b8d2a0d7419b802116f2268c00d866916f200a400e88dc80532de45d986aa80370224013808517661eda008c3370022006c0fb802189721a4a00dc3cf031500461e7802b00c9003605c80b480131094081400781ee1a32002c005000e13bc1a182db00f5001e003800d156614ec00880db0579001e003806f000e006c004804f03ae075200dc0070a360b6c2cd807900fe00ca008c2db0266232a004c007079e0d8c1af82db00f201fc00480330aed002629c840500a1001e1e780270686020c27f84ef05b214e4028859b089a069c077825b0486001c07c81e5006204f2003c4ef0a6e0f3c02880df013e14e427f82d9004e090c0f2803f03a1001600380590052001c2b0857f004e003401c800900360084021801103a2018c00282288043029c01081a9051211f405540299586001a00dc33d000d004657b80068013001c2b08579000e15841388363001a001c01c85610012006c017824f0a2a081c008802903a2088c1a140298afe10c4052401181e2009c2bf800f00220a2421880968037001c2b08027001200bc138840f0a2a0f3c0dd836307a60d0c4008aeb057e1fec11e81d10302006c3348be7005100be037800680371bb4334845f00c203a439f8662801300ec003c027010e010403b800700ea02ea003c0410012001c05e802f017609b41e7802709a607e41e98343018e05ac1d7801b01ca067404d83e0805f010403b400980d600dc013804d0082003401783cf0a2202ec00480cd019e157c13c80ed121e25b45898143027e0a8c55a8119111e17e201bc027008200da026c06b008200340178471004e01d4003804d017e039c059404d80ea00340178471004e09e42af804d00e20152026c00d005e001c026407181a203b41f8852c80d70104013800d005e034c06282770e96037403a80550d02030a020c4d7012500de06980bf176a0352006c1fd09ee03ac390822b01d60f1c2ce82bf16e210e42b2807109ee0f3c013857f07560d0c277823d087a01045fd8359069601ac2a1847b0b9e0744052819b001a00dc08b813b05de117406c40ed964202fa075c59d11da2dc206ec0dd115d002606e800881cf037439640e581ba068a071c0dd0825038606e841681b3037441540d581ba1de2069c0dd0ed5034606e8736819f03743a640cd81ba1c72062c0dd0e29030e06e87d6817f037438740bb81ba09dc1a988ae81730f8c34640b5886e1a32059c27d022902c63d4890e815b03cc3464053848e014a055c3ed012d017e26b890b0a6a2bd2021c05f008502a602f8b98814f017c0b8403780be00da052c05f02ed028602f8214813f017c362409d80be2dca04cc05f0a39025e02f8548812b05e41be409380be2b72048c05f09d9)) (q (ReplayFast.packedGroup 2 0xc00086d3018218e2001c00b000602b42dc86628007002c00180070003000433f4007804e195459080c1004e195402586390142024400840038d2a002c001804b0d1d000e0008003007a103c019867f00a62f0c0f786488007000401e840f0d2219fc1ed856f0ce9000601d80030012001c0018017079e) (q (ReplayFast.packedGroup 1 0x2c01386550d220004002805d0d31000e01c800180021a6400180010d62002c0138655058e0acc00e4003804e195400f800a800300f420780270caa) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19579 : (runProg 6 (evenMask 217) (s19579,get4 s19579 0) p19579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u3 := (R (R (R (R Z4013 u12 12) u43 43) u76 76) u107 107)
  have u67 := (R (R (R (R Z4014 u12 12) u43 43) u76 76) u107 107)
  have u5 := (R (R (R (R Z4015 u12 12) u43 43) u76 76) u107 107)
  have u69 := (R (R (R (R Z4016 u12 12) u43 43) u76 76) u107 107)
  have u27 := (R (R (R (R (R Z4804 u12 12) u43 43) u76 76) u91 91) u107 107)
  have u53 := (R (R (R (R (R Z4872 u12 12) u43 43) u76 76) u107 107) u117 117)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19579 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6957 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2166,Z3632⟩,⟨⟨(R u71 Z331 71),Z5771,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R (R Z7739 u28 28) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2563,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z6020,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,(R Z1657 u128 128),Z2868,Z5197⟩,⟨⟨Z864,Z6448,Z864,Z864⟩,Z1931,(R u126 (R u121 Z3156 121) 126),Z5367⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5627,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R Z7133 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2285 100),Z3795⟩,⟨⟨(R u71 Z368 71),(R (R Z5796 u43 43) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z7783,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,(R Z2635 u179 179),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6124,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1712,(R u57 Z2939 57),Z5261⟩,⟨⟨(R u84 Z904 84),(R Z6536 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1995 7),Z3317,(R (R Z5385 u43 43) u107 107)⟩⟩,⟨⟨⟨Z141,Z5715,Z141,Z141⟩,⟨(R u71 Z1175 71),(R Z7510 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2429,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z459,Z5820,Z459,Z459⟩,(R u27 Z1554 27),(R (R Z2689 u20 20) u36 36),Z4934⟩,⟨⟨Z774,Z6208,Z774,Z774⟩,(R (R (R Z1787 u3 3) u36 36) u43 43),(R u121 Z2960 121),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u84 Z1001 84),(R Z6668 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 (R u100 Z2062 100) 104),Z3375,Z5411⟩⟩,⟨⟨⟨Z293,Z5745,Z293,Z293⟩,⟨(R u84 Z1220 84),(R Z7641 u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u104 Z2485 104),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5862,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,(R Z1602 u91 91),Z2825,Z5011⟩,⟨⟨Z808,Z6360,Z808,Z808⟩,(R u100 Z1859 100),(R u121 Z3045 121),Z5312⟩,⟨⟨Z1051,Z6886,Z1051,Z1051⟩,(R u57 Z2102 57),Z3488,(R (R Z5558 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R Z6997 u28 28),Z1112,Z1112⟩,Z2186,Z3642⟩,⟨⟨(R u7 Z335 7),Z5777,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u91 91),(R Z7753 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z6036,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,(R u1 Z1666 1),(R Z2874 u117 117),Z5202⟩,⟨⟨Z883,Z6468,Z883,Z883⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z7217 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3823⟩,⟨⟨(R u1 Z389 1),(R (R Z5801 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),Z7795,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2658,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z6136,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z1739 100),(R u57 Z2946 57),Z5267⟩,⟨⟨Z909,(R Z6560 u28 28),Z909,Z909⟩,(R u104 (R u71 Z2010 71) 104),Z3324,Z5390⟩⟩,⟨⟨⟨(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R Z5723 u43 43) u107 107),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z165 u3 3) u12 12) u20 20) u36 36)⟩,⟨Z1198,Z7531,Z1198,Z1198⟩,Z2441,(R (R (R (R Z4775 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z476,Z5826,Z476,Z476⟩,Z1563,(R u53 Z2738 53),(R (R Z4943 u43 43) u107 107)⟩,⟨⟨Z782,Z6232,Z782,Z782⟩,(R u100 Z1792 100),(R u121 Z2964 121),Z5291⟩,⟨⟨(R u84 Z1008 84),Z6713,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u104 (R u100 Z2069 100) 104),Z3385,Z5515⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5753 u43 43) u107 107),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1224,Z7652,Z1224,Z1224⟩,(R (R Z2503 u110 110) u128 128),(R (R (R (R Z4829 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 Z626 77),Z5872,(R u77 Z626 77),(R u77 Z626 77)⟩,Z1606,Z2830,Z5019⟩,⟨⟨(R u1 Z817 1),Z6380,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u53 Z1874 53),Z3071,Z5337⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6890,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u121 Z2126 121),Z3501,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5617 u43 43) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u94 94),(R Z7072 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2254,Z3649⟩,⟨⟨(R u7 Z340 7),Z5787,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z7768 u28 28) u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2610 u116 116),(R (R (R (R Z4870 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 Z680 77),Z6060,(R u77 Z680 77),(R u77 Z680 77)⟩,(R u65 Z1694 65),Z2878,Z5222⟩,⟨⟨(R u84 Z892 84),Z6492,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u104 Z1962 104),(R (R (R Z3233 u61 61) u64 64) u191 191),Z5376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5646,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z7263 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u77 Z2334 77),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),(R (R Z5806 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R Z7852 u116 116),Z1458,Z1458⟩,(R Z2662 u116 116),(R (R Z4902 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z6168,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,Z1744,(R u121 Z2950 121),Z5271⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6592,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2018 71),Z3351,Z5397⟩⟩,⟨⟨⟨Z247,Z5732,Z247,Z247⟩,⟨(R Z1207 u20 20),(R Z7588 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2451,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z486,Z5836,Z486,Z486⟩,Z1582,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z4976⟩,⟨⟨Z794,Z6308,Z794,Z794⟩,(R u104 (R u100 Z1845 100) 104),(R u126 (R u121 Z2998 121) 126),Z5300⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6782,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u104 (R u100 Z2074 100) 104),Z3422,Z5537⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5759 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,Z7659,Z1228,Z1228⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u77 Z632 77),Z5972,(R u77 Z632 77),(R u77 Z632 77)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2842,(R (R Z5026 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z6408,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1899,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5343 u43 43) u107 107)⟩,⟨⟨Z1076,Z6894,Z1076,Z1076⟩,Z2140,Z3517,Z5579⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5623 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1129,(R Z7118 u28 28),Z1129,Z1129⟩,(R (R (R Z2267 u12 12) u36 36) u43 43),Z3729⟩,⟨⟨(R u71 Z363 71),(R (R Z5791 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1337 u94 94),Z7776,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2620,(R (R (R (R Z4875 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z705,Z6100,Z705,Z705⟩,(R u65 Z1701 65),(R u104 Z2907 104),Z5239⟩,⟨⟨Z899,Z6512,Z899,Z899⟩,Z1977,(R Z3258 u128 128),Z5381⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1169 71),Z7457,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,(R (R (R (R Z4742 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5814 u43 43) u107 107),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,(R u77 Z1485 77),Z2667,Z4927⟩,⟨⟨(R u71 Z751 71),Z6188,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1753 100),(R u121 Z2956 121),Z5276⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6644,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2023 71),Z3357,Z5405⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5740,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z1213 84),(R Z7593 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2461,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z5852,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1594,(R u126 Z2815 126),(R (R Z5003 u43 43) u107 107)⟩,⟨⟨Z804,Z6328,Z804,Z804⟩,(R u104 (R u100 Z1851 100) 104),(R u57 (R u27 Z3022 27) 57),Z5305⟩,⟨⟨Z1023,(R Z6845 u28 28),Z1023,Z1023⟩,Z2083,Z3469,Z5550⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R Z7696 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2547 121),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u77 Z644 77),(R Z5992 u28 28),(R u77 Z644 77),(R u77 Z644 77)⟩,Z1649,Z2857,Z5042⟩,⟨⟨(R u65 Z853 65),Z6424,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1920 u69 69) u117 117),(R (R Z3119 u116 116) u128 128),Z5350⟩,⟨⟨Z1088,Z6900,Z1088,Z1088⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3547,Z5598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5606,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z6961 u28 28),Z1103,Z1103⟩,Z2177,Z3633⟩,⟨⟨(R u71 Z332 71),Z5773,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z7740 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2564,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z6028,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,(R (R Z1658 u94 94) u128 128),Z2869,Z5198⟩,⟨⟨Z869,Z6452,Z869,Z869⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R u126 (R u121 Z3157 121) 126),Z5368⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5629,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),(R Z7134 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2291 u76 76) u107 107),Z3799⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5797 u43 43) u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z7792 u116 116),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,Z2652,(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6130 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1729,(R u57 Z2940 57),Z5262⟩,⟨⟨(R u84 Z905 84),(R Z6544 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1996 7),Z3318,(R (R Z5387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z5716,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1177,(R Z7520 u116 116),Z1177,Z1177⟩,Z2430,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),Z5822,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1557,(R (R Z2690 u20 20) u36 36),Z4935⟩,⟨⟨Z778,Z6212,Z778,Z778⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2961 121),(R (R Z5284 u43 43) u107 107)⟩,⟨⟨(R u84 Z1002 84),Z6672,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u104 Z2064 104),Z3376,Z5416⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5746,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1221 84),(R Z7648 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2487,(R (R (R (R Z4817 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5866,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1603,(R u53 Z2826 53),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R Z809 u76 76),(R Z6364 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u104 (R u100 Z1862 100) 104),(R u121 Z3046 121),Z5330⟩,⟨⟨Z1054,Z6887,Z1054,Z1054⟩,(R u121 Z2115 121),Z3489,Z5565⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5612,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1114,(R Z7000 u28 28),Z1114,Z1114⟩,(R Z2187 u110 110),Z3644⟩,⟨⟨(R u7 Z336 7),Z5781,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R Z7763 u28 28),Z1288,Z1288⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z6048,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,(R u1 Z1672 1),(R Z2875 u117 117),Z5203⟩,⟨⟨(R Z885 u20 20),Z6472,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u104 Z1951 104),Z3230,(R (R Z5373 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5636,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z7253 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z3854⟩,⟨⟨(R u1 Z396 1),(R (R Z5802 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1438 84),(R Z7796 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2659,(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z6148,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1740 100),(R u57 Z2947 57),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨Z910,(R Z6568 u28 28),Z910,Z910⟩,(R u104 (R u71 Z2012 71) 104),Z3325,Z5392⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R Z5724 u43 43) u107 107),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36),(R (R (R (R Z166 u3 3) u12 12) u20 20) u36 36)⟩,⟨Z1202,Z7535,Z1202,Z1202⟩,(R Z2448 u107 107),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z483,Z5827,Z483,Z483⟩,(R u27 Z1566 27),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z4946⟩,⟨⟨(R Z783 u12 12),Z6296,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u100 Z1794 100),(R u126 (R u121 Z2992 121) 126),Z5292⟩,⟨⟨(R u84 Z1010 84),Z6716,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u104 Z2070 104),Z3386,Z5516⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5754 u43 43) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1225 84),Z7653,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2507,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R u77 Z628 77),Z5956,(R u77 Z628 77),(R u77 Z628 77)⟩,Z1614,(R u53 Z2836 53),Z5020⟩,⟨⟨(R u1 Z823 1),Z6392,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u53 Z1879 53),Z3079,Z5338⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6891 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u121 Z2128 121),Z3503,Z5575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5618 u43 43) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),Z7078,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2263 u36 36) u43 43),Z3651⟩,⟨⟨(R u7 Z342 7),Z5788,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7772,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2612 u116 116),(R (R (R (R Z4871 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 Z683 77),(R Z6064 u28 28),(R u77 Z683 77),(R u77 Z683 77)⟩,(R u65 Z1695 65),Z2885,(R (R Z5226 u43 43) u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z6496 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u104 Z1963 104),(R (R (R Z3234 u61 61) u64 64) u191 191),Z5377⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1163 71),(R Z7413 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u77 Z2336 77),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R (R Z5808 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z2663 u116 116),(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z6176,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,(R u100 Z1749 100),(R u121 Z2951 121),Z5272⟩,⟨⟨(R u84 Z944 84),(R Z6596 u116 116),(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2019 71),Z3352,Z5398⟩⟩,⟨⟨⟨Z265,Z5736,Z265,Z265⟩,⟨(R u84 Z1209 84),(R Z7589 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2452 u107 107),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5837,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1583,(R u126 Z2809 126),Z4978⟩,⟨⟨Z798,(R Z6312 u28 28),Z798,Z798⟩,(R u100 Z1846 100),Z3018,Z5301⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6808 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u104 (R u100 Z2075 100) 104),Z3425,Z5545⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5760 u43 43) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1232,(R Z7688 u28 28),Z1232,Z1232⟩,(R u121 Z2535 121),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u77 Z635 77),Z5980,(R u77 Z635 77),(R u77 Z635 77)⟩,Z1637,Z2843,(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6410 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1902,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5344⟩,⟨⟨Z1077,Z6895,Z1077,Z1077⟩,Z2145,Z3521,Z5580⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5624 u43 43) u107 107),Z35,Z35⟩,⟨(R u7 Z1132 7),Z7124,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u100 Z2279 100),Z3732⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5793 u43 43) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1339 u94 94),Z7778,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2621,(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6104,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1703 65),(R u104 Z2914 104),Z5240⟩,⟨⟨(R u84 Z901 84),Z6524,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1990 7),(R Z3259 u128 128),(R (R Z5382 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5711,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1171 71),(R Z7459 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2404,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z440,(R (R Z5815 u43 43) u107 107),Z440,Z440⟩,(R u77 Z1487 77),Z2668,(R (R Z4928 u43 43) u107 107)⟩,⟨⟨Z758,Z6192,Z758,Z758⟩,(R u100 Z1754 100),(R u121 Z2957 121),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u84 Z997 84),(R Z6648 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 (R u100 Z2057 100) 104),Z3359,Z5406⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5741,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u84 Z1215 84),(R Z7594 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z491,Z5855,Z491,Z491⟩,Z1595,(R u126 Z2816 126),Z5006⟩,⟨⟨(R Z805 u76 76),Z6340,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u100 Z1853 100),(R u57 Z3029 57),Z5306⟩,⟨⟨(R u53 Z1027 53),Z6853,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u57 Z2089 57),Z3470,(R (R Z5553 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5765,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),Z7727,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2548 121),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5996,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,(R (R Z1654 u94 94) u128 128),Z2858,Z5044⟩,⟨⟨(R u65 Z854 65),Z6428,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1921 u69 69) u117 117),(R Z3120 u128 128),Z5363⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6906,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3548,(R (R Z5599 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5608 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R Z6980 u116 116),Z1105,Z1105⟩,(R Z2183 u110 110),Z3635⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5774,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1279 121),(R Z7750 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2576,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z652,Z6030,Z652,Z652⟩,Z1659,(R Z2872 u117 117),(R (R Z5199 u43 43) u107 107)⟩,⟨⟨Z881,(R Z6456 u28 28),Z881,Z881⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R u126 Z3197 126),Z5370⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5630,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3800⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5799 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1431 84),Z7793,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2655,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z6132 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1734 u36 36),(R u57 Z2941 57),Z5263⟩,⟨⟨(R u84 Z906 84),(R Z6548 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1997 7),Z3319,(R (R Z5388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5718 u43 43) u107 107),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1182,(R Z7527 u28 28),Z1182,Z1182⟩,Z2435,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z472,Z5823,Z472,Z472⟩,(R u27 Z1558 27),(R (R Z2692 u20 20) u36 36),Z4941⟩,⟨⟨(R Z779 u12 12),Z6224,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R (R Z1789 u3 3) u36 36) u43 43),(R u121 Z2962 121),Z5289⟩,⟨⟨(R u84 Z1004 84),Z6692,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u104 (R u100 Z2067 100) 104),Z3382,(R (R Z5512 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5750,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1222,(R (R Z7650 u28 28) u116 116),Z1222,Z1222⟩,(R u104 Z2489 104),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z5867,(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R Z1604 u91 91),(R u53 Z2827 53),Z5015⟩,⟨⟨(R Z810 u76 76),Z6368,(R Z810 u76 76),(R Z810 u76 76)⟩,(R (R u100 Z1868 100) u116 116),(R u121 Z3055 121),Z5334⟩,⟨⟨Z1060,Z6888,Z1060,Z1060⟩,(R u121 Z2117 121),Z3491,Z5566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,Z7001,Z1118,Z1118⟩,(R Z2188 u110 110),Z3645⟩,⟨⟨(R u7 Z337 7),Z5782,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7764 u28 28) u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2607 u116 116),(R (R (R (R Z4868 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z6052,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,(R u65 Z1689 65),Z2876,Z5205⟩,⟨⟨(R Z887 u20 20),Z6484,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u104 Z1953 104),Z3231,Z5374⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z7254 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z3866⟩,⟨⟨(R u65 Z415 65),(R (R Z5804 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7849 u116 116),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R Z2660 u116 116),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z6158,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u100 Z1741 100),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5269⟩,⟨⟨Z915,Z6576,Z915,Z915⟩,(R u104 (R u71 Z2013 71) 104),Z3326,Z5394⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5727,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1203 u20 20),(R Z7568 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2449 u107 107),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z484,Z5831,Z484,Z484⟩,(R u27 Z1571 27),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z4949⟩,⟨⟨Z787,Z6300,Z787,Z787⟩,(R u100 Z1797 100),(R u126 (R u121 Z2996 121) 126),Z5296⟩,⟨⟨(R u84 Z1013 84),(R Z6738 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u104 Z2071 104),Z3388,Z5519⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5755 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1226 84),Z7656,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2509 57),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u77 Z629 77),Z5960,(R u77 Z629 77),(R u77 Z629 77)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u53 Z2839 53),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),Z6400,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u53 Z1883 53),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5341⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6892,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2131 u107 107),Z3505,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5620 u43 43) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1127 u94 94),(R Z7097 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2264 u12 12) u36 36) u43 43),Z3725⟩,⟨⟨(R u71 Z361 71),(R (R Z5789 u43 43) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,Z7773,Z1322,Z1322⟩,Z2613,(R (R (R (R Z4873 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨Z689,Z6068,Z689,Z689⟩,(R u65 Z1698 65),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5233⟩,⟨⟨Z895,Z6500,Z895,Z895⟩,(R u104 Z1966 104),Z3256,Z5379⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5708 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1165 71),(R Z7449 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u77 Z2339 77),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5809 u43 43) u107 107),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z2664 u116 116),Z4921⟩,⟨⟨(R u71 Z748 71),Z6180,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1750 100),(R u121 Z2954 121),Z5274⟩,⟨⟨(R u84 Z947 84),Z6600,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2021 71),Z3353,Z5400⟩⟩,⟨⟨⟨Z267,Z5737,Z267,Z267⟩,⟨Z1210,(R Z7590 u28 28),Z1210,Z1210⟩,(R Z2453 u107 107),(R (R (R (R Z4790 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R Z488 u76 76),Z5846,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1588,(R u126 Z2812 126),Z4981⟩,⟨⟨Z799,Z6316,Z799,Z799⟩,(R u100 Z1848 100),(R u57 Z3019 57),Z5302⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6832,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u104 Z2076 104),Z3427,Z5548⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5761,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z7693 u28 28),Z1235,Z1235⟩,(R u121 Z2541 121),(R (R (R (R Z4850 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 Z637 77),Z5984,(R u77 Z637 77),(R u77 Z637 77)⟩,Z1638,Z2850,(R (R Z5028 u43 43) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6412 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1908,Z3107,Z5346⟩,⟨⟨Z1079,Z6898,Z1079,Z1079⟩,Z2151,Z3545,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5625,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R Z7129 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2280,Z3756⟩,⟨⟨(R u71 Z365 71),(R (R Z5794 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1340 u94 94),Z7779,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2623,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z6110,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1704 65),(R u104 Z2920 104),Z5245⟩,⟨⟨(R u84 Z902 84),(R Z6528 u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1992 7),(R Z3260 u128 128),(R (R Z5383 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z7486 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2409,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z446,(R (R Z5816 u43 43) u107 107),Z446,Z446⟩,(R Z1495 u94 94),Z2671,Z4931⟩,⟨⟨Z761,(R Z6196 u28 28),Z761,Z761⟩,Z1757,(R u121 Z2958 121),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u84 Z998 84),Z6652,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u104 Z2058 104),Z3372,Z5407⟩⟩,⟨⟨⟨Z290,Z5742,Z290,Z290⟩,⟨Z1217,(R (R Z7595 u28 28) u116 116),Z1217,Z1217⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5856,(R Z492 u76 76),(R Z492 u76 76)⟩,(R Z1600 u91 91),(R u126 Z2818 126),Z5007⟩,⟨⟨(R Z806 u76 76),Z6348,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u104 (R u100 Z1855 100) 104),(R u57 (R u27 Z3031 27) 57),Z5310⟩,⟨⟨(R u53 Z1032 53),(R Z6854 u116 116),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u57 Z2093 57),Z3471,(R (R Z5556 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5767,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7737 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,(R Z2556 u117 117),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z6004,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,(R (R Z1655 u94 94) u128 128),Z2859,Z5045⟩,⟨⟨(R u65 Z856 65),Z6440,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1923 u69 69) u117 117),(R (R Z3123 u116 116) u128 128),(R (R Z5364 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6939,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3550,Z5600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5609,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z6990 u116 116),Z1108,Z1108⟩,(R Z2185 u110 110),Z3641⟩,⟨⟨Z334,Z5776,Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z7752 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z663,Z6032,Z663,Z663⟩,(R u1 Z1663 1),(R Z2873 u117 117),Z5200⟩,⟨⟨Z882,Z6460,Z882,Z882⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 Z3204 126),Z5371⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5631,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),(R Z7136 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2306,Z3821⟩,⟨⟨Z387,(R (R Z5800 u43 43) u107 107),Z387,Z387⟩,⟨Z1433,(R Z7794 u116 116),Z1433,Z1433⟩,Z2657,(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z6134,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,(R Z1736 u36 36),(R u57 Z2945 57),Z5266⟩,⟨⟨Z907,(R Z6554 u28 28),Z907,Z907⟩,(R u104 (R u71 Z2007 71) 104),Z3322,(R (R Z5389 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5719 u43 43) u107 107),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1197,(R (R Z7529 u28 28) u116 116),Z1197,Z1197⟩,Z2437,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z473,Z5825,Z473,Z473⟩,(R u27 Z1560 27),(R u53 Z2735 53),Z4942⟩,⟨⟨(R Z780 u12 12),(R Z6228 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1791 u3 3) u43 43),(R u121 Z2963 121),Z5290⟩,⟨⟨(R u84 Z1007 84),Z6708,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 (R u100 Z2068 100) 104),Z3384,Z5513⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5752,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1223,(R Z7651 u28 28),Z1223,Z1223⟩,(R u104 Z2498 104),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5868,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R Z1605 u91 91),(R u53 Z2829 53),Z5016⟩,⟨⟨(R u1 Z814 1),Z6376,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,(R (R Z3069 u91 91) u107 107),Z5335⟩,⟨⟨(R Z1070 u69 69),Z6889,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2119 121),Z3498,Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1123 u94 94),Z7006,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2242,Z3647⟩,⟨⟨(R u7 Z339 7),Z5786,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7766 u28 28) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2608 u116 116),(R (R (R (R Z4869 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 Z679 77),Z6056,(R u77 Z679 77),(R u77 Z679 77)⟩,(R u65 Z1692 65),(R Z2877 u117 117),Z5206⟩,⟨⟨(R u84 Z891 84),(R Z6488 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u104 Z1954 104),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R (R Z7255 u28 28) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z3868⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5805 u43 43) u107 107),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1447,Z7850,Z1447,Z1447⟩,(R Z2661 u116 116),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z6166,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,Z1743,(R u121 Z2949 121),Z5270⟩,⟨⟨Z917,Z6580,Z917,Z917⟩,(R u71 Z2016 71),Z3327,Z5396⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5731,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1205 u20 20),(R Z7578 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2450 u107 107),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z485,Z5835,Z485,Z485⟩,Z1581,(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),Z4973⟩,⟨⟨Z788,Z6304,Z788,Z788⟩,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),Z5298⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6781,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 (R u100 Z2073 100) 104),Z3413,Z5520⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5758 u43 43) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1227 84),Z7657,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u77 Z631 77),Z5964,(R u77 Z631 77),(R u77 Z631 77)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u53 Z2840 53),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6404,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u53 Z1885 53),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5342⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6893,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2136,Z3506,Z5578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5622 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1128 u94 94),Z7114,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2266 u12 12) u36 36) u43 43),Z3727⟩,⟨⟨(R u71 Z362 71),(R (R Z5790 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1336 u94 94),Z7775,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2619,(R (R (R (R Z4874 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6076,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u65 Z1700 65),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5237⟩,⟨⟨Z897,Z6508,Z897,Z897⟩,(R Z1975 u110 110),Z3257,Z5380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5709,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),(R Z7450 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2342 u110 110),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5810 u43 43) u107 107),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z2665,Z4926⟩,⟨⟨(R u71 Z749 71),Z6184,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1752 100),(R u121 Z2955 121),Z5275⟩,⟨⟨(R u84 Z950 84),Z6632,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2022 71),Z3355,Z5403⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5738,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1212,(R Z7591 u28 28),Z1212,Z1212⟩,Z2454,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5850,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1589,(R u126 Z2813 126),Z4985⟩,⟨⟨Z800,Z6324,Z800,Z800⟩,(R u104 (R u100 Z1849 100) 104),(R u57 Z3020 57),Z5304⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6833,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 Z2080 104),Z3430,Z5549⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5762,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z7695 u28 28) u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R u121 Z2542 121),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R u77 Z641 77),Z5988,(R u77 Z641 77),(R u77 Z641 77)⟩,Z1640,Z2856,Z5036⟩,⟨⟨(R u65 Z851 65),Z6416,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1919 u69 69),(R (R Z3118 u116 116) u128 128),Z5347⟩,⟨⟨Z1082,(R Z6899 u116 116),Z1082,Z1082⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3546,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5626,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z7130 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2282 100),Z3793⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5795 u43 43) u107 107),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u27 Z1358 27),Z7781,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2632,(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z6120,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1706,(R (R Z2926 u116 116) u128 128),Z5246⟩,⟨⟨(R u84 Z903 84),Z6532,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1993 7),(R Z3261 u128 128),(R (R Z5384 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5714,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1174 71),(R Z7491 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2411,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z457,Z5817,Z457,Z457⟩,Z1553,Z2677,Z4932⟩,⟨⟨Z768,Z6200,Z768,Z768⟩,Z1765,(R u121 Z2959 121),(R (R Z5282 u43 43) u107 107)⟩,⟨⟨(R u84 Z999 84),Z6664,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 (R u100 Z2061 100) 104),Z3373,Z5409⟩⟩,⟨⟨⟨Z291,Z5744,Z291,Z291⟩,⟨(R u84 Z1219 84),(R Z7596 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z5861,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,(R Z1601 u91 91),(R Z2821 u117 117),Z5010⟩,⟨⟨(R Z807 u76 76),Z6356,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u104 (R u100 Z1857 100) 104),(R u57 (R u27 Z3033 27) 57),Z5311⟩,⟨⟨(R Z1044 u5 5),Z6884,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u57 Z2100 57),Z3472,(R (R Z5557 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5769,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1268 121),(R Z7738 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2560,(R (R (R (R Z4859 u12 12) u43 43) u76 76) u107 107)⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z6008,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,(R (R Z1656 u94 94) u128 128),Z2860,Z5046⟩,⟨⟨Z859,(R Z6444 u116 116),Z859,Z859⟩,Z1924,(R u126 (R u121 Z3151 121) 126),Z5366⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6940,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2164,Z3613,Z5601⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19579 ok19579)
