import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s25704 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523956) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 1008911876090232884) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 6124985642184786214924) (lf 129206509478091) (lf 129206509478091)) (lf 202317522370608)) (node (node (lf 1269899) (lf 119857237147676) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681310224) (lf 8633977048683239768122) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085524113) (lf 8191075027137100775446) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 12013723795) (lf 100059182432296) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 1026943867054456918) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321423) (lf 1044931881579446308) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 846764701413179532) (lf 125356540198966) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 7010438362724686807048) (lf 1613893) (lf 1613893)) (lf 135805726941351) (lf 3424633))) (node (node (node (lf 1204363) (lf 900825487650652224) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 126450683002932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7674566187574735667212) (lf 44535388872717) (lf 44535388872717)) (lf 2023603)) (node (node (lf 385041) (lf 8043600157037493141532) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 9150485886046581620800) (lf 12282388643) (lf 12282388643)) (node (lf 14094467220) (lf 909828289865531414) (lf 14094467220) (lf 14094467220)) (lf 3260687)) (node (node (lf 100065692762246) (lf 900822184887795752) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575611) (lf 9150639022727563657306) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 891813892429758502) (lf 6913040483) (lf 6913040483)) (lf 3260747)) (node (node (lf 12819095707) (lf 125357211287616) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1044923083607244808) (lf 125907840311429) (lf 125907840311429)) (lf 136355080093896) (lf 10470088732))) (node (node (node (lf 10000343173) (lf 1026932874287022156) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 8043681236124437119030) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 828744804740546580) (lf 1695823) (lf 1695823)) (lf 16712130791)) (node (node (lf 1695903) (lf 8043681221830785957916) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 1008916274136924232) (lf 101717107957911) (lf 101717107957911)) (node (lf 991319) (lf 6493992592248802672672) (lf 991319) (lf 991319)) (lf 3211553)) (node (node (lf 50031738724379) (lf 981896874993221672) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028272) (lf 792721503199559712) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426148) (lf 7305793455477668479024) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342687)) (node (node (lf 123708011454623) (lf 14630469718) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 7305658325498614562824) (lf 44535120453701) (lf 44535120453701)) (lf 131407411765419) (lf 109960223064104))) (node (node (node (lf 1368199) (lf 85765396955164) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 1116992771199778870) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 936849887495585812) (lf 14966972619) (lf 14966972619)) (lf 893021)) (node (node (lf 11879456909) (lf 8412724189696705167388) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 1026932871938097228) (lf 136352328261814) (lf 136352328261814)) (node (lf 122060489179290) (lf 127555698163744) (lf 122060489179290) (lf 122060489179290)) (lf 3309867)) (node (node (lf 18143888236557) (lf 12482723892) (lf 18143888236557) (lf 18143888236557)) (node (lf 869298094524989600) (lf 6051198663690790535176) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 56631493189671) (lf 130857454469230) (lf 56631493189671) (lf 56631493189671)) (lf 3260783)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 891813890416492552) (lf 128107132035269) (lf 128107132035269)) (lf 15906676941) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 900819990092513334) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1008916274136809524) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 7010429357724455305228) (lf 129207314800843) (lf 129207314800843)) (lf 1007735)) (node (node (lf 9887580933094851559428) (lf 128653330300956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105564995960976) (lf 981886979388653626) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 6493992586751244533782) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 112155286732840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 1035953265466703958) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 7674737337554715590692) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1044917586049024008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 1597587) (lf 1026926277217255488) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1035951066443415604) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871749) (lf 828759097855049740) (lf 130305886871749) (lf 130305886871749)) (lf 135255098540210)) (node (node (lf 1187979) (lf 7379535384781250838556) (lf 1187979) (lf 1187979)) (node (lf 837769598262853778) (lf 1035933474257289280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6376054855) (lf 1071957876451164182) (lf 6376054855) (lf 6376054855)) (lf 3227927)) (node (node (lf 1543675913) (lf 1053944574500093992) (lf 1543675913) (lf 1543675913)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 127555698212902) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 14966841503) (lf 119860189937736) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 828752500516749320) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 819740903416971292))) (node (node (node (lf 11074117765) (lf 119856096297046) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 8633977046484216512566) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 7231844334202947633172) (lf 7449747535) (lf 7449747535)) (lf 16577781943)) (node (node (lf 1140957193) (lf 9150485866255372320796) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 1117002666804428872) (lf 101717107859607) (lf 101717107859607)) (node (lf 991305) (lf 1044925284241145888) (lf 991305) (lf 991305)) (lf 3162407)) (node (node (lf 87421711769747) (lf 125351037157416) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691421881) (lf 101166881923120) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425509) (lf 1044949474571059248) (lf 128108474425509) (lf 128108474425509)) (lf 3375461)) (node (node (lf 123708011454609) (lf 15704342614) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 1044926382142177288) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469458493610) (lf 123154362794024))) (node (node (node (lf 4899282953) (lf 918820090991149084) (lf 4899282953) (lf 4899282953)) (node (lf 11745452199) (lf 8412724203990356328502) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1044949472692011028) (lf 16040845519) (lf 16040845519)) (lf 16577847519)) (node (node (lf 14026940553) (lf 12214255656) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 8412697194487219961932) (lf 16644571321) (lf 16644571321)) (node (lf 6241869901) (lf 8191291205416773091360) (lf 6241869901) (lf 6241869901)) (lf 3391797)) (node (node (lf 10478164982626875768844) (lf 704564) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 8191291226307494019142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 12013854883) (lf 900819985864507444) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 7305793433487435923464) (lf 936859236700815496) (lf 936859236700815496)) (lf 13503516619794991923246) (lf 100064886702132)))) (node (node (node (node (lf 1106053) (lf 100064886964278) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 981896874993221684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 7674512144379207122956) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007715)) (node (node (lf 112710479126669) (lf 918820090991247388) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 7674593214670058078230) (lf 1794259) (lf 1794259)) (lf 3178765)) (node (node (lf 10537312403) (lf 126450682724392) (lf 10537312403) (lf 10537312403)) (node (lf 105565801365660) (lf 1117019159478976598) (lf 105565801365660) (lf 105565801365660)) (node (lf 6510223393) (lf 828755801064947750) (lf 6510223393) (lf 6510223393)) (lf 3227973)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 7674539163777948139528) (lf 125907840311491) (lf 125907840311491)) (lf 136904835916005) (lf 3416479))) (node (node (node (lf 872488965) (lf 109960491614280) (lf 872488965) (lf 872488965)) (node (lf 1333091880732491784) (lf 8043618185729653817398) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724033677) (lf 127555697999884) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 1695889) (lf 7379562406379015110684) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 8486511185782886891584) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 65427317907527) (lf 8191291199919214952470) (lf 65427317907527) (lf 65427317907527)) (lf 3162395)) (node (node (lf 188425) (lf 109956934729768) (lf 188425) (lf 188425)) (node (lf 12819325111) (lf 936823497538797576) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 1044949473899970598) (lf 15772475619) (lf 15772475619)) (lf 3178841)) (node (node (lf 6509830173) (lf 128656283091016) (lf 6509830173) (lf 6509830173)) (node (lf 127007083520195) (lf 7453223270889304653832) (lf 127007083520195) (lf 127007083520195)) (lf 109412288176133265261412394) (lf 1026906486276390940))) (node (node (node (lf 13221798021) (lf 126452897726550) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 8265060179407863906358) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 16712122600)) (node (node (lf 2214731785) (lf 8633995046589074866204) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 9150566955237920948296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 1044926383752790048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309863)) (node (node (lf 120409073885339) (lf 1035947767908483112) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 936857582399258694) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 909834889216999492) (lf 130307497435301) (lf 130307497435301)) (lf 3539301)) (node (node (lf 8265006124671624773776) (lf 126458467762266) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899512329) (lf 7231916385199915925512) (lf 4899512329) (lf 4899512329)) (lf 893035) (lf 12483387450))) (node (node (node (lf 900799099506311300) (lf 1026906483658653724) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 9150620988537844842550) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 7010456384819777716246) (lf 6510223433) (lf 6510223433)) (lf 16510730462)) (node (node (lf 7674638256168252833928) (lf 13690830888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11585104751532957909034) (lf 8486511192379956658252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241755165) (lf 7674593222366639472676) (lf 6241755165) (lf 6241755165)) (lf 3522869)) (node (node (lf 103914386186389) (lf 15435874356) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 1044916486537379848) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 3506545)) (node (node (lf 8338730055520019054755) (lf 1116992771199516724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 8191246156226359771144) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040943823) (lf 109960491499572)))) (node (node (node (node (lf 1597573) (lf 864793392096739386) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 1117004865827602484) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 6493929530858903093260) (lf 44535388921925) (lf 44535388921925)) (lf 679987)) (node (node (lf 918813498284261508) (lf 1035913683047710748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 900825484362317888) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 7305703369191469744150) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 5838921751) (lf 1008906378532012072) (lf 5838921751) (lf 5838921751)) (node (lf 11732417495893935505438) (lf 8634085152666482901082) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101313184) (lf 7674638259462424887334) (lf 15101313184) (lf 15101313184)) (lf 3260743)) (node (node (lf 10805829783) (lf 112163071557696) (lf 10805829783) (lf 10805829783)) (node (lf 15369576645) (lf 828750301493461000) (lf 15369576645) (lf 15369576645)) (lf 1117020816129425608) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1035937874518523976) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 9150422830154240180278) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 6051207677487115059220) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798679)) (node (node (lf 1302663) (lf 8412580074508629049372) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 8043699260418551283784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967255) (lf 828753601236353050) (lf 8120967255) (lf 8120967255)) (lf 3440925)) (node (node (lf 270345) (lf 1035937872303685672) (lf 270345) (lf 270345)) (node (lf 12819292319) (lf 936830094608564244) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 909828291610361904) (lf 15772442787) (lf 15772442787)) (lf 3473755)) (node (node (lf 6510092321) (lf 123158993305676) (lf 6510092321) (lf 6510092321)) (node (lf 1035937878814244998) (lf 6494001586253917896712) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407546245291) (lf 9328558120))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1008906378532274230) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 7231871355800711905300) (lf 14027448519) (lf 14027448519)) (lf 1007723)) (node (node (lf 5436088337) (lf 1035913683047989276) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 9150611991234194735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 7674638256163890004000) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 8043492070650799079562) (lf 1035951066443415592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 869299194305118384) (lf 1044912088490803208) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1062975421309026468) (lf 936859785516154954) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359083)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 8191147077034557440008) (lf 110514274869385) (lf 110514274869385)) (lf 893005) (lf 1106006))) (node (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 900822185827434554) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573321) (lf 828750302432985110) (lf 123709085573321) (lf 123709085573321)) (lf 135255903944894)) (node (node (lf 10403094675) (lf 15301640232) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 1026940568519524438) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913153249393756454942) (lf 7305703376888051138596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 720662262378037388) (lf 112162400469046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 6124994647185017716744) (lf 15235342531) (lf 15235342531)) (lf 128108608413863) (lf 3424627)) (node (node (lf 10773132748219717271556) (lf 1116994970222805044) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1076488969238724782) (lf 9328836660))))) (node (node (node (node (node (lf 286725) (lf 837769595309211702) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 918844280247222324) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410282221763) (lf 6272559594774731063308) (lf 120410282221763) (lf 120410282221763)) (lf 202317522141232)) (node (node (lf 1400971) (lf 123155772080156) (lf 1400971) (lf 1400971)) (node (lf 105564995960976) (lf 9150485882748046737466) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 1044923084546768918) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3350935)) (node (node (lf 14161207443) (lf 102258474123304) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 1035951066443415638) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321375) (lf 909828290805055524) (lf 15101321375) (lf 15101321375)) (lf 3408193)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 7305586267904576503816) (lf 55530505150531) (lf 55530505150531)) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 1335435) (lf 900825487919087680) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 136347495612468) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947140) (lf 1044925282898968588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859795)) (node (node (lf 647185) (lf 8264961085922410414108) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8265060184905422045248) (lf 12282388627) (lf 12282388627)) (node (lf 14094467220) (lf 936849887629803542) (lf 14094467220) (lf 14094467220)) (lf 3293455)) (node (node (lf 100066162565254) (lf 918836583665713192) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691372719) (lf 8486529217773582450784) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 909828290939273254) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 14966579355) (lf 136352327729216) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 8781370829800298774536) (lf 15369543813) (lf 15369543813)) (lf 136355080077512) (lf 10470121500))) (node (node (node (lf 11074084997) (lf 1117004866834595916) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 8265042165009354391606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5436465227) (lf 7010438369321756573716) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 1695919) (lf 8265042150715703230492) (lf 1695919) (lf 1695919)) (node (lf 105015777091751) (lf 1026930672914841672) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967241) (lf 7453223284083444187168) (lf 8120967241) (lf 8120967241)) (lf 3277089)) (node (node (lf 85231410240267290920763402) (lf 1008918473160097832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 127554355683364) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 7674728336952530599984) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408225)) (node (node (lf 106113677893777) (lf 15033172054) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899528773) (lf 7453232278088559411208) (lf 4899528773) (lf 4899528773)) (lf 129207851638955) (lf 109960491499560))) (node (node (node (lf 1630343) (lf 819740897712603164) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 8265123229802647207990) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 127555698065428) (lf 16040714443) (lf 16040714443)) (lf 1711434936395595868)) (node (node (lf 14026940557) (lf 8634085118581622439964) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 1035940071327055948) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410617757850) (lf 7674728328156437577760) (lf 120410617757850) (lf 120410617757850)) (lf 3211569)) (node (node (lf 51129505521691) (lf 12885426228) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 6124985639985762959368) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 7674737355146901635140) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 12013838499) (lf 136354743648356) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 936849886690279432) (lf 114912455598217) (lf 114912455598217)) (lf 130307833233612) (lf 15301927012)))) (node (node (node (node (lf 286739) (lf 900819990360948790) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1026930672914726964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 974947)) (node (node (lf 81000833945388945089052676) (lf 136349911810076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105564995960976) (lf 1008908577555529786) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 7674584207470803320854) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178761)) (node (node (lf 1220629) (lf 5771788328) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1053967664244621398) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1044943976207532068) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 6375612447) (lf 112162668904506) (lf 6375612447) (lf 6375612447)) (node (lf 13490495683) (lf 8781325793804024987656) (lf 13490495683) (lf 13490495683)) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 1597603) (lf 1035933476472012864) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 1053965465221333044) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 112713566560397) (lf 882806691430170636) (lf 112713566560397) (lf 112713566560397)) (lf 991349)) (node (node (lf 1187975) (lf 7527109337371195686940) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 1116998268757917760) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6376054807) (lf 7674728322658879438870) (lf 6376054807) (lf 6376054807)) (lf 3277079)) (node (node (lf 188437) (lf 900825483422728232) (lf 188437) (lf 188437)) (node (lf 12953575583) (lf 9150639026026098540640) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 1071957877524906022) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7010501413119470108680) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 58830516477995) (lf 837755301926486044))) (node (node (node (lf 13221601413) (lf 123154362794070) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 9150485880549023481910) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 7305631310497920057364) (lf 5302214727) (lf 5302214727)) (lf 2039929)) (node (node (lf 2214731789) (lf 918820091662532636) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 8265123239698251857992) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956272712) (lf 6494001599448057430048) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3211559)) (node (node (lf 102815008792731) (lf 126450683002920) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421857) (lf 114361558278224) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307766132933) (lf 909831590682116158) (lf 130307766132933) (lf 130307766132933)) (lf 3391845)) (node (node (lf 864779649745649808) (lf 16643981398) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4899528713) (lf 6494019600652427411464) (lf 4899528713) (lf 4899528713)) (lf 1062978719843958954) (lf 1105972))) (node (node (node (lf 79791760605864921497911300) (lf 85767678656540) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226795) (lf 9150593966940080570422) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 5903651740395191353366) (lf 1712209) (lf 1712209)) (lf 16577847487)) (node (node (lf 11879587985) (lf 12482723880) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 8486484170782192386124) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 828753601907441700) (lf 6241869853) (lf 6241869853)) (lf 3424565)) (node (node (lf 88521223397525) (lf 14630469684) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 7010429355525432049672) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 1044949476047454278) (lf 131407277777123) (lf 131407277777123)) (lf 3441009)) (node (node (lf 15235080355) (lf 918834384642424884) (lf 15235080355) (lf 15235080355)) (node (lf 8560226109437932765320) (lf 7674728314962298044424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943847) (lf 102263909990452)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 1008918473160097844) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058123378647646346) (lf 8191020978444014092300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007667)) (node (node (lf 112710479093893) (lf 85767678754844) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959857203) (lf 8486511182484352008250) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 8191102048734865047574) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 10537312389) (lf 136347495333928) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 1117021358502264918) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 828759099599880230) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162439)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (node (lf 15369543875) (lf 6051252706886319079432) (lf 15369543875) (lf 15369543875)) (lf 128108608659657) (lf 3441021))) (node (node (node (lf 2483101701) (lf 1008916276754251848) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7674737324360576057356) (lf 130306155323533) (lf 130306155323533)) (lf 8121147495)) (node (node (lf 1302667) (lf 7527136358968959959068) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 8634085138372831739968) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 6051252716781923729434) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 2214764553) (lf 981894675969933352) (lf 2214764553) (lf 2214764553)) (node (lf 12819325103) (lf 666609718516678668) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 127555698245674) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 53328528777233) (lf 136352864600136) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007486189767) (lf 7674584199774221926408) (lf 127007486189767) (lf 127007486189767)) (lf 109412288167125515646877738) (lf 1035913685531148316))) (node (node (node (lf 1105927) (lf 136348502523990) (lf 1105927) (lf 1105927)) (node (lf 7449485359) (lf 8412634131997808754742) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7674584206371291693076) (lf 7449731143) (lf 7449731143)) (lf 136905708339384)) (node (node (lf 3288473609) (lf 9150503880653881835548) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 8412724213885960978504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 828759099197227040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326247)) (node (node (lf 120409073901723) (lf 1053962166686400552) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 5460866824533992112136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1062977070778040516) (lf 936856486981271620) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359079)) (node (node (lf 1008911880453079184) (lf 128657491050586) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436416009) (lf 7305703361494888349704) (lf 5436416009) (lf 5436416009)) (lf 7315742821) (lf 13422362631))) (node (node (node (lf 109960357789828) (lf 10469408796) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040583343) (lf 9150639002936354357302) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 6051252714582900473878) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16510730430)) (node (node (lf 1204243) (lf 704552) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 8634085144969901506636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8191102056431446442020) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 88521223348365) (lf 15704342580) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 5682272789415183171592) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3539313)) (node (node (lf 1351717) (lf 900822184887795764) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7674755336560062316552) (lf 1663051) (lf 1663051)) (lf 16040943791) (lf 5771788295)))) (node (node (node (node (lf 1204359) (lf 900822189384204346) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 119852807929908) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 828744804203675660) (lf 44535388921869) (lf 44535388921869)) (lf 111830139851395718072385586)) (node (node (lf 918820095555379338) (lf 7379517370382741323804) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3691405347) (lf 8043681241621995257920) (lf 3691405347) (lf 3691405347)) (node (lf 14161584277) (lf 7674638250666331865110) (lf 14161584277) (lf 14161584277)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 1026920777309929512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 9150593986731289870426) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709957996704) (lf 1044931881713664038) (lf 123709957996704) (lf 123709957996704)) (lf 3293511)) (node (node (lf 12819112095) (lf 12885606464) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 7010483398720960593928) (lf 13490495621) (lf 13490495621)) (lf 136355080093924) (lf 3383707))) (node (node (node (lf 4630618117) (lf 1117002667811340360) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 7379562420672666271798) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062963875027697804) (lf 6124994653782087483412) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7986798647)) (node (node (lf 1433735) (lf 8633941003393546321948) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 8265060189303468556360) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794711) (lf 1044928582373425178) (lf 794711) (lf 794711)) (lf 3490077)) (node (node (lf 1261025489326342152) (lf 1053952271081603112) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 7084410014100092207262) (lf 720658412006014998) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8634112179769926238370) (lf 936849889374634032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490139)) (node (node (lf 87046201075363972919820304) (lf 125358016593996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177416278150) (lf 828753600028393480) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130307900334283) (lf 100064886702120))) (node (node (node (lf 581639) (lf 1117021359509012586) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1026920777310191670) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 7674593213570546450452) (lf 14966989007) (lf 14966989007)) (lf 1007707)) (node (node (lf 5436219409) (lf 1116978477548617756) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 9150639012831959007304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1044931881311010848) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 1117015860944044072) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 869299194305118368) (lf 5534689829625983565832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1062977070777794724) (lf 127556906319946) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391851)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 1044931879700398088) (lf 128107132035271) (lf 128107132035271)) (lf 7315693645) (lf 1138774))) (node (node (node (lf 352267) (lf 109961632350236) (lf 352267) (lf 352267)) (node (lf 35737416572945) (lf 8043681238323460374586) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 7010483406417541988374) (lf 123709085556937) (lf 123709085556937)) (lf 3187075)) (node (node (lf 12013707411) (lf 15435874344) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1035947767908483158) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913148743045081579550) (lf 7453277329477995986980) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 846764701413228692) (lf 12214517814) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161633475) (lf 6272568599774962565128) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3252619)) (node (node (lf 10773348921001831055364) (lf 900825483422728244) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 5682263784414951669772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449747505) (lf 119856096297012))))) (node (node (node (node (node (lf 548869) (lf 837769595577647158) (lf 548869) (lf 548869)) (node (lf 15302172804) (lf 109956934729780) (lf 15302172804) (lf 15302172804)) (node (lf 129206375243971) (lf 6493920523659648335884) (lf 129206375243971) (lf 129206375243971)) (lf 202317387923504)) (node (node (lf 1663115) (lf 125354795368476) (lf 1663115) (lf 1663115)) (node (lf 12886352046) (lf 8043699252721969889338) (lf 12886352046) (lf 12886352046)) (node (lf 941365585509941392) (lf 8781370837496880168982) (lf 941365585509941392) (lf 941365585509941392)) (lf 3449251)) (node (node (lf 12013756563) (lf 105557411659816) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 1053965465221333078) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 127555698196516) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 2214846491) (lf 136351656640566) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 7674521149379438624776) (lf 55530505183301) (lf 55530505183301)) (lf 9076870068535266394310) (lf 3473785))) (node (node (node (lf 1597579) (lf 105562176667712) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1008926169741606964) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 828753600296828940) (lf 114912724082885) (lf 114912724082885)) (lf 1859763)) (node (node (lf 385055) (lf 8412535038512355262492) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 8412634137495366893632) (lf 12550824099) (lf 12550824099)) (node (lf 1605780) (lf 999900282413105174) (lf 1605780) (lf 1605780)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 1008908577555300392) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 9150612004428334268512) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806339) (lf 936849888703545382) (lf 6778806339) (lf 6778806339)) (lf 3457357)) (node (node (lf 12819095703) (lf 112163608428616) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925227) (lf 85771235524636))) (node (node (node (lf 13221568645) (lf 1117004867103031372) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422538) (lf 8412616117599299239990) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5436465223) (lf 7674521155976508391444) (lf 5436465223) (lf 5436465223)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 8412616103305648078876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091735) (lf 1035937872303800392) (lf 105015777091735) (lf 105015777091735)) (node (lf 794697) (lf 7674584212968361459744) (lf 794697) (lf 794697)) (lf 3178789)) (node (node (lf 85232590831888008332066826) (lf 1026932871938015272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 127554489901094) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382180388) (lf 7674737344151785357360) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490145)) (node (node (lf 123705863938193) (lf 15301640278) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 7674593206973476683784) (lf 40136939708425) (lf 40136939708425)) (lf 1071986469458690250) (lf 112159246352424))) (node (node (node (lf 1122313) (lf 864776894657396764) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 8634058111277509328950) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 7674728321559367811092) (lf 14966972615) (lf 14966972615)) (lf 1941693)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 1053954470104973388) (lf 16644513974) (lf 16644513974)) (node (lf 999919527894007962) (lf 7674737335355692335136) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721)) (node (node (lf 18143888187405) (lf 13422362676) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 6272559592575707807752) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 1044943978355015748) (lf 65427854647335) (lf 65427854647335)) (lf 3309935)) (node (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 127555697967112) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 100061329932295) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1117002666804314164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 7305577262904345001996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974931)) (node (node (lf 9887797105876965343236) (lf 864776894657495068) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12886352016) (lf 1035930175722405946) (lf 12886352016) (lf 12886352016)) (node (lf 1728595) (lf 6494001593950499291158) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 29139004465171) (lf 119852807651368) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685107357) (lf 1117018059967332438) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 8191291207615796346916) (lf 6510338129) (lf 6510338129)) (lf 3178821)) (node (node (lf 2080595991) (lf 12482953274) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 6125012661583527231496) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266164902) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1116998269764829248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333088032240467976) (lf 1117015860944044084) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886871693) (lf 909828289194442764) (lf 130305886871693) (lf 130305886871693)) (lf 958565)) (node (node (lf 1302673) (lf 8043618171436002656284) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 8265123235300205346880) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5839052823) (lf 7674737329858134196246) (lf 5839052823) (lf 5839052823)) (lf 3326231)) (node (node (lf 2214780937) (lf 1008911876090232872) (lf 2214780937) (lf 2214780937)) (node (lf 105015911309487) (lf 675614719150833672) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 7305793449980110340134) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 4362346527) (lf 125357748158536) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 7231862342004387381256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133265261609034) (lf 900805696709787676))) (node (node (node (lf 11074183301) (lf 125353386082390) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 918834385313693750) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 7674566191972782178324) (lf 6375989323) (lf 6375989323)) (lf 206716307161204)) (node (node (lf 3288473613) (lf 8265060165114212745244) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8412697192288196706376) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 828753601639006240) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 120407194837147) (lf 136347495612456) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 15570763899) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132901) (lf 127556101013566) (lf 130307766132901) (lf 130307766132901)) (lf 3424613)) (node (node (lf 1008894837821505680) (lf 123159932829786) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436416069) (lf 828759097586614280) (lf 5436416069) (lf 5436416069)) (lf 1071985919098699946) (lf 1138740))) (node (node (node (lf 79174032212100) (lf 981870486713860124) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 5436448841) (lf 6125012669280108625942) (lf 5436448841) (lf 5436448841)) (lf 16577716415)) (node (node (lf 14027071633) (lf 12885426216) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 9150566957436944203852) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 7305658340891777351716) (lf 6510321741) (lf 6510321741)) (lf 3473717)) (node (node (lf 88521223397517) (lf 15033172020) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 7305577260705321746440) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643271) (lf 1071984268622544976) (lf 128108608643271) (lf 128108608643271)) (lf 3457393)) (node (node (lf 12013887651) (lf 100061329932340) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 7453376393276635529224) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 131407411994831) (lf 105562176487476)))) (node (node (node (node (lf 1204357) (lf 1008906381149601846) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1026932871938015284) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 1044916486805815308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091)) (node (node (lf 702640716170477700) (lf 981870486713958428) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3557187619) (lf 8634103149472806371386) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 828759098526138390) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 85771907383428) (lf 900819985864507432) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 8412724223781565628506) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 7305703377987562766374) (lf 123710025113761) (lf 123710025113761)) (lf 3211591)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (node (lf 13758963909) (lf 6125039683181291503624) (lf 13758963909) (lf 13758963909)) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 4630585349) (lf 1026930675263766600) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 8412553067204515938358) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 5682272796012252938260) (lf 130305886822541) (lf 130305886822541)) (lf 8121147479)) (node (node (lf 1433739) (lf 8043645193033766928412) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 9150593972437638709312) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038389123694614) (lf 7010483408616565243930) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244315)) (node (node (lf 270357) (lf 1008916274136809512) (lf 270357) (lf 270357)) (node (lf 12819325087) (lf 666609718919331852) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 882806693846089776) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 53330676293661) (lf 13690912844) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 8191093033839028895752) (lf 927851487757353094) (lf 927851487757353094)) (lf 131407546245347) (lf 1105960))) (node (node (node (lf 73735) (lf 1117012563415990362) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 6494001592850987663380) (lf 7449862223) (lf 7449862223)) (lf 16712122552)) (node (node (lf 5435957257) (lf 981870486714236956) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 8634085142770878251080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 7231916398394055458848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408169)) (node (node (lf 120409073868947) (lf 1117012562409111592) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 5903588682303826657288) (lf 106115557171361) (lf 106115557171361)) (node (lf 1062977070778040484) (lf 127556503666756) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424615)) (node (node (lf 1008911880453062800) (lf 136354072559706) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455614661) (lf 7453277314084833198088) (lf 114912455614661) (lf 114912455614661)) (lf 7315742797) (lf 13422878792))) (node (node (node (lf 109960827576454) (lf 100066027552796) (lf 109960827576454) (lf 109960827576454)) (node (lf 1450033) (lf 7379562422871689527354) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 6125039690877872898070) (lf 114912858317001) (lf 114912858317001)) (lf 16510599358)) (node (node (lf 1812127763) (lf 14630469672) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 9150593979034708475980) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 1044926384021225508) (lf 53332690034775) (lf 53332690034775)) (lf 3408183)) (node (node (lf 103914654638229) (lf 16643981364) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3359091)) (node (node (lf 29139809902597) (lf 981886979388424244) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829979623499) (lf 8191291192222633558024) (lf 58829979623499) (lf 58829979623499)) (lf 16040911055) (lf 9060401204)))) (node (node (node (node (lf 1335431) (lf 102263910219834) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 123151745466420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 7674521151578461880332) (lf 51132458688581) (lf 51132458688581)) (lf 2023651)) (node (node (lf 918820095354028164) (lf 7527091322972686172188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691405331) (lf 8265042170506912530496) (lf 3691405331) (lf 3691405331)) (node (lf 1720516) (lf 8191147084731138834454) (lf 1720516) (lf 1720516)) (lf 3211535)) (node (node (lf 819742003734659206) (lf 1035927976698888232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405487) (lf 8634103167064992415834) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101198496) (lf 855785095410728998) (lf 15101198496) (lf 15101198496)) (lf 3342663)) (node (node (lf 14966595743) (lf 119859653066816) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 7305631303900850290696) (lf 15369609413) (lf 15369609413)) (lf 128108541542600) (lf 136348502523915))) (node (node (node (lf 4630814725) (lf 1117002668079775816) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 864791189785149494) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062962225558880396) (lf 6272568606372032331796) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575)) (node (node (lf 1695879) (lf 7527172387765978988572) (lf 1695879) (lf 1695879)) (node (lf 105015777091763) (lf 9150503904843137646664) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120885321) (lf 127555698114586) (lf 8120885321) (lf 8120885321)) (lf 3522845)) (node (node (lf 1269787) (lf 1117002666804314152) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 101165137092630) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 127555698294832) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 106113677910173) (lf 128656551526476) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 7010510420318724866056) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411962059) (lf 102263909990440))) (node (node (node (lf 1122439) (lf 1117021359777448042) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 1035927976699150390) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 828759098391920660) (lf 16040730831) (lf 16040730831)) (lf 1007675)) (node (node (lf 9731940489) (lf 8412697168098940895260) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 981896874993303628) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 909828290536620064) (lf 122060489244874) (lf 122060489244874)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 1053967664244621352) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 869299194305052832) (lf 5682263782215928414216) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 127557308973136) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 8781442887394336833544) (lf 114912455614601) (lf 114912455614601)) (lf 15906726117) (lf 14630871130))) (node (node (node (lf 614411) (lf 112160655638556) (lf 614411) (lf 614411)) (node (lf 4362477609) (lf 8265042167208377647162) (lf 4362477609) (lf 4362477609)) (node (lf 114912724066449) (lf 7305631311597431685142) (lf 114912724066449) (lf 114912724066449)) (lf 3195139)) (node (node (lf 14161191059) (lf 15704342568) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 1053962166686400598) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 7674638258362913259556) (lf 123710025195727) (lf 123710025195727)) (lf 3277119)) (node (node (lf 846764701413228684) (lf 119858981978166) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235375299) (lf 6493929528659879837704) (lf 15235375299) (lf 15235375299)) (lf 131407143526567) (lf 3375481)) (node (node (lf 11074289796) (lf 918839882200645684) (lf 11074289796) (lf 11074289796)) (node (lf 99740291233317385855918090) (lf 5903624713299868942348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7315529777) (lf 123154362794036))))) (node (node (node (node (node (lf 155659) (lf 864791193073483830) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 981894675969933364) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 828743704692031500) (lf 129207314784459) (lf 129207314784459)) (lf 958547)) (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (node (lf 11879694480) (lf 8412634134196832010298) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322190992) (lf 6125057705276382412822) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3482023)) (node (node (lf 14161240211) (lf 109955995041832) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 1117015860944044118) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 7305793448880598712356) (lf 14967070879) (lf 14967070879)) (lf 3473729)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (node (lf 11953832472922519257092) (lf 8191029983444245594120) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 9076870068535266394278) (lf 3539321))) (node (node (node (lf 1335443) (lf 981890280943468608) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1026943867054456884) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 1044926382410612748) (lf 130306155323595) (lf 130306155323595)) (lf 1728691)) (node (node (lf 81605370723245044590002182) (lf 9150404801462079504412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824083) (lf 1008911876090413120) (lf 12550824083) (lf 12550824083)) (node (lf 5839151175) (lf 127555698081814) (lf 5839151175) (lf 5839151175)) (lf 3211543)) (node (node (lf 2214780949) (lf 1026922976333217832) (lf 2214780949) (lf 2214780949)) (node (lf 12953575607) (lf 8634112177562782056544) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 999900283486847014) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 14966579351) (lf 13422477384) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 6493992579054663139336) (lf 56630151028807) (lf 56630151028807)) (lf 59930564976683) (lf 819740903148535836))) (node (node (node (lf 10000375941) (lf 119852807929863) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 8486403093894271664182) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6376005711) (lf 6125012668180596998164) (lf 6376005711) (lf 6376005711)) (lf 2023607)) (node (node (lf 1187857) (lf 8633977032190565351452) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 1053952271081717832) (lf 135802505339063) (lf 135802505339063)) (node (lf 991329) (lf 8191093047033168429088) (lf 991329) (lf 991329)) (lf 3195173)) (node (node (lf 85232590957989897410068490) (lf 123151745466408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 101166881873968) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425541) (lf 8191291214212866113584) (lf 128108474425541) (lf 128108474425541)) (lf 3514795)) (node (node (lf 123708011454621) (lf 15435874390) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416071) (lf 8191102041038283653128) (lf 5436416071) (lf 5436416071)) (lf 1071986469458690218) (lf 9060401192))) (node (node (node (lf 2751602697) (lf 900805692213231644) (lf 2751602697) (lf 2751602697)) (node (lf 16040468655) (lf 9150566945342316298294) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 7674737328758622568468) (lf 16040714439) (lf 16040714439)) (lf 1933500)) (node (node (lf 11879456905) (lf 426024) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 1117004865827684428) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 7674755349754201849888) (lf 6510321755) (lf 6510321755)) (lf 3375413)) (node (node (lf 10478164982626875818004) (lf 13690830900) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5033730115) (lf 6493920521460625080328) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 1044949475913236548) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 7674701293364533772296) (lf 128107132035209) (lf 128107132035209)) (lf 7449960551) (lf 16644137080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618528822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 112155958018100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 7453151215494289850380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974899)) (node (node (lf 86321394720901) (lf 900805692213329948) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 1116994970223034426) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 828753600967917590) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 3557007381) (lf 125351036878888) (lf 3557007381) (lf 3557007381)) (node (lf 12953559197) (lf 1053968763756265558) (lf 12953559197) (lf 12953559197)) (node (lf 6510338081) (lf 1044949473765752868) (lf 6510338081) (lf 6510338081)) (lf 3195205)) (node (node (lf 4228112411) (lf 119859250413626) (lf 4228112411) (lf 4228112411)) (node (lf 13758931139) (lf 6493947543058389352456) (lf 13758931139) (lf 13758931139)) (lf 9076870067985174806694) (lf 3391869))) (node (node (node (lf 1089541) (lf 109960223178824) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508168) (lf 7379535399074901999670) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130306155323589) (lf 936849886958714892) (lf 130306155323589) (lf 130306155323589)) (lf 958517)) (node (node (lf 1433745) (lf 8412553052910864777244) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 8412724209487914467392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 7674755344256643710998) (lf 52232641470535) (lf 52232641470535)) (lf 3490073)) (node (node (lf 270359) (lf 1026926274868150312) (lf 270359) (lf 270359)) (node (lf 105015911309471) (lf 792708309060026376) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 7674737338654227218470) (lf 15369789603) (lf 15369789603)) (lf 3359063)) (node (node (lf 4362346525) (lf 126457259802696) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848774) (lf 7305649318299359805448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288176133265261609002) (lf 85771235803164))) (node (node (node (lf 13221666949) (lf 125353654517846) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 8043699250522946633782) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 6125057704176870785044) (lf 7449731147) (lf 7449731147)) (lf 136905775456441)) (node (node (lf 5435957261) (lf 8412634117704157593628) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 8634058121173113978952) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 7674593220167616217120) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 102814874558611) (lf 1008926169741606952) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 127556100513854) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 891820490707484740) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 1008911880453079196) (lf 125358956118106) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535120437257) (lf 7010555456314998652936) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 12214951990))) (node (node (node (lf 900799099506311300) (lf 1008892084880736284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 9150611981338590085174) (lf 12819226791) (lf 12819226791)) (node (lf 6510223437) (lf 828747003898052630) (lf 6510223437) (lf 6510223437)) (lf 16040845503)) (node (node (lf 14027202705) (lf 13422362664) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 8412724216084984234060) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 7453232293481722200100) (lf 6510321693) (lf 6510321693)) (lf 3506485)) (node (node (lf 86322065875085) (lf 15301640244) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 7674512142180183867400) (lf 13624713411) (lf 13624713411)) (lf 128108608643239) (lf 3482023)) (node (node (lf 15235113123) (lf 1008906378532012084) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 7674737322161552801800) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407411994799) (lf 109960223064116)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1035940071326974004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 8781316788803793485836) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 7526974222789667537028) (lf 1008892084880834588) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187603) (lf 7527172407557188288576) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 7231916392896497319958) (lf 14698569923) (lf 14698569923)) (lf 3260685)) (node (node (lf 1237015) (lf 100061329932328) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 8486511200076538052698) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101313232) (lf 7453277330577507614758) (lf 15101313232) (lf 15101313232)) (lf 3227975)) (node (node (lf 10805829787) (lf 109964048269376) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 6493974564656153624584) (lf 125907840344261) (lf 125907840344261)) (lf 136904835899593) (lf 3506557))) (node (node (node (lf 1409392645) (lf 1026930675532202056) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 8633913996089433210934) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062963875027697860) (lf 5903633724897170210836) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147447)) (node (node (lf 1695883) (lf 8265006121918684200988) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 918844280918343752) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510272585) (lf 7674566195271317061658) (lf 6510272585) (lf 6510272585)) (lf 3277083)) (node (node (lf 172041) (lf 1026930672914726952) (lf 172041) (lf 172041)) (node (lf 12819292335) (lf 936830094205911060) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 891813893100847152) (lf 15772442819) (lf 15772442819)) (lf 3440987)) (node (node (lf 4362346513) (lf 119860458373196) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 1044925282630533128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407546245323) (lf 1138728))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 981884780365398070) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 136905708339384)) (node (node (lf 3288604689) (lf 1026906483659030556) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 9150593976835685220424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 7305703374689027883040) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 6862900449933387776138) (lf 1026943867054456872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 6124949611188743929864) (lf 106115288670369) (lf 106115288670369)) (node (lf 1044961022799544484) (lf 127556637884486) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457383)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 7674638242969750470664) (lf 128106595147973) (lf 128106595147973)) (lf 893029) (lf 13422911560))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 7527172404258653405242) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573325) (lf 6493974572352735019030) (lf 123709085573325) (lf 123709085573325)) (lf 15973728446)) (node (node (lf 10134659219) (lf 15033172008) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 8634103159368411021388) (lf 105016045559979) (lf 105016045559979)) (node (lf 105784551419033653416149022) (lf 828759099465662500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359035)) (node (node (lf 103914386137229) (lf 109963377180726) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 6051207670890045292552) (lf 14161600707) (lf 14161600707)) (lf 135805324288199) (lf 3391859)) (node (node (lf 55528894308389) (lf 1008908577555300404) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 1044949471886704648) (lf 58829979639883) (lf 58829979639883)) (lf 16040911023) (lf 5771788299)))) (node (node (node (node (lf 1597575) (lf 1116994971229945914) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 125351037157428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 6493974566855176880140) (lf 42336231399437) (lf 42336231399437)) (lf 2023635)) (node (node (lf 253969) (lf 819740899860201500) (lf 253969) (lf 253969)) (node (lf 12550856883) (lf 8412616123096857378880) (lf 12550856883) (lf 12550856883)) (node (lf 1720468) (lf 891813891356016662) (lf 1720468) (lf 1720468)) (lf 3244303)) (node (node (lf 86871553228934) (lf 1116992771199516712) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 9150621008329054142554) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 882806693175001126) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 7674566185375712411656) (lf 13758931077) (lf 13758931077)) (lf 1117020816129425608) (lf 85771235426332))) (node (node (node (lf 9463472261) (lf 112159514869836) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 900819986804178998) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027648652) (lf 6493929535256949604372) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2040055)) (node (node (lf 1433759) (lf 900805693153017884) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 981894675970048072) (lf 101717107957927) (lf 101717107957927)) (node (lf 712777) (lf 6125057710773940551712) (lf 712777) (lf 712777)) (lf 3178785)) (node (node (lf 50029859676187) (lf 112155958018088) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356162593) (lf 127553416159254) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426180) (lf 1071957878195994672) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3318163)) (node (node (lf 123705863954589) (lf 136353133035596) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 7231871349203642138632) (lf 1646665) (lf 1646665)) (lf 131407411962027) (lf 105562176487464))) (node (node (node (lf 1237127) (lf 10469310492) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1053942375477067830) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 7674638249566820237332) (lf 13893198023) (lf 13893198023)) (lf 1007725)) (node (node (lf 10805715085) (lf 9150566931048665137180) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 1008918473160179788) (lf 12886417590) (lf 12886417590)) (node (lf 122060489244826) (lf 936849888300892192) (lf 122060489244826) (lf 122060489244826)) (lf 3260715)) (node (node (lf 1286173) (lf 12214255668) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 5903624711100845686792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365607) (lf 127558248497246) (lf 61029808365607) (lf 61029808365607)) (lf 3457387)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 882806691161735176) (lf 128106595147913) (lf 128106595147913)) (lf 15906726093) (lf 15033491552))) (node (node (node (lf 1155211) (lf 10469687324) (lf 1155211) (lf 1155211)) (node (lf 4362477585) (lf 8412616119798322495546) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556881) (lf 7674566193072293806102) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 10403111059) (lf 16643981352) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 1117012562409111638) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 8191147092427720228900) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 123157516910646) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8338874188302428700867) (lf 828744803935240200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941383) (lf 3408249)) (node (node (lf 15302172834) (lf 981890277923356724) (lf 15302172834) (lf 15302172834)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 202317522370640) (lf 126453166161972))))))
set_option maxRecDepth 524288 in
private def p25704 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x368a714c0e91c5135c60308d709d4f09cc71f4ea58bc2199a751c53700593a860cc812380be048a74fc0df012b01fc04a428184a2035c19f8280823b017c0cc811c9b3714546cd472d807e03740ea46b780f21ada1dec06307791ade0a382390e5a1ada74ec0ed09091c8e37f87229b87010c6e146b18f121ac274dc077019a00e40444e9983ee35fa74bc19901891b6e36d82389b07020c6c14e9580ba010c03846a188ca163a053c6a1014d3a4e0218d969d230f7c0384e8f81de37ee22d80c48da31b44046411d823a00546fd4e8d818a008408f4e8b84ce0a2a744c0e3030112c625884af1b093a1e70b868a9d0b015403e86811cd53a0e3b9870b0e120d1a740c3691ccd083e10780a69c0f09547034e7f89e2361238fc78b0e3d39f604182610189104604284108d370154053869b0f121a2c03580031c1139ee07581cc882b021420a4e7980c2098c0624e77879e11ca73ac0b101860a1a2afc55f1b0939ce31e8d849ce300c40464e6f81620a2a735c44300aa0da47354e6d80aa39ae1e483ac8d3f029c34f868f00d51a9635280a69cd302b405f82869ccf16a41ff4e658d36029a704ce0904191c4e38987890e1a0e1a3bbc7910eee186a711c04d0229083e711820e8dfb1d8c37e4e63817e0a2a354c6a90d69384e00780a71c2619f2370c73f0dc1398607b8e5e8243017c0904e5f80be069c08f4e5b80be03dc72d47118ef61c4272ec0f71c79396e0cc811e8e3b1bfc38e46d18da2029a72cc1e103f91a7634e80a69c2b0bb40538e15028508d617682349caf139c24784f509a5395603d82348df31e4437c472d8ec61b7a34cc72d0dfe1a621dac06308b20db41da4e3580fe038471a4e538f021c12728c64d1c9f198c3bf87910f1d39361ce85588daf1dbc36b4e4b815a02e40364e4980be03dc09047358f221cd2723c27d06811e063c187808d471a8c0534e458c5e0a4c1564e43838e0d72720c2930555381606f8e049c7f117406246c981ba1b2271cc62f1c7138f602f81a5058a047271cc2931c711b6e0538e130db538ee0ee856304211b363bd86cc8d1f1dec3474e2580ae029c712811a9c730aac6ef82f28def1e6c37b4e378c5e0aac6f6864c8d271e2c3494d858c36198c6c287749c1f186c70787489c6b012404a4e338f161b6a711ce230d9938ae0e383609c43016471546d18d361e2434846c980fe00fc04a4683807e01040bf46818e3a029c34186a48cf71b24368867b0d021a2c38d8e209c631a7c0534e219c4201aa717c0a7075a1a7c38bc77b0e2d38b6368873f0e3538ae0ee820c9c53010c6ca46e381120a04349878b0dc501b6020806c9c4f021422b80c48d531dec3544e258d52388e3bd869e9c4300141d64e0580fe05cc7024e1f8ec61ada70ec1f71601386e1f2849c9c2338443644e198f121b22359c78b0d65385e3c487129c2b1acc709c78b0d39056e040815a8d571aac3b186ce9c231e243454e0f8f361dd2102c083040936860428da09c1b1a04368475b8f221d6a705c26501c20a1a704c6d1014e1a04351420584d609120ffc1ff002e08120aec08102b9381e0ee820a82bb03fc0ae4e05808e0252039c05d00e5380e030826f03be086a3b6c6010d0f1a1c3b64e0180c60db41dc4dff803200ac0fe406f808a01ba3c6c78d0cc537f607382869bf703940364df9873212726fbc08102b9377e6ef86f69beb07a40f586289be716543284df1812210fa6f7c14102cd37b63bf86e98f221ba26f5c4911bd30e5424e46858f021a1438283409bcf124424f4de18cc6144c6f0878e9bcb190c16e86549bc7369401647018e021bce3cd86f29bc31e443a14ddf8f361b9a6d3c2ad0dd7198c6d386ea9bbb046415c47798ef2186a357c63f0ce51a2634486ae9bb7013410047338f361cca6ecc1c70a391cde269861b0e6e1e0c3bc472f8f361cba6ebc303060a0a9412146b98d7237563c186ea8a77009c014853a9ba702440e2817c9ba307bc136824284ff09ac12041b784fe06dc1a34dcf84d2090a6e6c5e1073a10da245c5df080e10da241c4830162122a6e5c1e303c20c1a6e4c303060e020c0f0826b0485371e0f082409b8b0c841814dc380ba039c0364dc181f60452212c375084936fe042845f06ea10526dec0f7022936ee08a8027040536e60568db7816214226dac0b1018207326d9c063076936c638c8daf8ec61aaa6d6c3b70aef15b42bb86289b5702dc05e802c9b53198c3a68da78f061e4a6d2c1e303ca18a26d1c06308be0ed26d0c4610829367e03186510c820ef26cec4690189366e22d8d99833a142232bc6410cad365e07281d580ba01b20e7c1d5015a073a6cac05d07ce01c26c9c63f0ca9364628a845b0911363e02e83e500e10a2607582889b1b03ac1ab828a884b021422f840c87c702141b7842480df017407483e300dd109621284570819362e33183410f1e1e443814d89861e199a6c3c4e90cb60fd42ea84d10cc61ccc6c2c79b0f19360e13682449b03079c12045b18cb617541fa85b09aff18ac32685411afb1dfc3a5c7910e9535ee32d84e907ea13526bcc479090203126bbc10702b135d62498495005935ce32e8299062a0bc26b8c1e704d20882553caa7097212f454e4aa79532130c5534ab5956a28fc2618a58956b12e425e8a4295572aac55a84b7154135be236847115e9) (q (ReplayFast.packedGroup 6 0x17fa7d2c76d0ee93e8e3ba874f0a7d3e86009802304053e7e32e87469f2f1bc47cb4f9d891210ea7cdc2931b4d3e6605a80a9050d3e5e3c3864c9f2b09a40f3821a9f27012c04c41ed83da07bc3144f918c5207bc1834f8f83be086a1d7c563075d3e360758f8b833603127c4c4290ccd3e1e0758f85833a03127c1c46707753e0613082869eff09846e34f7d8bae3d5a6becd7d0c99150e29185429ef7180434387849ef304c45fc4f778b9a177c2064f7585be19527b9c0ed01be30427b8c4cf07f1050e0c680f502853dbe2ef85c69edb09bc10c4f6b88663d1a7b4c5331ecf19243144f65849a076c11b4f63818602c410d801700e13d860cf80ff02493d7e0d082fd04d60cea146c0e101310a1614680af05093d766ea87049eb70c6c14f83009eb30d84764851c9eaf14842a04f5581f2055a7a9c39509493d46248849c9e9f09b46e34f4d8e9a1d727a5c62f0ee93d263ba86870c093d1e07180989e3b174c78e4f458c2e14fa7a1c49109453d06248839d09453cfe1cc84a48df71bec6ea8e449e7b14ac2e24f3b838e0d6a79cc40709b93cde35d87929e6b0e0424e4f3382a2137a798c70f0e513cbe08984a29e5b14bc296802c9e57124426e4f2982a23c9e24884de9ca7394c1a14f25838a06fc06242f58f1a0a4c37b82f49e470c2c33347258e4a1ce2790c29305e93c7e0f082429e3b01f403d85b38a4616ca78dc07f01be031278cc2a91e2f00540fe4f158cca10da743c3ad1d0e01aa6fdc19d01da37ea789c5310b893c46066841f00761b42787c3cb07a23502786c2671e1711742fc4f0989b235da783c0e71b1f01146c74f0581f2065c0b581569d8317747604f0382ae056c08384dc9e030a1c06184849dff12ac08d4efd834a047a77dc0ef050d3a8e29c8ea28aff1334284457b8af615fc31446fd8922138a18cc6fd0631398e0758e6286f30de41bb86289c2b01ec12b8e148db701ec12b82ed0db53bc6132834d1de13be62ae83b89def11641db4ef59b2e066400a811e9de7066408f4ef181de0a2a777c4470e153bb628a81d29dd701343b1c7631dd3009c08a4ee786ae03ac1464ee586a6199a771c2b302453b862ef85ca8e031c041a04edf8be219c276ec0e71b7538f671e801503a93b6e29585529db30694132834d058a0cea76bc4e70cfd3b5613382869d2f017c74b4ed3817e072a768c0ef09093b3e13282889d9b13340a34ecb83520cea18fc31f01893b2613281a91d1d36760d48d9c9d8f14442394ea7834a017c7534ec588ca0ef26cec2731b393b0e23283ba9d8314ac2e54ebf86da3af62328db285e30a4c1784ebb9c82377c1784eb98842022a6cac0e91b293ade22c8db29d6b0aac374870306813ace2b983bc9d630db46d94eaf80560e92756c70f082e0e226e5cdcb03f93aae0d485089d0b3a1419d4ea986da0ef2748c01d03f93a1613986709d03082c73bc2b305bd39c61b283ac9cdb11641de4e678bbe199a732c2c51b83069409142c78f12370408a854901fa18a4163864f05c938ee2a781fe8863038c21880989c73198c384834286e30dcc1b886289c5b06443854e0981ca36ee02081d49b5b093c11186e2955703dc725811e8dc7033401c86e285b303dc08f42d185a2188416c4aa79c5a0eb2371c0770dc51b4603b86d08f370164704420f80b2083a3ccc0631b591e5e2258e848cf7016c33d423580f608d23cac0d51ced1e4603e8e668f1f01f4740478b80b638ea3c4c04d1b751e0e5538aaa8ef7018c7484779888a39b23b7c0771ce11d9632e8e388ec701340fe406b80aa01aa2d9c6590b6516be32c85ae8b5b19642d644d18cb613422a1c62d0a85050e03c814284170164105408d80ee023211bc07b046d051603c8144828f01e40a343ad80b60eb2044c07701110fee03e83fa8757016c1d543af80b60eba108c0590421083602c820c8237015c08d43f980fa0fe21fec07d07f9022e03b808a855f18bc15742ad8c5e0ab2158c62f05610aae31782aa847301ec11c43ff80fa0ffa326c62b0c990bc632e82f089ab196c26a44d38cb6134a17ac65d05e90bce32e82f28a8b18b42a2453f8c5a14fa2a0c62d0a8101b602f806c8ebf1e0c3bc47558f061d523a6c7830e991d1e3c8878e801f1dec007470b8f123992384c70b0e111bc638586f08db31c2c36c46bd8e161af23a2c7470e891cee3a3873a8d771d1c35d47598ede1d7a3abc76f0ead1c963b787248e9f1dbc3a7461b8f36186a3a9c79b0eb11d063cd87528dff1bfc3a0473f8e7e1d9239ec7630e791b0e3b186c28cfb1e2c33e470f8f161c3a363c78b0d8d198e3cc86628f271e5c331478f8f1e198a3bac7950cc519fe3c986628c371dd430d400f8cfe003a33ec67d001d381e02c8e069c8318bc7204e578cb6395a6f9c6411be537460418dd09b9f020c6e7427f810609fa6e0c04d1b81371e0418dc69b2303b46c8440d810a103204ec07f0139026603f80988433018410c440f810a103a209c085082508860308220843b018410e421b80c2086a10fc061043d092604182488483020c12042438106090a122c083048936060418d80848f020c12343b780c60eda092c05f024901d602e8074812f01fc04b409b80fe026a08fc05f023d01c602e80709aef02046bb4159810205620abc08102ad0ee603183b88777018c1dd4da386ea) (ReplayFast.packedGroup 6 0xac22c4c58d0c3a162264ec4070b89215e1b483f8909b1ba4155484b83ee3902001c00d00063a1a329c63f0ca51c3e1c4870f0d191ff631f86508f930b7c6c947c7869a3b5435747c5909611ac031805d0ffa1f243e384b70f820fa41ca846f0f89210640a8b79025e2e5240ac06100be04c409c8c748ffb1ff4425846b00c6017440a883307de193c6c947fd909611ac031805d0022007441987fd07de21042cb8203193a21323fec7fd09761fd2420c46b00c601741f783e90b2e215c2378395108132760fb80ab01760a2c02f805d193a2e9c0988c88993b018c02f805d044e2ddc64e8bae9d6b0a4475a50118dd21c0c807c27d068d3fde2568c869a2b1fb40fb8828993b12b464e4ced99da08a468a4c9380c201745e28cf104523462641c1f71efa2f663f582aa970f0d941c3484b8172212c05581d300be01745c38c83192604bc5c28bd91711324e641863f00ba2e7c5ec86509907017c098813918fe2f646414b879096324c5c34d6986260b6a649c84d002200741018d6919263fda806cb61201704ac5bb5009844e04dc6284ff7817a02ec05c80ab00ba142441984911bd20a2c2438cfd044e2eca6b4c7c909761f1a649c2250446324a6a3cb7d02562d9a649c0bd017602e4055805d0a1220cc2488de90516121c5eb484d802200741018859109a12ec3e487fd03ee215a425c63f102b364c16e8651109620525ecc0bd01562f62640c06100be01746408b79026e30ea640c06100ba04c40958b6290b3018402f805d10b12fc632d8e0e902b20cc2cb884d00220074101806100be12ec40a87c90ffa215c08c81f7190d2136008801d0406018402f805d0f8e1fd442681f710b32e940988c86909718fc3288d9305ba20cc2ca8859200d20ce419884b098a20ba419c4bb097e20ca5ecc59709112e1e5ec8bf119262e1c02f80b90156074c09c8c809927018402f8bf119262f645c38d9305ba216432086510b2a35a242cc4bb102a216410487c897e32f640988b8780c6017c02e8b87095a2fc25ecc05f00c201745ec8bc70262324a64ec27d10492f663e38d930c7e19d45ec8c9d017602ac1138225051618fc3288011003a351c67f8ff70b2e080a64ec05f069a1f1c113813119392f6631f86510cea364c02e8bf51fee3bc42ca8bd90f8e214413e8209104a0b744074d6980be018c05e80ab091232c46b483cb095a20ba803c851101e08243e35005825e2dfa355c2110d56046a801c1d3061e07325edc22317b5400605d80ab05153ffe190830b06b93ff63e587e383ee1f8a7fdc06100be0cc414f82da9ff3089c1128cf690731f04404820910713fde05e80ab091119ee33d820c9feb188c31381f09fe7067c08f4ff186ca0f0c1d54fef84ba08327e8c03f1fa13fb600c801f004a00ac6ba84a09fd7119c1db4fe98a6217327f3c0c10162074a7f2c36f08193f8e32386729fc313646fb4fdf9bea08627eec30d0ccd3f6e26781469fb3063407a811a9faf015c0ca86a29fab0df43144fd384aa08427e8c0dd00e13f3e1d1804d0ab13f360b88f549f97072423f851a9f93118c2de837d081d3f1e792851a8e731d6439c4f5b86163d6a746c05f1d193f16030821b004603127e1c77f0e9614fa39bc4eb0cb60a640a087369f8319143384e6d87da39b41f84fbf808201ca7dec6430b3a19427ddc617055d3ee6291853e9f6f191c19386749f6b183c3264e438cca390a7a7c66502fa05ec02380989e8b3d3c2e24e51880e10f261fc529187d374e6ea874d1e8a0ab2637c5e70a4e16b2636c47f0122374c332843a988f012c04e46eb8c5e1baa61ec74d0ed51f4627985128f9f1f443e78c3d0fcd30fe2c98552987b0ae46c94c3586d2384a424c637103b18ac32e8e50902711ec28e48059f2e39123eec5090ced1f3e3e782b91f5a3ecc3ee8081100a1e8c0a08c6f02321f6a402c7a9098e1f823ffc5e50ce51fee2a087eb8e9e1bb23f4c291021e0ab23e6c29105591ef603f808102fd1ea6187807f01021ea23d9c2911c6d1bae3758e408f6318dc3d7c62b1ca10ae615c82e48f57021404084ff09c11ea60e3817c85730ae43e6830f1f62071c03f80810c5e3ecc333817f0b9e042c3e887dd0fc2197472284e70dd51e9629185408f3f0fd426842b9816a008c10c8fad05721e7c3d2810f0fd11e9600980a903aa3ecc08787eb0f721fec0a087a502321fe23d2c08118da2dcc10480690ffe37cc3f8479f8042004c08a80b5004608643d487a50f3e1ebc08c84bf0f5a3cfc6f987b104061ecc0fb8209190d0ae60108013022a3eb404180810f7a1ea43d587a505320ab437386f30f5e0a6415c47bd900a00840098115016a008c10c80a903aa3eb403f808110261ef440e811918762d6c61a822706ae30fa409c8050042004c08a8de7109120160108013022a3eb403f8083010220143f48c3d05260ab437786bb188e13ac6f38812988f04bc6f381670282204a61ecc3d186a0d3c62142b98c7a046461e82b8986b30d45fc8161186d21267d680b50046086414c808301023edc15686e71f6a30f408c82b5109205046234c3d987a0bb461a4fb781021fec3fc8141023230d27dac2990de61bdc17981411092377631e8ddc9f67021404086fc9f6301fc040817c9f5f004c01181fc9f5b02cc01081249f5713cc2694fa98ad618a27d3c7750d0e))) (q (ReplayFast.packedGroup 6 0x44f63c687331af537262f0830d0c46189c7268dc9227e44f421e513f8c4e0c342f086231c9a3724249841508ae10fc89ec16f094944ee1ce836f081d44e6152852f0c5144de2cb9062a26b17444f351158ba24452899c1c306b9427e2468619213d44c609e8302a1d30c6c14f90e8a15f188c297852d215e128a897c48d093944b605f81a91bad423e2f0908ea25717847ee509fa13e128a531ca6309d22942894cda503f9446e321829f061a446a893c13d224b0a7c1988302a2470a7c1988300a2431d1c88fc703068d44762f28600a2370c0c180814b029e44666e790e8a22f343464584b31a11234627784ed11a144562ec89bca1bf118c8695079861641e486f51138bae2782426cd7f0efe185c42651118c1e2f62887c6130559443624784d0a21707dc47b4aed95da13a42738af495db2c6c2768aeca2130b941ad51078c9214d431448e583ee23fa46fc8df163613ac47248df89ce13bc46f51059b9e0c0287fc6230c3e43fa881c307060609ac1215101a202225c2758a24a203139c2778894916b22d427388b6a1ff08542c750fd892212746f3836f21f7013c1d250f982161f322a1d0d50a851fee3fd82b091a743e446984ed11c943e627884ef15e943d687a84ed09de233a551c10b1bcd22ce4598aa309e222da459c4ed09de22ca87bc4f110dd43d657784f111c143ce3aa8568a1e343c450984f1112d43c627684ef112143be24890ed80a2013425150eb853e190c31450e9823e0b6a6c2c4e71b091a16342864ca1cf0a7c1844d7d8ba635f47dc50e583ee23b26d4cda91f71438e378860f055543860138242a1bf0c8483850dd85221c4c155415382a60cd426f90db8c3e19d286cc5210c6635fa86bc2910c76186a86ac7eb0561434e31f8670a1a318cc326409d80920272867c29105553f561bd8fd4a197174c86550cd86160a7c18d8302a19717544dd50c9836a38e2863c4570a2d431624c815509bd3d5e0fb8f56a18718846e250c18bb63f0a85fc331217b191c33a50bb86ea117c2075071a0e219d26c2c291091e361285ccda90a8142de320858ea16b02c420a50b389722bf2858c0851aea127424f836f215f044401650ad882a115c21f50a3836222e225bc4b72146131c56a44b795b62cac25b8b12a157043c6e950a9873e3cba853c0f9022942967828518874f03341d350a3898612f4582483ba03a20ea410d01d1041404e809855aa14318ac3178800a13f042c156509d85220aba84dc47d018902f600f80bc8b67174c2d950998c6e193205ec0bd08290df61be8414a12f0cc432386789bbf377c17850958cba18bc7cd509188c609b484850938c8a163a82dc5e520b54246124802b0829423e1cb8c3ea11b067c07f8158a11703b42445079864241e280cc7470cfe1dfc6ea90190c9942262c6877e9ebb3d741a350878032080a842c19706b9420e05f81d2a103163c2c385951b6541fe05d802ca0fb11ec28b507b872e15623afc6f105591d763af875c8fdf40743f750798cee19d4322867aa0ef18fc33a42f58cba0bd270ac18f1c291b6e0c786da8d031144340506581ca01d23cbc0d50f2d41562eb9064a0a7189482a502f807202327edc1911fb53bfe0ca8efe875f114c1d74eb9819e3ae27c6c2651f1908d612b82348f23113c3c8478f88961e3a3c5c2590f1507a60f49052a05b110c8174037806e40b26c6c2671b19150e2e985429fe703fc7f94c6f8ba231ba71ec0e71c791dee073877a8edf03243b74dc58616371279ec5dd1e79041e0d18106a06b09ac81a4f0983463c226e8c5bf1ba136061348d8099f71044207849106de128a001c56300052f56234826d01892ec65ea8bb1044e33ea5eac223044a2f5283ac15901f2128a839c62f0cba1dd2838c621060141be3c0864ca0db071c28d506b8b221942834c1df0431419e14f82d2a0cb07dc2a05063893a418630f8650a0bf0c84339505d864e3f8a82dc3131fc54166131821ea0af009c00a8202a0ab37441845053857e0872828c40d1d81413e2eb853ea09b14ac2ee85549eef3ddc2e3504b81a6000a824c62705ad19ee231826d0b8217e2001c0030cf53f4e0ee8fd2a08f356c6b085a91a652bde2e885d90bae2bda7f0c6490a521612083c1071fc141160d18f549bdf13ac6f750438c520dc4820c535005940be1b3841907f13cc62b98fea9b9f079c6e74ced99da089c81745378bbe14dc20285c48e27217c43981f711090e1e1e68421007611141b283870e263fc21c3c3cd084200ec06784bb070e3cc42394e1380f203d40c68e128d0301e402d84a903221a047f8503f80ea01cc05880191b653f0e31985211f8619327f7c5631fdd40f609a8b74a077137c20a503989fe146a81bc4db02b140d617b8dc6a067042c25250318c3e189c16d502f844a33e2816c1650196022a815c12b170540a61c08f42a04f187c24f4e918c46128a6a7c0111d212f860ec820a97bf2f7c5f083d11a9d2f7e1e583c317bd37b63268ded0559409633383550a31408e0ee879aa0431fac2a24e2184aa3882368c3c317a50e9e12781d90da202341d386950d9a083280fcb77025e2e4a7cbcf970f99407625f87d8a03717ac3394ffb8c8e3fea80cc60f0559405e37686d70459405629185d30a812f6e5ed8bc8a027168c2d085290ab13b56290853e9d0f153c6ed458d8dd2) (q (ReplayFast.packedGroup 6 0x45e429185d30cb21c9414f862d130a272c31e84031b0a2752201ca130fce1f94310828f0c4e0c34794815109c614142018cfb137e042c3ac4cfb894605fc2158cfa9d33174c5ec47258e4a3a644ed51118cb213a489e5041a222150274cd19323221c942e98523138618d474c88f68a6714cc82051938e4a284c4ee512f870244ba8c8c72512d93e461c784a28e4b131c3924db7821639ca392cdb70e4939ce1c084a48e4b284c7c8917909ce196c392862d13ce148c4c28e73139545e650989749f23284c7c8815113a93e4650989d5061a0c0c2488f290cda3e42392c5d313cd108e392842288070544248917909c642a4201518f8ea21d2c38487690682457e8af8600a31b250c274894ea31741dc8bd8508a3130b7c329511b83ee23d22d7c5230b5d1e960fb87a49f233e4488151138ba2444a6d4c6591b51100e201875c94270c34509911aa30f42a41c7875ca30b1ba484f87768fd745a430247a5a19e1fac3d251838cb619644e94bd997b21e928c0c67f1baa1d3415586170a813a0e7418604987b30f4302511d8e8e0c4c3b4911d0d5d2c7632d8659163945fe0728180a2fb149c31d85e70ad308242b4517b8d5e11a483b5179861a440c183849103d9446e88d87c8a2ef1184284517588c63f5420a509b88ea426a39cc7390b591bf60a886fca2e70dc41d24e738522123c739517186f20ef28b7c2711fbd45b62a9805103f945ae2cb87fca2d31a1c3835167818609b43ee5165820604828b1c6450ce5458607681d30182121a8afc5e522bb0c4c357515b84fa265a8acc73309a5455e13e88f4a2ab012c0bf51539b9e45461618300942744ec0a88a12a2370cc488d47678e821d9a8a4c99f04fa23da89dc321229144e6230840ea26f09c410c51318522369a36ec1db001e1b7472a512d83c21ffa895c5290aad053e186814ea15f06e41a34a5589a2295426a498392f217544c1414fa24a052c0a790aea1d305ec0bf80df013142be7ad8dcf0c8e43a258cc65b0cb22c627b3c5291ecd3e76059912c995f01fc04280a9016e3e7257fc75d060113d627a90ae945b020401191029067047c168437f861a28b4419837e945712f45044a2588de11c450149ef897228121bfcf51145a36dc89b912b06fe44642d889ee942718fc190913f0d5e11a428480b322a927be2418a25143a284c51589ef14120fd408c846d195e2bfc09081110945446620890df88c2437a57fc493092a104c0908cae945b0dfc5164a55827a2952516c4b7144728b425d8a2295db149c2f385ae8f0718dc31a89ec8b63131425d8a0489eb02ec12144b7898e130450e437f86fe12dc2488f2902a2141489d84e2896f0dfc18688330b6212dc1bf839d073244546db878315fe042c2638aed09e936ae181830501061d72590c4bb1395295627990c289eb295431784f51b4d16c625b837f073a0e642d8899e8c2b020404183048b630c346db8aff02163724190911515da29542d884f30c292bfe190849f0c3e44fc3398dab14e711a46cc44b786fe0c3425b88338cce152c3fe44b786fe0e8c1cc8393073a44e4186833d220a44543178db7106612dc3ae8659098e2bb4331878d0de21ccc57f9119061a127c2468b21226229ca57fc4bb15fd2c8619e830d1641446608582ad09eb186414884f496432c8419a9118a2730dfc1cc8dc913b9441605480b303a63ec2857c30d0eba00b40a791029b6f0c34892814f1b6d372626084c9158136de1869125220a052c08f4dab861a06040bd8f93029636da3aec2a5054e00b21bfcf5106fd1d662768da686ff3724279830d0eb218fc3e2875d2272455c2518113022202dc23084651b5642bc1bf475d861a1d646e4863f0eba45441908f748eb31d6424e5149860a0c0c041862122a5369e3178da6a187430c89f514586420d6a8a0c3212211372624e875d0c3e44fc7ba87599b9212343ae87590c5e450427a8aed0c5e445452a867f1baa0a4481982aca283131c3ac5119827a395e0bd817f01be074a590c9e713aa29ce6bd8e5715cd295632d8659164113d65338a6114aa29cc27a8d8694cb196c32c8a64a15b13b42738a4e965742b421e4b1b887a038c244475d861a0a7c1988647224a0c040a5875d048607b488c90be8ebb0cc414f8301018609b428490968eb30c348a2875d09223ca40a885050946138c08583f32256103c0159103051e188415686ed0eb2277483589db18de27623aec30d22824524251810b0222397c882912b0eb91ffe13082428c2b2c6c5958a6b15ea0fd414882ad0dda1b9c3ac873318de134459486150c8a1ffc2d651579b3214247d89155834644b28a4d141061a454419091190c3e45528a0c30d228244ac8a445b18c5e0c8489f907720e219dc3188645160e2c6c5958a6b15ea08cc2f285b116514526251810b22921d7688a862f13b619644bf8291055a1bc4331875d1399450630f913f228245568a28f7513b91d7627489b88b630a442d8848f0a4e1d728a9c3211bae0c148a3c26d0ce545168a2849ca20b0a7c1988647220a0b6a8a2d147223245128a8c6270c3e0c0c0d1914f8a1245362348672a297030c2845119892a189c30f830d0662449418081a32231451e8a3849ca2930a7c84b83310c8e37461808dd10c51451e8a09145894a042c4bf9143852218dc6f651418662436a89fc3210ce9) (ReplayFast.packedGroup 6 0x13c1ae8ed107160e6407785e3050e02ec1338261234a14e42e64ec98aa207fa372c1bb0d861b92360d21b1cc21b0492886e28f4704e480246c18a160cf490d8b5d0356147428c8e610d8200e406587a10f46022476486970d8606ec0c4818702722e02360d24d1cc206ac28e8b5d24360cf4285924f0d82494437180a510f608a41f08b88a4a348e402787628d83032c90d92391cc2013c5ae833d0a16061c0dd86c10d263a6c3b186e2a49b2d74926524f827204bc5be524d897e21fa371c139249902960658e9b0dc61a5c05286c3037549360978b768597087c10d82cb1be9408681082aea4972df41e58c98a49300941d25247815e1212922d19d0229490e6d28dda9cc306ac91c8e610a314906187817ca47f07b41205239826a48e27c4cf8908c2136c7f2523d83420bf4781523b88c23f9291cd21b027206ac28c923716b704bc5ad5237834e127c24a811ea46b079c2ba821aa46707b413f459f85ca167c918c2bf059615bc3144c71831231c2916c3a500520452768c3530cce10bc7684b5d83562d7428c815f243648b40d180f909fe0562916c04f24590ed61ea83b4a45b05840af811501ee48b2917c36908960eb2916c139025e2dca5aecb5d093d48ae2eb89aca45318dc31a8a3ea44f02b4060848496bb06ac90d816502c2057c28c8f0902722d7290ec0152439489614c82f2a44739f47ad82e4a443068c0ab521f834e048a619c44908a630ca90ec0290749467e0158029233d486e0d5921980de147290bc04303f909a60f3826904310496905821f020602fc092521581ca074a1bac45f06ea0ef2763c3c71d8d1f7e2ee87dea42711542f45211880e138a8f0c4ff09bd431e138821e89fb13f486384dca08313ac8f0484d909a182c820484d909a1932907c461081924ee6ba849c80a301446a249399272179c49d520d8ac6355a825c24f2095375e186830501063f742ef8dd68d3f015434f520b9bea0872904c1e9077a45c401582cb0439481e2288ff0a40b11142568ff0a407039428e520188960da41d541ef848a09040f785c4a3ff0d2c33347df8a56171a3ecc7df0fb147f615982e48fbf12ec3ef51fba03a20ba8fcc5c1081d47de14982f2a3eb191c17251f38cba0a4c30d509f8dd21974149909f0c350ade14c8315056d466e294806300c2466a61fc399187d47c62c18e568b5b174c2d645af8ba616ba848c5c121213ee62e98fb89c9b1784726502f819a40ba728c5df1ca10e9e02d83a6a013089480451ef8c8241aa8f6c0431bc53d767ae8e44a3d713a433f51e98c7e19c41399076a3cf043c72251e5808201c28f1c6450bee19ca8f0c14109a53c367868676a3bf140428c51dd9bde1ae635c8e44a3b719cc136885b060a04140ac51d983924752729ce530c99475e1338f86a3ab0cac19480c4a3a70ca433982671c8545161859144a3a3011403951cf8b8e36042c751b5a36a0a1a8e6c07f010a10f28e5c0dd013114b629683930aa541fe05a907ea393130426488308b03160431451c7861e071c0c051c58c92162a8e1c491092a37da841c0af210547060cb8df6a37f0a8c6fb51bd859a18a2590cb2113b946ee1ce843ea37339044c44fed87263fb26a2c0851a8906a60d48302a36f098412251b584c2099c2e351ad8a5615548d691b380a2154a75cc03b1d7145b60f0824683c718940f1916c9e2f06846fb4efd804e3c5a6a2c36f00590dee1bd840c9a870b5c77e82d2829309bc10d4109829205ec0cc8108878b2f5c6a183c51a89468689c84e29ff319248d58628975346845d48ff919d537262638dc8a3630b5c8d7c1030c5146b629585cb1cb215528d5c2a1235910c60258430a34346ac8d051ad854600b272bc27104352ca65948e56a35708a41118bbaa3532f9469e91a7844e34a28d2cd75005a044424f51a38c4e0b4a17ac62f05e946866898ff91799467e1548370a33b03ec07e8628a3371644320858aa3230a8c1694b29833a05ea519c293052228ca36dc1dd0db5256e4ad8209165145a68b486029f4b17647a4483385d220ca18fc27d1f490c7618e831ea27b125c2074725a3221c9242ec2670ce51c9642e8724945b11941f7485d861a0a7c516837f22460cc47f1885d04da44f2392c72506fe46663f29197898213244d35179884e199a3f2cdeb22f11c963e4823b8fca1f9c11d8725232b189c24e4335897e1f6a11dc3350475464e81082aaa3230dfc1868667038e1474217849d0c4e0c8411d5141838e0c348a04a3b9532046451d5179872a11ec6f484a50926147428b81732153368421c44f589260e3c24e423b86fe0c34516885d060244f411d826d0ce6187c24e90a9071e13d289ed13d22f10cd619a833306fe0c345169179003a440c8c8816b094a0e548c351918a3a11ec8c3d01d0fa945e63f091598a2e14742808f248b5b148c2d6514789d238e289ec01d04853e7632485869b0b13fc7994cfb861a052c7ce4adba2b21e32509ce0f1ef92176186833502960c0a42dc333228e0c023f0c47f08ee0312392c627230d100e2608b0086ff100c1bf89d7098e0dfc2018a1313c5100e2018725054e0a94313885b093e127408987df0fc200b4264838b1355216e50989dd08071c9415382a50c4e284c201849f093a044c263885d10b600b4262838b15b5100e26384028eb30a3c6d344039426)))) (q (q (ReplayFast.packedGroup 6 0x92e94a824b004e086494a8581182e097c5c44db1823636c49004581a52a092c0138dc28afb15f42c052999f52305294acc0104b630241278c050d02008412592951fb22d4c00d92979f1a04e45fe52959802097460b82551806092c01385f104854a4e33585bf0c510f6e1ed8eb6a1ff0a8487f9106a51b099c062828b08d23eda902c681023d46f6151810323793fc62b983749dcf0f9c07780749c7f099c71f4ecf9dce301a6c8c0e900e91a066c88bfd0d0230240d28e55825e2fe2340cd9117fa04bc5fc81a70d02304a6c8c0091b21035606a80d91ca93b3629885c10b0d3a5e124841505d63b3273cc0d701a639565fe800916a52e265c48c089b2336445a94e25801204bc5fe4dc3a40a086a340c0ad017e36445a9800917fa0754097801717f2301c3408c0105920862340cd9116a600245fe812f17f2067c5fd80ad04b6305409c8b531b1e302c03a83df07ce303460880d90d0136467bc813903322ff238dc37709451a7e06a869e8d5707545a9402f81d63a5a005c44306ce0fea004cc150d5630346e18c170012002c2288445182630441f38d90801703946c78c0b1cf230046e18c171d9e39547f8802f0e362fe4706811d05663a4c0058bfe8d570f7c832400b83b2082c1118009980e363460240078326015c15a80071c623894366800b0421001e00380090d554a2e11488eea35f04048d74e119c2201aa91acc0f06ea3032902c575182947de60883db1829408e2d282489fb3017407380c49e0f03fc08f4ef587ca4742767c24b049a093c1298c03180248d460b4e138bf630120edc34d180d036e0158db2805f39e4600824f01ca016c6c78c0b06ca301c7498d9700ea2ffc01783e703b2088c608844501b6481470987150e362fec71986c71c1a082c15982b51812076c1a78f5f180539e66e18c1704e215d410d80171b2d370e2f28e7917f2370c77a8c049b873c1c60584531caa3fc438d8e0d1b862ffc767826320453b3e600825d0ac607641088c07056a0d5c7678c089deb039403a83e71de939e60728e7918220f9c03a4e79982e03940cc8fd9180a365c0098e790186408e1448357180d39e602e8e791cfa30043728c029fb317ec60b4ef58bf6304272ac4ad1dea2fe271ec0d500d530ce1648c0697130b0c6034aa786d20d9c6068c0b07b24a323c5c07b20451bee1118227182a2ffc5a985fb1c5230420c1c18302451b9660a928b077e3c1c60583df07ce3034619856306ca2a9c7838c0b01ce01ec12e80590ac61e2c2298365056604745fe8c071c7a302403a83bf07ce0eb45c48c1083b7076c0fc8e5505031bec8fb418985020cfc0c486e48d533f6435481429f5315c47d44c7987ae3cc2548c659152130de288850d198d2e665cc813118f12dee0988137027230da5b2cb6502562dea548c65b0cba2a428f8c46723e2160c01583bca523119c1de528f9a0a34a41128be490cb4a3c0dc81b110c94a3e49681af10dd04160828156a3cb03a48f2528d808a01c2945c0e700e94a262e0843aa22317548884fab891e3eaa943c08501060204184862709c54a162f0839d23994a0e32582e8a50313cc7db473987ea175439c84d09fd302140418fe88b0b18843128584a19313bc864527f86161f3a61ac44b186949f6277865d036a448293dc0b501661f3c19d52798152004c0ea52778106020419890e697131c745c4527581060204928c30b0609405e322853124a10abe80b82ae855300ac01482a89d230e747488e4ca4e719642ea84f10e8d49c62e987a48ebf3ee46be87510c1e1d7a910c4e324421372556c661249922d645a84ef09d62ab2937c083010a3b02936c63f09e619d4189850f068905b60b684e28f6718dc3d949d7a216275a70ece1d128d1d960fb8764a4d7175c4264e4f9c9e4342934c1c70a31383e707853e841b093c10652678282281a386ce170e1936a62e98da89ca718dc72952658c920b6a931c5310b8d080611f82008ad318ec2b452619a52329c15a8d4c832f06740cb90c285ff0bfc7848dd0a4bf1d04373525d8a6217ac2e3525b8cba362a75dc2931d7549668ce802ca3630b4c16b81a52362047a92bc7850c9949561908358a4a7138c82284dca4a317ac2c24d0997660f2c6844eaf802e3aba926c1f7109948e62f0839d0aa5486e17491d78bd641728e5c39d0939346e23491d69a0317ac8694cf588d2118478941a9834606a25edc6450bd6161a5dbccf517b62eda67accf5044e08946804cf599ea08a468d4295852a0ab28d1c66502f940160158023003a005c1868afe807f00fc8e549bd883e26f27c4c0491e8d3b464c9896103ee23aa3cfc04f09391496247879e8113033400680050d961a4c3638089205e07ec27885d70a4a0e0c7d1455b8bc2156a764c0f901fa137a730c61f234532ee03d80791975000e22980028e1f00d41b3841f0e1e36b6064806a9713062406c86a496bb17e42348674856f18ec10482b68d8711641dd46c19a0a34f41118d288d2f475433a459f8a2e03b428c40cb803201c2052c98103ee257a043c1ab067a142c065921b16ba48e424d851d1cc21e8c360830f0cce3b243718087069a493c74d8dad014a1a5c11486c30376061c5c48b7907c2152c2ce82c304de3f7c320859e810f486c91c8e610d8206ac18786670a32021c9208f890a3a10bc3d487a308b6) (q (ReplayFast.packedGroup 6 0x844606856303b708d45fe818503b508d606380091ee60f1c0018b52842303540818101005208061de86450c5215b460a41db80f2083c1598dc08367060c010801b0d02035406280c70146302412f8c0100b203fc5fd80790206040412580f30052009c335866f0c52304c0c881b3181e113426780a70d4a387c3918fdb05d6076c1248c030f1615742fc41db8b4a14c436f41838042006c06a80a31812097c6008103020200a460a8183181a1e641ef8b53044e4a5c60241838042006c34080d5018a031c0518c0904be300402c80ff17f601e412580f30052060c60b85630df6114c6028fd91f1a03bc5a98bfd1822061460380a70d461e5c76c8e1f0e7e303c1758147099a17a42d284148307035460a80a31812060c601810102063ea494985f8830700a407f810102060354010801b0d02031412f8c01182a3ea416680c70146302402c8bfb00f2092c079866b0c5219bc6098191014e1a9470f873d0e46060c60781b38b7a40ea0c1c19116662cd41b484cf1fb60ffc1fc814505de16ac2d384f1096213ea06ac0a31812097c600805901fe2fec03c824b01e600540108b33166a02c422080d50306300c0d98201181a076c60b8ea708d2118c6088c13181e064426783c706d2029c71886a51c3e1c5c3918fdb028a08d490083ff07f20bbc2b08565075908060d9825f180203540c18c0303ba110405880a31812016407f8bfb00f2092c079846508be119c6098c0f182e064426785a90d4a1adc39182eb0f222a9c5a98227180e3b6460241b384be300406a8183180603fc5fd810303663034232845f08ce304c2728c0f182e064426785a90422254a0d9c1b31822097c60080d50306300c0ee844100b203fc5fd8079049603cc5998b350402305c23484631826303c0c884cf078e0da40538e310d4a1e6c70f87170e4615842b28fdb028a48041ff83f905de0eb625785a71cfd08060ee844101fe2fec12580151fde158c369878b0e3a064411a8c1306d2118460741b381aa060c60184410162028c604825f180203fc5fd824b00421164753845b181a305c609856303221e2a06ac0a31812097c60080ff020603541008c11182e116c22b84e503660eb45a980d301a230141fdcecf17f90eb65fd80d51822115c607845b1826133c22c8c1700122ff406b8c05075a3b9c2c443ad980203546088459181a158c4a841b38df630147788c068307028c60481b3180e0b140c141b3888202c40518c0904be300402c80ff17f601e41258015014e1a8c71886a51c3e383438b87230366305c1fd845f08ae30346088563046a00347f781db8df630140ed828a846b110405883ad0ef208d21fdc0ff17f601e4125844104be300402c80a71c3e1a9439181b3182e38c438b80b101e600540138c0f042209241758fdb1826119422d8c0d1822158c1b48e6b075a08d65a983bf00e108466078c17088201e412580590d4a1c8c71887170b4a3cf410884cf1826119422d8c0d1822158c1b483ad08da0fea108c441005200541ff83fd06d20d9c20b8c0d18160e941eb8c1483671104079802708ce11a42318c0d1826303c2678fdb06d22e22051c25f1802016407f8bfb00f2092c0798027031e028c10082111c3e08d4220846708d2118c3528c0d1826303c39184cf1fb60da417681b307fd08d6051810302024a6401480a30db6080407f8bfb00f2092c0c7825f180201640808103059a1a8c37080270af6090c60181dd046915ee02c85a50cd218a42df857a8db7028c10080ff17f601e4125818f04be300402c80290202040c16686a50e46084470f80f3004e304c36d8c0f099e3f6c1768c030486169436fc3ff06d213e236dcbfb207601642d285c10af71b6c60142cd859a304c22884f9a5223032166d291181a13e42258c0e8423028c10080ff17f6063c12f8c0100b201e408181010496029c108844508863034607857b06e9084601481010206028c07f8bfb031e01e4125825f1802016410080a70042006c3408441018a0b3460986cf004e304474780e9180a2d4c1138211181a112c60784f90aba388460185c1048513e62fc85bd0cd218a2166c44708a23034108c57b23ee3faa100c01b00421a0406380d5018a117460840a381fe2fec0c7825f1802092c079801b0042009c3408c170402031c06a80c51822116422d8457181a304c6078563099e028c3b0872124261e3c0d9c5a50486300a051c0d51822116c6098457181e133c0518e1f0e7a051427c815f0a1606cc6da8bfc8403305c36f80ff17f601e4125818f04be300402c8da10d4a1c8c351873f1c1a00a41008c130422158c6068c1506ea0ee41ed8c0f07ae3044267902d1815084612f8c010496009c34092130b4a090c6018ee31fa508066d080291d8a3034603921f04be30042b1805901fe2fec03c824b031e1a8c70681030202005401382b3059a3f4c108820f0c52300c0ec86fb04862ffc602852b04023dfa6d0c453089e48d236fc645182e03fc5fd818f0626097c600805900f2040c080824b01e600a401386290a62090c60181dd05da1b7c11c85a9181e30cc0538e1f028e13346d08678986700a400d80210d0211042248453081e3044606909b1d6d1b7e03c824b01e61b7c7198e1f0d3a051c229844f099a30346df8c0e84bf30cc12f4b8987fe0bac81145818d02048a12fc0270431) (ReplayFast.packedGroup 6 0x8244d78591180217ac91581f717b226c20dbc98911de01f40fa918903ea06dc37687570e9e01f44bb896504ae26c414a917d135d0a56320865084af41344d681f71efa0fec4d741f5836e1bb4343874f12ca01f44bb81f50b22300491581f720aa40542a286111362095c4cb830b052a2d4a2a0c23f03e10fee19085eb0d5d0a561c08e67134a13a47a889a884af259413e915f1d6907d60db86e90e061b9c37986ed0eae1b5c4b2807d12ee0a444d7859d041218ec8be82bb13621774791899704fa0d1c096822e836f259403e90f912ed01f603e864312ca194408581b70b223004477922b181a07dc291854113621c0c2f58fe320ba0c4c12b41b7935e190c8ce810b11de3efc0db86ed0dd21a1c38181f506260c9c12bce47132d07d647786af0bca37944cb827d201e180c0d581b908d614744d541b791de190c72282ad1312185c147860f066242fc35785e51bca265c1428e5f04fa493c16d900f040e43cc38241ada1aa3df203ec96500fa26b4085851f181a23ba03ec10b00fa189431186431ece14ac29789af1362179c0d68997181603dc72f8fb6835b0cf44778fbf050a09f45d48e571a7d01f6312851f0c4625943e982dd132e23bc13e8c0d135a3d9c29589af1362179c2e886010ed21dac3b986e90eb61d5438482ad05620a5463783fb036e403c1a0860f052e07d40d6825700fa159a606c1f721aa4152605c2d505ae09bc1004c09999a323c0968bba844309bc1104c078a961672602c27d1a79300e08791308f331e6433a4c018b2216544d64bff8bbe3f725fec3210f3244fa5fdc46f1f492fe60da8e8284571b54381822b0682081c6b44b999e921d1c288911e81ab177406a4b8983ee2d4a5b4c30b24a91f462f285fb0fa219e25a9c62f23012cd61d6862324212cce0fb88f295db06040bc830d23852a9e260882e92a70a4c8c949518922101c92984a285df14ac1d685e101aa39440f0804905dd1fee2ba90c68f37191428085f50ce1156e1cb855a8f330d6c1ac8d1b0ce51e461bc8db28f1f09bc765478b815e3b4a3bcc6450ce91d86742867488af115c206469f84b6089434f444d889a3dc239fc17d008e05ea39ec04d009205fa03ec07d1869074605480b303a11c8e33f86110a7d1c8679b8dee8df703e40ac46e599ce107c6104097808e025a36fc1f70ff51b6e061826704c23dda369c5df19391b3636686d3172e089466546d38452088c5ca46cd99822e4c1138cbe8d6f010c03946ab88de17fa2a0c74b0dd23eec2a046a38c5e362a34dc32122f51a068668f5b063603fc7ca82da8bd318446bf45ab835e043c7ae45a99a9a34cc1768cbc8b4f175c9264589887e10ec1b784148b03373c932457b8c6a27022bcc029003204522b2c9dd08de26fa27dc08508c23e1227cc47b087d13960d191768963068c6fb44af853e46fa22fc45f188204dc5bf445f826204ac5b4444f8c3e189c16a44499cae171a220c30f1e75108e187830b02ad0ffe27485d507ea108c29243fd8f462e621fdc5d115d90eb62038ee085df025405780e30916090a169c5df06fd0b36071809484bf189430e82d284973fcc873424984e63e2a11cc30f06b908d606c8eee842303847c0420f8802177c7894009806a0f3c71e40038012000a100cdf50435076e02281d481470f7c798801900e500260048bfd014639520d9c3df0af23d8c1dd418387ce36420a3c445078239c206ac52b0ab1000e5a980030d02047c7bc40d186da31e2051c0032409027e0778e3e80cf02c46d9400380062fe47128f7916a5000e0148067182e027c27c80a300ce305c1388c01000609b46018015015e099c60280d11c0e0acc2c040d1844e1aaa001c0a300ce305c1388c0100b203fc5fd8273181209b460182ed03ba099c6028e790006030c03c824b01e600a436586cd1c661acc7188239028e112c2d280d4813f019c60b810302024a62033c003014603fc5fd807902060404125809f180a09841318c031802060c03386e516a63054068857718190346600805908a61a7406883fa80cf060c36580a3013e30141318c0100b203fc5fd82611806077400180790496368434e81b3181a3fbc372806716a506ce05180c300520ef20c1c0ff17f6028c04f8c0504ca30241308c0305da098c60081dd0006030c12580f3005238cc3598239028e16942d480d5899a1054607409f813e300460382c90b01027e37d8029013e11242298c11181a0f6c60a409f9cf2005404f8b530bf630546ca8c10813f000c07f8bfb00f2092c05180c300521a0404f8c0d0ac63b8c107409f877a36cc2ae83bf0d35000e05180c3015e03fc5fd81030202092c014801b0042027c0c88185031e304c5fe8c091b3a00247c6826f182e2d4c6028c01044e080460683cb0005028e010801b0d02035406280a317fa3dcc0d98c17005e384a051c0a3181a084460781b3182e097c0148183089236846198c110a620f6c5ed418381fe2fec0c281db0422303c0d98c170306008400d868101aa0314063825f1802016403c824b01e600a401380a70d46387c39f878b0bd2300c2d28e9683b7028c6068211181e15741ba40a38366305c0c1802100361a0406a80c5018e028c604825f180203fc5fd824b0ac6114c0ed42118366305c0c1802100361a0406a80c5018e028c604825f180203fc5fd824b089e))) (q (q (ReplayFast.packedGroup 6 0x748c3801104060a0c3e0801e8953461c141801f00be017400e87f50f8a39e425447f5a0021ed4030805f00ba1fb6366924f027204bc371822316f11f166ed87c18b2e0ba23dfcb97026231da3d1c7b50262018402f8c890f3b08946464283803a00443da806100ba02ac05d828303fa2eda3cbd0270ca11d066648ba1044a334234fc4cd08191146031806100ba2f1c2288bc08ac316543e044a980be01745bd8b7502562d7a1b5cf4702f10c5e31985d10bce2d4a064c65b23d5007e00f856900be017422f810b0192450c18b40c980be017422f810b0f4603247fd84c1101d0326064831789821fd2064c0610036032472282ad10060a3c12b40c980c2017c374870309820d0c407831305a1007e2b48d9321421d0405c80ab00c2017c02e83fd08be1e8c0e981cb02ea05ac42986670b9e007c40b82d117d63fec1898de923c2207c42188550cba451a00fc0b90156017c02e83fd0396117c0b5817302ea042c6c988010f3a42843a083bf0ad202ec0318061003e004400e82910f9a18f408c86e7167a327c5bf8c8f18361bcc25384a9019200c46ee861b194a0c4c12d8315062e0dac2b08de31c5e207c1f48ca31952375c1828399088a1e5c7b982030d3e340a3a0cd931076407455345698ad22082368c6d117a115a62b480bb0156018402e8011003a1d0441686530b2e1efc145820317511d063f69023105615a405d80ab00c201743df828b21a22ea43bf81f30dd2390440c87411ff6201a3a0d0cf0fd915a63df82e9104a20842b487c522d620a46f9882b017602ac14586390e8213fc413865b091e1fb4290862d20aa1d2430d90d7052641223a0c82122d6018402e8011003a080c68a8cff176a089c679456990423fac416863f0f7e15a47c688288ad340ec41585210a7a13cc7f5882d21a617943f68d1520aa1d243a887410de215a47209049900e3fec40c503b9042408e7f58df3105940662988fef8bd6424a369c6d30c463ce27f5c4c110493f6e11f83069fa7013c8aa4fc9892235da5fec30b064218545fe4fbba3aa1e622c5c6330c6e24722c2c6250c42189c2c5916f0b093e962e285cb04da48fa53bc47108de29da103c20705753e362cb86508ecf45f43b386009f17467424d8cc09f0b14bc0ef85549e9b3ee47a685ac93af275c4b642f582820bd2033c36d07b2019a386c42100760f041b281470e1a0e2234cc62909af135c230837a811b110c20d84730d3202327c0c5d924b538be02d84531c5d3dee6518f7b19293dfe3148f7989323de27bdc5fb19513de624b802c9d6b18d43d74cb583be485a638c5d91d6931ae28e819d0a2d1ce627485270bce1ce2124c6750a32092428b4255818210320eec4ed21ed064e0ee8255046d063e0c7818d030e064c65a418f98d606140c78c7a98d731c46354f7388c647e25eac08317a938b603c8e2c820b068417d8104891302b406084889ee30c847b1c30b06013d7e72f82da937b356c6188d55208e26f27aec05d00824962718cd61241a34a268dc6731a3619d203dc07b049a38c27accdc909762b5a79dc32104713cde6e48ac9098a2c1a798c6210c4a161a777c1f712a53bb62ec878c9dcf191c27f86749b0f13cc6c34ee3866e478a76dc7910b1d3b6624a81149da7472c3118e4c872f41341cb85a09d9f196c32e89f48e0318b42eb8f9e856f0c5438082b69b5318b46d445898cca162275ac46f0c093a9e2758aca9d3318ac80c4e978bd63c4a745c01324913a1608788b09d0714ac3144e7f872e0352621c46308191d960a0876496d72dac0988c429cf32dec09a8b5a9ce3008408a4b898bae2e220ccc519033239522f7c5ef1e25113e227826f17d539ae1df806a8d7313ac0a0810f0d72059a72ac59f0396146271fc315244938f614981f71d3125162eb89449c4b15641eb85549567487425148bb91762acc0d788e29c4322c40dc88c29c273f2426e4e0d89de369a14ac5310529092607682489c0f2ffc1bf468185461a026f7c30f2265149627485249bc706747764d3f817e34fa42bc44b10ad002e20c800a9b8703bc7454bdb8a622f6a6d6c0311b5936862549206833f177476d415d833e05726cec33323b535a602e91ec874f088c1d342c7809a0b1a6b1c641210134fe194916682a7141c0a94ccb8542441a38dc36d0e35139626d84e4998301346f14cbf822a013c7a84beb8c3e41225f4cbe907960f1c1e18bea97d32fa41e883cd17dd2fa66b183d317d1327608981110a6531e62f0847b18830e5c21b4c3584de087a45dc1b1037222ea609c315182530ce13e912089b3189c30f913f09b23712610c30b22750fbe1f88ea907dd305e2ca86568d5717643554c15842a07c2609c2991bb9304608f80f70206127a607c30f1eb21102600c4eb02822b6a5ecc5e516a73dec32647d38a523932124c45d04911d5619b8fe28cfb167c2428516821b07942a48dda81133f0c1c090d10efe427c3be40598446076402c803900ee1b2c04486930d8e19f474d902f03f20a5c27885d9021a369a33cc50709c213740d0861f0cf1185e27084dd1e06187c311913f212e19e47af85cc8c23184406285070d2d18462828ede852b17ac6c085cc84af191c6a141f582ea0d540e741b781d6074a03ec1b712ca042c03e89771c8a1b9c37987fd0522269c31e81191bba0aec18986af11de) (ReplayFast.packedGroup 6 0x1d8419d86450cd6030c13782650776358469491a91a7a355c22a920d209508863de82211727191c49cc2490ce108863de82e90b46199c139876106760884322866b015e09bc13285df1ac201d48d48938971f24ec4108e89018909ce05980bf018206840cd86a7127610cc8d142219b820b8c1398fc10ce2166430f8d5f1ac2329c2518eaf1c0208846ab8d290966483456242738cd609cc3538760971b2b642608ac28d03056c32390cd1f6e1a04281815896ff0c848a7913e96eb18847b84b57a4d22d1428e8501248d2d3e0e4851c854f3c240ac82a71ba12d1693487ef0a0620620adc4ff02b500460088f8a968700445ea4b3f80223eea59ec0111ef12bfe0088bfc849300441244adb8022330256ac0111a352a9e0088c9c942700446074611802218423ccc0110f3113ee00884fa927700447e34533802214ca49ac0111c4d01460088050813f004404f490780224a3242cc0111ff121560088f2c90a700449114851802224ea421c01115fd210600891d4907700448ec48398022351218ec011063920d600891a48fc300443f0482f802246aa3aec0110eb920b60088daa9057004485848298022410a413c0111cf920960088f1a90430044792481f802237ea40cc0111d1d031600880c4902f00446bc402d802200b240ac0111ae9203e04880f08a2749b42894809836a403a403c27d18e1200e0d7834690030cc489185b90d5d1fd627f8f388fdf00448ac47e397fe1c92270c4ff23c244f427047a59b46163a16ec2dd11de25dc3d289648fb309f448347d58a4218e450947cb9e0613823e2c01120da027c13d46a7802203049138fc68cfb09f449a44fd89fe1a9c33e861f09f91a5e00886450f361a5a3e0d28118011ed629891ce8f570c3c73347a784fa24f23d1c3f51e991e8680b8bdb084a0a5238ec61f06f6135c76f43fd8a6217ac2e642f98c8a406a177c0110bba3f74937852b1cce0be417743ad880e0eb491e84e085f30eb41d0823f05f23dfa0f6c4ff0c46187426e85bd0d2102f62dc8676817302e405e8de682ab1aa431440bd802202e424880bd093a013c0aa830d02a23ca437e90b106de0a940f641558172124424e804f017a0ff4356863f0e3a05540088491093a3ecc1b784070eba3a0c87e471d8cb22b1c25d8ad48d5b18fc35343fd817212441fe80bd095213fc6c281531ca905562718155197d1aa60088ea283db00446d583070cda07b2353c01109fe1eac124869189fe19c2199c3330ad317cc339445184fa24ca1fec3fd08a213fc05c445181720ff405e832106161364282850708a2158425483fb0c7e1abc16e920b024615a418284db1d8216740ff8b4f167e2d0c5a282b5014a24522b4c5b90ccd1586008832124ea2ff45b491450c423e1c11e8f7089533d6479b44518cb226c21fec0bd064219dc18590710cb2196c79185b9159e056e83c8f2a817b19744c440bb861a262205cc65b135102ae2f58fc080c747040c0406189d62b6a02fc59d0ff9017617e815a803f08547ce401da35e047a00dc5310b9a360485b4011803e1f64030805f00ba006c00880b9022a071c42087d9003e004400d801d07fa02e408a81c7203a0b74254806301561ed2031c06300ba04bc09884ad173902ae3ec80110036007c00e83fd0172045422880ab0d22165c0e38ffd1a9e017c02e86e318e502ae3ec801f0022006c00e83fd0172045422881c7203a0b746a780bb0156017c02e919b0b2a15843f791fb101220d40fb80bd02320a1c64486e3044e2e4a05cc3fd203a007c00e82dd017212a464040b98fb2129400e83fd08a2007c64085690d22165c1f0851d06ae1ed46408d4f00be01743e280b91ffa402a348d01d003e007416e88388ad3320480e801f003a0b746a7805f00ba466c2ca85610fde202441a87c5023207dc5bb44a9803a20bc6f9900688a31ff400e43fd9b2600721d7c2910513042c6f6401d803a1ed2141c39901a909ee1878e2a803b40743ea801d0fb109de5e28bb304462f5a0c9c5e1188102e6030805d032602e45b1822316cd02e6112822918a9007605c801d017602ac143801f0f42071c1938238817302e400e87a7003e071c02f805d05ca0ff2101c65b0f5d007605d80ab050e057c00d8011003a1f2c0fe81150406043c0c9420380221f2c00d815f022a3cfc3f1419380c201746278b61044e31420b9cc5516ce0894628411b976233bc68b8229178502e68fe801f0022017c02e845f003602e41fe40bd803e006c0088c810172018402f805d023220545bc40b9838e045203cc5dd0ccd007e3da80bb0952080c144801f0f46089c1148858803f02ec25487b504060a24030805f00ba007c5be805396f2088c5bb401f817612a43da80b904061f0414480ab039605cc0b5815f0fb215a4031806100ba014c00f8bb917822e345ab885904f609dc03c818d1d361a44385844508a21454649401f817612a43da80b904061f0414480ab039605ac0af91870506007c031805d0fea088c5e98b8f095a02f4159820905ce165442840bd81ea063402e806317a61ed480e811b0d5236c435386ad05d62ec471986b30e3a05141d784cd17ba02f484885a503262f2a3fac0bb09521ed410182890ad2017413e8ba68f831ed405d805f00ba32043e282890f82088c80647c5826e04c41128c388f83017c02e8d468407)) (q (ReplayFast.packedGroup 6 0x465411546a981721aa449081af18651d0e2778ea68c1f012c307883d0c5a1d0c5418ad70f4e23223a1c83d0096183c461874310a613bc2758ac1159618d46f3810b100a28223a1c5d70c5a02e43d7867f0e8e182c30686310c6a1d343a1904f14f22b041c0927d036a43247a88313157e1f44600850d1f4d20f63078ad9098e2b4a307cad500962dfc43d860f09d62b445038aad1265183e2eb862d017219fc3c687810dee183c541883d15922b440a0848f180238fc2798b931495183e2eb862d01721e3437b90d10f5e183430786350af629e4562814118020bcc27983130ef12dfe56a804b0172231456c8ac3159a18d49158b5789d61eba461c4c711852d162eb80b915db043c74c4ad58922379c8f084ff21492aee6f384ff1d9232fa55cc4eb09e22ae255bc04b10f522f627488bc94f722a44588e21111e219c808884a94e729fc54f88c5141624dc523c27d0b5528ee4648a0d911e169c43347a78bae1e9c93e4853915213bc53e417f8bd605fa3dec89b09d62902354c8a909d629ea110c22109e213bc55d453788de3e9a110c8c309da22f20bfc5371b66405a0a5c5df0622199a038c0b10182072a025c07102fe0c8493a82211e76012c357805f04ce0fec5a2837e809701c40bf82211e7645140258e0717fe49a428e8cfb0a0211fc429404b80e205fc1108f3b228a0c8493a830f0d522d5c0258113051a49040a591f516fd012e252818100960a32110c1c70442381c35442218642071c0e181bd044205ac8618dc524a218845a186728443127c30f8b7e82ff01c4187866702fe08840ff87bd00fa24ea4c4c1c3037a0d3c8bd91e3018924ee6f3849f092a018a3dec1ff086a09ba353c6e3203e04c46394351820e1ef212ec35115a908860bf863f00e2088408889891bca097424886a712764902353c07102fe18fc35382211bca0974248805f061e26240898667051a08e41958a0d0a1202c404c4a0d9a02178a4dec521181926260bf863f00e2071c0de8de51b2609741a78491231524f649e89890836106461549899aa21084616493d985e356420f8d529277041c78b90768443088403847bd8f7a19d2139c32724f621020bfc07104e605fc08884a9061e199c2ef81c7012249042138f171bee24ec2818778884f13fc81c84271e5524ee78b8df7017e0304419c503106317e433b481b9e2e37dc400c5030ce902463d48091086641b42808503018a21048e991f5088105fe24f830f0cce124424a8063086a1292031c06302fd09ce13984a884430c3c6f3849f094a125424983a50442012c03147c38cea29cc33947bd9e563c5a139c071061e199c353861f04e6044408984fd038e1ef483685030cda37dc721924101c23d3a3ded2271e8e1d866fb924084e70c3c8e384a31f2602bc05680b104e51a9e18786670bc6071c353811102261ef43b085031bee49047a3851c8f7b13fc34885b71e551d860e3906d0cea3d1c78b92408d4f1ea4187866723a61a9c28087608d4f19c435385f1171d1d8628182728dfb0b9413d46a9a1fa1bf2038c5a91b2601c47ee830d0fc6178c40082de8cd71f843f745a99366166626089a688a728342608a0486c7130455b428b95a2130455f426f80fa129212ec49f093a044c8cf83a480e301c44d681ff12ca262403e85d7094a0e0477788ee849318fc12490d284433f4c1d2407180e212a20f7c9ab09ce26a20c3c5eb1b05020e154879080e3020c0f781870442140c08880711fc60974138883284bb088404181ef030e01c42d184ff0a0604446fb811f0a020ba41688d4d1b0209742d48a7480e3020c0f78187044213fc28181111bee047c089850102be0b8c2d18d4d194e32f402b8a3b01ea097405791e300e23b0c5f28d5704de3584229828b1ae2098c6998d3d01a63852145d2611a524834523426f84ce09c413691a90b52248212ec82119c20cfc1428d3c83df20f42608830830f2e3411085030a0213fc1378337018a20843378083022237dc08985a3030e188c24d88150a3a1f84071837b234607bc2e5825d03e63fd416189bc84bb175c14541878a06140419b80c5018e208427f866f0cda37dc08f92331976166416782bd1e6220bc6708d29194e35847618363030e09749068e2f1aad166631486a906fa31b48b9849c84df088404181130a060b8c3c7833b015e099403885a3235224f4260893081071f5c2d1826f01063f8c1108501171a0ba40ff82851a9a341469e8599067e3384410849f04e239822ccd0e513f5020e813826f05c608842d18083243e19cc2cc827124c225da041c081010616a440d459984420b8c2d1921f0a0220846318ca7024e3382137c2210a06140433682e90b320cdc2d1826f038a4194746845e84df338424f862315da00747e8826f194d166617482210a0614043c78dc1067602bc2cc8075194e318c0948be48b3319bc3368599093e115631186271db50a2e4d9884d12c909ce3de849f1042470c0bd422184421de433a86770b323e0c30f864705c635346af8d5704e6329c7d681231c923d8405f80c1037e128c0bc8431127509ce51d84b314f20c5451f4221844209cc0ba851b23ca168c17481ff050a34f45f2928b1a0909ce3eb8b9324f6409c49c426f825a2f92110c66704e6168c17482211f7e09bc3238337127202a441187c305163012137cbe51abe) (ReplayFast.packedGroup 6 0x225a529ce731f7128462758a1088ab187c22a4a519b4610da082c627020a4782527c49b0c51146e3f0851a94971994657487790ee13ac4c74a4989d61ec2471c87509de25fa468c8d111c613c45794a4795aa2a42522c62b0cfe1ebc3a6860b0c6a18dc29f8a5a9487071c8e380f92481290617282dc947711bc50a4a378cba196451b4403898e100a0a6c0ad029928be3228a2e922b04847248495093d232648a84f1119128be2fb858694270c843bc486d942621a4274886c942713c42758940914b294c27888a4941b3c341ae4a0b8982296a504c0f9197d281e23c848110821a5c28191e3102d281631a863714b527ee1ca843e93e70e6c4f4c04d094906960d381a50ce926ce31b863314d924a632e8659125124ce31989329147228c27784f114a107760ee894309de21a249bc4c11515228e44e84ed1145238e46888e2926718d431b8a5c926313a42768b16917f187445f47c18f82379a495c9a509d226a2082c4ff020a19d2153c30b0c8a0c84610815b227e19cc0d182a6924313c42758a4e922b237427488ce919313ac57448c79bb210c48e348c58ba226c2461c0bf229512be7f984af05b522fe31184ff1c261a4245ec6350c662882458d2911d8a19c2454c7df1d8217c4206489b8c662b8a447c6471ebe3eda0c0c049009a0602433c1a705b5214e32384510ce609c416d484b95c613a47a88afa907b155c311849c84bf18743128623181603dc08f80bf034a097a41bc2631df5209e05780c3090d0d261a4866688933e54224425f8a5e086c12f41e38c4a078c2aa482384c60b2a40cc6472246373c38048018c8e0ce4400480b871620d2402c02b210d1f6600a809889a71974269414d837a0c3c0a687d18e7e026492047c18922494a3dec29f06360dfc2c0d0cd1eb642342c047ad892218a23d3c14122211e963b2802c8f3f205442c432f866e0312196c32d065e03123b2c79f093d1d667f9905288b311643c84743902e1fba397c817169e031235ec79b1dc6208435e47219f6e11a482e471987363cba380c29f066242fc16d85031fe6047c87083088deb176406446bd8fde146428188168d5b0a7c18691250662183e7f982da8b5f17dc2fa80c489a7196454a4325864a031225ac82f0c51114e070827a87f72ae445e88c086331c0443d416382c6394a179c1c704710b760e387a9142649a2145cf9f0efd081e3d28f1282cf18b47d141539aee056437d8ab2811313bc3d7405f8a4218cc31580888097054c55b84ef00960a2c390805f1355054e0b3922b02a6081c16e80b9135618b433186f10fd216c216ec0b91806282a103c04b118a223c05c8b8910cd054e18c805f82a60a2c0b38d9300961ab402f879b067a48ac10383fb05e60c4c35785eb05ba26c2179c29905e61bd46ee8a0512621d9455f42f385321ba437c87e924ce0bca19ec32124ea0cf21fdc9f314f2248414887e924e21b9c54086f30bd645746ee42078f3618fc35687ad111e22fc43382910c7a04640fb833d11523bbc720927107021b9c463849d0de617ac1038454867b0924281863f06160c846ce80c50392183c28e43198516054c02f855d0d5a059c19e804b106e23145058ac3159a092414887e90c7a046424784f30dce1ccc379872f221a134c6ee82bb096a48bc0a0813f04b60c6438c416782a60a2c025816707f6114c43d43fb8d5a37943de416787f6054c145804b245616bc31687431bca02e452189e90362043c33186bd02ce04f43d38a2f0eb237123d3c10f01723e6a3a1cde5113516be0a9828b1bca29121fdc1530516012c356805f1bca290448a8a451136202c51f89e903ee0924087848f09e6303415885230dce292439983fb09a60504517428b8b5e2e340258a3b08a616bc0258b8d147613ac55d828a8e0313ac4d4460f86160d740778819104e2dd46ce45af971a054c915860f136602e431687750e9e198c378878d0e661ebc305860d0c6218dc31a904f07023d442d7874314f20c2c89f84f30e02449c269474381721f043d345af81722bb4503445196ba19ca115c7490ea616ba0a9c04b045611440a98a9f017227ec5c4892a82a722c427784eb153a054c54d4721918a13bc2758ad30d5a2b32380c5d701721aa691487ae88a31144025887b08a6012c22886a90c5a48ac05c887b0cc61c240d789ab068e12ec13e89308d53073c4628ad309de06bc91580b9126e09f440187030e8e0a145a0445188a21ff46c9822b0c7e0b7c2ce829f066242fc7f185030cfb15d460882da88a31144254445389de26aa228c04b0456054c3078451171a114c5a289b28c1f012c4648a0d1189054e0a984ff1ca91146275828a845708ac54f85d714ea012c45880b913f63a1414984511c8a1b9c399860f1c1a2a72307ca7510462b541248a99153613cc247904088a32a842608a98845708ac30787fd0c7e012c05c87011f7a29cc3168a7b0bae1aa422884911bce3d4465f838101f646747d4851f0d5e413c189918f219219f2228c74308a11c063e4860e8d5302e453f892114fa214c31685d704fa2e62115c04b0c1e2b541158a730c5a175c354845109d6281c523893288a3175c31687010e0606bc3908451068d1c8605c81af0e420d1c08787d88f4f479c4f4422b8c7e22a446287ad111e175c124850318221f24433827d03ee212c77786e90702))))) (q (q (q (ReplayFast.packedGroup 6 0xecc75549418bb22bba146c94123190846280861d0cda0bcc108828d00323dda588c32923c525162ec894487070fcc7604299892222fc14c42598706096249bc4c7126d2c263ef8f3d0b2609a476643b38bd614c41d949319262168a583c5d711f12bee2c9893087670ecc230829521252bce13e8bf8902f205c28e4397872e0352538caf314c218e45384af38c7618f4588475f9e821d7a578c5dd043a22847c24aeda09a0354559c3990b4129ce26384c11385250627384ed128120c67048ab303a90e367aa9045106109561c688a904aa29ca419c0bf01820cac4194aeb8bb226fa574c4c1160920c605f80c1065620c21e4c5d911e10f1669f8dc687830f141e483c095b3222c27789dc95af1ccc8864a2d874215621f7ca2d07dd2b4e8f485f895a33d142e54acd8c8e0b5472f86748ad3360c10286728483090413f85688feb16e43fa461787363d0a135d21f0ce9095613f826b067600ac12a42cd8cf2185a04acb2b008e0b3404a843701620df2565c669241e1712539c40d247629ca564c5f31e7929265248302958f18d43198b08950b182c5424a9d8a3e2a72562c169086d2b0e2eb8992957f38fc55f8d729513197432d898e8feb48cc33943ad8cb619742608a8883db13fc0f687f5075a436a05ec0bd06012b061c08950957f08cc09e8b34957b130c4dc41a1a2061bec05f824303412aee027804715312ae655c8139025e2e0255ccb9b026231ea0d0c30103420c1a55bc5d713c52ace240851c95530f8428e4aa198d6072c28e45ef8a6217bc6e385ca8133018c04c80ad1bed2a7e54f8d67078e359254fc3cd078635aa54ec5df1dc223342e24a539ade294a54cc47b0bbe10fa542c62d217129ce2f88676825b2f94670812d194d26ee2ec85d713750f3e28e851901de116c24243c9879e0f246a04a6396c2088c5b14a5f88e211b44a1425f8a52097a52bc4670ce1294e55e846f15ad163e0f88b430b1d28364208a0c94933fcc1684a459b463e0c79e48a184d21fec3ef44a9914212a251fc49d250a2052456c4c9115922866e488a0947b04c46474a1197820f0c5df49319b4615cc79e492181d646d2466c26d0481232e4658bc5078e2f02465c3cb07a634ba0e6c0af017e07321e0cbd107822f4a45ac3d107963c3c1148d06915b12fc4a648ab81de3c02450c4c5097e2c1a44ec48317d122567618f8321a5204608c8a6a901b03b424347f784ce17e23f9cadd09d6232a3afc75f1d210d4624a83508f9724c457584e715e11d7e1ce85e11fda2cac02480950162038c20a8dcc853b0a742788a108e6b1cd427884e911011cd643e84eb136d1b7636e84f109d222b236eca8509d622aa35dca8709e222ba270c8010c8e1ad427f86910f96118c20784e10052055a35ac3311dcd186e323869080c31244030836f09c5186627584e9119917567b4853310b116ce3198635155116b681483a689a3248444e84e91141117e702809508fe1472209d0ad14c50fde32683a78efe1e043a583a685c7042c81442599e3a16b42d982590db90a7644884e911290a6e2478a7285331914082862882d30dd41f441438cb2148c29f912f0c3504fe45a8f411165018624891a11e4d003e00780610982297a084cf531bd637a41ca847b0926145c28e8e052151018626484c1001e18dc3258ac7122a19343bf86e905c625cc3e6810b0256129422f83e5194d003e084800f00c213242608659113e28fc79f839902163d4452b84eb0ba23a644f64061821213040078a3d098e1324260889f147e29640d7806109e213ac5268deb14ad018650585d3101a204432c862b148a1ebc3a387931c720e0430686310e061aec39d8f51094a24e41a38a57021613cc128806109a20fdc0b4813f1e21042600784c10992131c0848a590cb228fc4f687e507323cfc5268f510216175452b84e91d31042600784c10992131c52c8659141628fc4f685d30fca293408484e914ae379c7a8810b07021d7a084ca451b6e3a62007c4c10992269c260800f0c6e19343bf86e91e7e042c3e68968801f132426089a714a61304084815f0c960b8c00741098c6e19343bf86e90cb204242e98d7d070212947a8810b0f9a224c5248a1a801f1f9431b8a9d001e287c14c8a98801f2bdc31b864d0efe1cd448a8a9d143e283c3f987f70a462a646be8d7f0c320a7414d8381007a0e0c24e8f51001e124c50d86b508260fd46bd814319412a7631b864d0efe1ba43c0862b05221f3454c810b15c2379c37a8af894a7131c26086370c9a1dfc374874b096e2c043e6810b14a52a66326877f0cb218ac2918d7d225e1dda4aec5d712b92a560fb90ce84630ac40998230952307cc0858e90951701d47e88fbf22fd2a0e089811110a92a067488e4d02260444942885494ff43944b14897835e225a084ca1f0fd2235a080c1210246040408448b9917206bc8518aae94fb0ee41bbc377093929b631791f284e70c8413942358c1208d206cc0d914d904163108104803f14d400f405d8342017253dc5d71da929e60768de294eb124c7c847238c5e427a32fc62f1c9d0bfe17e82fe8bd3197460043a78c5a1c8a12dc0bf1b3900e601c83a6846b197c2f44189831608d2003c25b000d035e06b818894e718bc86b4a6d888a3b1a375c65d0dd529762ee91ac9087185442148b9917206e447048978372) (q (ReplayFast.packedGroup 6 0xdac05e802920ba179414589bb09a6138492681dd0d5623ac343907289c326ec878823513ae26ec31584e10c1214dc4b344d382b200a2145c029064e0dac77389bb0516134c39a88f315123ad2269c0bd00520c9c773828b09a60dac4dd924c89a70dac4dd829d1d9e0bfe75a896885170c9c773905d0d0217ac2694029817a0dac01489bb096e49340ee88e90c6e3e5c32682ff021616b2014c36b005226ec2c0828b0ac20a6439a88eb109223a22c0c36b137600a4145858111d623ec478885f0cba13c432f4581851615861b589bb249a02f2145c36b137600a4315895f12c2259c439909909e20a2a270c7af046a197476842ff8f5e196c47a40298c961834190836b00520be449989bb04ea2f6419080290c1a39d433b82e50ac105667db905d0c8e0c2c7ad82ff219902f61b5840306d602f44b781591f6e138427984d311922c7457b862b132617a43d744d3864e0a7c2c0868082b30dac4b780bd15ee192c01484d30b661d0c0ac87b1123505662698af70d7605623a1c29911911aee3d880a50dd5056635d87b1146900a6185832102b630843068e6902b2009c00a80290ffe210a306c2e516d102f605e836b12de26ec3158759064e3edc77384f31192264c3a185e98dd618342bd85e90e251d661b5896f017a192c3e785b316221e6c05582f90532140c41d87a1102e168a2d9c36b136619343bf86e90b651d0e40e8992817b0c8417c86810616192c33382e516d22bfc73a86210ac202f230dc1f71245183e2638ae8846b08d454287ae8b6722143f489808ad330d4947452f8fd24372227c30f05ca0d6218ec761063a1f421d7c2a91fa90dae06489ef232d0b5e1869122834309f447540c994e603241d781a10c96191c400836b07323cfc24e82d905d2189c22782d70436008c3a1436b81920684559864b2392183c32389390a0216cc40087590ad20e8c1c98835105e009c29781f1149e2e9c6fb8213038a0dac3f7460f91462d3a2d9cfb30922186c77384ff0b66137419b8463104116ce30d8ee720720cdc78543ad853e183c18140cfa44e31aa046c0cf0119095e2ec8998819303246e483991ea22acc06483ad075e25e412b88b311a21f2c5df81dc875b196c32c90b31631095e31586630f5e1c2431a86330b6623645818809129503264bc8ab3075e0684325880109c21d641d680c907323cfc24e80fd022a0b64174862704ae005c5cb40c981922af43d786351135032631580c90c9a183431a86330af6236454687a7161d032631587811456032446047598c8e0a7c1988fe310a61d6400e4979956644522e2c71d0b8924c66768b8d175d22ae10a82da9147188c54184a28fef3edc3908bb10a110ebe0d08327232e0e6424e861f148e0ebc4518e750fee19ca451d1970732127431185590cca189c79f8a47075e06841ae8e5b10a51f6624f8765214d1f4678b87d908251d860e3830f0fa11a461508c1485a3464472f82d08827071c5218760875f2acc0d0904d0c9603541cc852b072649bc1d189310f3e17ac87f436389920d8a12ac3270c8e1e620d0c3af04aa06844c188ab06fe28dc3488413096e3a640858f3f15691a461d788ab156a0e647a843518c3e0d4212ac3af01aa09541cc8ab489fb192c17242558342192c2ee904d01aa13f434885a10bba199c1868d8924de0f8412a8ac90fdd13f606a904d09fe13f4261c3e10a2d0ebe45189791156299431b911509860ebc79f44c38c6e18ac3268781148212e426189a694cb228c31b83af1bcd22ae0d08979115529064e680c9137125e606a8399159d1bf618786fd09fe2c5a451c8a312f212da4f7c399148d25e60d088ab801e192c52046fd838e40e445586fc914703541cc864b13de413406a83990b42177434846a98bb225e2348c79b0bd6191474b86911fc906860d086a9073203545848a471ea22994451911512661eba584c6a907323d4406a8637222a1cd48c187ae948f164c8954a1d8c261eba354c1a1143a27bc52384c3017208843544a47910625fc4dc84f10c6e3e5c3d8810b0cb6379c4e64a1d8342287241ec5d912cd06868cb83991e7e035424e883d1ea2042c3118627092a164c2ac81151266445433280170342291c326877f0dd22f2c3d74acf8c962c2482685dd0b423c8c5a14abd8fe612f41fd48c1918212f446a4a2b8f021dfc31580c924e62b3c25e8afc943b176455e89a493df287426189ee943b28ac50e4b09801e2f0c82688a116112f062958bc11fdd2f2e26887cd05392f1e304906e9787003c559d04d01aa192c5594bc18ae6109479e4bbf84fa0c5a5dacf9522a12d3e2d08556931717644c54099969e018c024809896ff2dfc47f495d816602a405a80b71f8a07545da48318ba22572123c041106109061208246977320c47df4bb5976e1eda0b4c1691e292ec632380bf067211425d3c647003a031419b8852964329cc5904b9b8bd61f7a5ccd26f16892e5e227821a97270ce41974b8f808a365c90c4b8d99da2f041118bd2840f14c41034b7f84fa268a5bac5310bd62f6c2bb9092961314ac2ee86450bd62c2410346ab91e21aac47b422b8456405211ec23d01892d3e39e90e8968b17cc2f880c4968719142ee85eb1d2e2c246d187b4966b416411c4b178f52071c8368a07090211e4506827305e619dc2f9828695df19142f580ab0ce6) (ReplayFast.packedGroup 6 0x3d4a11ec4c90095080e1ca84f883db10140164091885e362202fc1ed00be0c3c3258d891cce1f8c53981c70122080c21385030825080e3d481c7061e41b47e5869708ee28320f6c53d0295058e1f0849c829707fc0144089880e1f0202fc20300be003c0448163029607b414886370bbe18b4326877f0f0a1d2c34385d7047a220432d8e6710fe123c3bb8521110e17ac92e82f722c508f62ef8407047a3a5c1c08a7b110d07b608791428297017c007814b0405058e044863700be1934101800f02c621cc0f685d705c613ac4b542e38c6e19343bf862d0e8e0a9e32d896a83db1e14343877f0e96177c0f684071d2e175c11e838114f60e9c2778a28847b101c2ef848b1ca2473423580e30bfe179436986790b92141411e416380be0224007820310e618dc326877f0df2175c1538ecf0f5e13ac4fa89ff062a058c71f42a78c6e19343bf86f903da0a9c27789f7157e2802153c5d715820fda044c95f10ea175c044897d09d61392044c05f001e080c0f688e305c5017e1c68089054e017c2e984e51afa138420440898f06017c2e982a70cb221cc044896c871b18d431b897a854f0a9c02f85230cb218b41c68637052219346be877f070246121c6c05f040614f42d28109009612f44bd42a78f06017c2d28d7d07020e34153815b184220cc7e49074871b017c3c185a5040635f42e983810cb21f3c3d7887309d625ac24884ff1e8647847e586970719017e29e805f09a61584889888913b613bc27245618406177c79185d70ad2101c2b08e970e9e24cc92b456988121392269c05f040625cc2ef8f230bae080c3c1864d0efe1d2c2b0910109a51586248840712a248841c08027153a14fa02fc53d0ad2017c889924d11f9017e10185df1e4607b4733927f1512158449985d70f5e160402f88768b03221c27589d08ad3080c4b985df1e4607b43c18ecf10e625ac2eb8b568ac302ac2f5864516223a5c3cd85030f6a1cbc6d144d38c5a2a243a344098812139c27588828813273427788808533177c79142038a7a080c0da81f324d5080e10190f1036a07cc2278234840706d40f98299089e080c11a42998bae06d40f990d909a608d2101c299053906d61b58203036a0cbe2608ae0836b0dac101832f0bb243d40da86350f5e196c20484b9162910261b58203065e43d42ec84091546114a0dac36b04061764014832f21ea268446b8561160206d48078948865f0cbc101836b0ad2162c464456986d6080c19785d90ad2160431a87af0cb6273c2c5c6470209160650f810f08a515a646b86350f5e196c32e88dd0d6a22ba1b0c2a506c10cbe2b485810bb2043c197458186d6080c4b7456984060dac44245418c461712204ca1f0972289a197c20306d6450c452845285ff20043238b450ce23f8c280832e84070bfc20485690a8221f44dc84ef07ee114c1c0810b1e86080a2b4c2ff12cd158631587030e0a2f1c3a3454186d626ea171c3f705c6114a204c2ff0812175c3238105040726d431a820285ff0bfc27684f10812191c44181050e690bfe2ed83f707020bfc819845285ff176c1fb84e112d6196c17f44e187023d42082c8bf020a1eb2204c40909c2150431b864d0efe1ba454a89668a83169c4f54537899a1092204c4e10bb6493420490f1053a0a6424884d31e6a4302204c5db09c20fdc1c08235249a14dc3d8865b081114de1b580a489c323c42ed836b09c2213429b84f10e2514de27085358bb613961fb8db708a5138627084f110c113862ed83f7070224043d8865b1ea224321fbc62b07ee182c3048fa288133d444b542038e6a080c4db42cd8a0a1024166444f8bae113a269ca1709e22262229ce990c12184c6f6444f8bb228521fec49f0eca48b424e43618a72150219ec39d147d0c7629a8690851b139c30c428b8d360cf2108c62d1c1d077631687d4825b0c9c44740ef8c8e1ab2014c36b005204b407781dd20b903be096821120ba099c19380291f6e191c18782871f3239a4070879901de0a2c2098db885170c9c323830f053e43345da84ae81df04b4193836b04224174133828701ce03bc7db8ee70c96166c1f78dc8842304b41b5802920ba08440eec5eb03b908461b58029025a0c9c6f7905d047206f4325859b029a2d140ee414d80262572096c36b005207740a6812d0052192c2f585f304220a2c172828c842304b432585f3042200a20a6c36b005207741b58029029a04b42f2864b0bd617cc1b0832124f619bc1fe844f05ca0c72227c58b0c9a1e1434386aa87fb0b943e243618c9617cc108c30f089e0a1c0e19108825b0dac01481dd025a0dac014864b04220ca4190828b05ca0a343d08aef0b450a361b589bb0c96166c18e8b4d051a162c3d7431d986a166c2698dfd0d810a2e190927b0656104c145906d0a020b94229831c8517038c7a38761002a3c5a108c44f0ce619dc7348e750a1245041088412825b0dac014812d03bb178c6c4412d86d600a40a6830f0c961bf40ee8329064249ec1728dc1051619b4282861103860d847ec80e102fa041c27283fd0b3604b21fece970fea0ff2269c59b0ad10a2e0ee8dc10c960b941b580ab0ce2166c61a861f1a5235846538d5f09ba0dd46ab920d0966271a0eec64b06d600a437e844f0ce619dc322859b20b20b9490f8d0524c2275c05284b9122d02f62be83ac8053))) (q (q (ReplayFast.packedGroup 6 0x2bc2e08055205e3c7c6754055882e10847b9836f1a3d00be43b80e91a4a031c2398417083634a40178d22806301940d5880a801734ac018800a806b13347f2403181d217ec692402f9ee619ec2b88fd48013037c66680dd1075000669380010012348c017800b9a2603ac0738132801303a46928447015a00c439587290d1e1c4438f86930012344c07080eb01ce3094666841b006e1f2a004c87701d234941288253049a34746958d110012309401a8d1f01a2002c0338bba806b40b475c84cd099e057c02e8cb88017469c6d6400981ba2eec6948d2b10ee03a469280d11a3e00d420c800906ce002c1c48229045500c643b80e91a4a031c239841b0832309468f80e11a26094c035400181d234946938001184a037407080df1776344c01885fb005e34ac6948d2301a21e5468f4031977601540748d25088e031c3938e2d07b23022017c0e91a4a17ec6958ff11a5100060748d251a4e111c43b80c700ee00046478057032a1c2c35287270dfe11cc20b841b1a46109426684ab09ed00060748d251a4e111c06380b1015e02a40008ccd01ca00bc5dd8d1300aa00c471683d99fe632e2035cd2b01a234a2018c03110ee03a469280c70d161c9c03584730bf6469c2108d2b01a2347a046cbbb006203a469288770119000603b80e91a4a349c223887707b206240008879011a348a43cc0551776368c1ef8d2887b321dc0748d25018e1c9c23984210836347c6918da307b220ea43bc0e91a4a02c41df83cd078e347c7588d209093315c4248d2290eb0dbc7b9840f074a34442d2854f1eca33aa424c15f02c232e407c903690870b646474133815a2eec0998ccc907704e45dd40e981d22eec0768ccd101702b4099c1330f9730243c5c2d918ad1d367c291368deb18fc8698ecb0ce51aee3238f5f20ed074e3ce81d285df0bbc18844d5973217e21c1c2330706135230bc57504e23e3a26dc4db241d0fbe83e847b07dd184600b8ee8873f08fc1bf430183fe0a64014423f86163d6c11f829f23ae0c0418d86110c8e0e7a0c0c18103f9184618d830b053e29222e4c9e311ca25d22c7ce69210915a631585688b130c3c75245698cc6438c3d745459bbe39121e9c2f3038e0f3a1cfc30b037d0cd608781b123b906fe14f8bb5075906662e489a080e334241e983c7175d018e41d83350922187c3fe85950ad2018c0e7878b00e2419432a84a5037e3a746cd87e1073e06640cd881505be189c30f88aa837f125428b804b1cbe1aec0df8b8502562dba0dfc3c720562db2031c4a5050a1ff42ca856910760cd4249861f0a8a20541d281ff00c6184433c40638ffa20ec24984950922189c31181bf1fce163c2ba81e71ede0dfc2c480628b1f358c0f8826d0f96177c94441bf8b2a15a431386230c3e06fc0e285170caa0b7c0ff82150b1d15a624986270c3e11646d984650a2e3f9a2a2c83b0ffa202c1cf8381066a1244311861f035616543ce801d0ad2185c2a245698c22120a2a2c9bb135a18b42b485450ea21d343848843152e1bd454d4843a01e23ba41dc61f20d50cd630f906b1be60cd402548338f36200477180c4903b11ec28e81091ea6399c0ba831087c748ec1f1851689ff13fc2488de715aa43147998cbe901703946c747ff85be190c17447f58eba0c222c2c271059615f42ba82bf0b091f8e127822317c108362a4905680b3076402c822304191f564eb81b90fa329fc4d047cd84462f3a35ac7fb0d691f2e1bf82448f8b017c00745698ad223ba21dc1ff063901fe03f808508751f0658f8a67041225523d8c5e120f5020e0418db28f4f45f492f87cc819b15cc7c1407b819a01ea3d0ce4d06d51e5622184190f29048e0908123002a02b40ea46198c321e843d38223171a12b45bc47a7975e12b45bb47a199da08a41138ff68f3b066c0ce90768f1f04dc804813118751e0e5bd8783025640f23c1cb7b16b62d7a3acc7591932326c60c8387192d1d6609787588eef0de445846198c3212b4644879d16f91d861f4851708ca45c23acccd9183e33541c38cd68e8741dc357850316891cbe13e88788e0b459424f4617897e1aec30b86fd91e61b4e13e899a8d7704dc1e981311889081e2f582068d6b1abc3c790d28d5b22d430c83c317a11aae0618e6e8d432dac09b812b17011a6e03a8183240506de73181b68d2f3f542064691923204644a3468180ea03a490146799fce422a132c2650d5d197e1e38bd68c332e3467c461796ce04ac925461194f224e21ddcc35218e1aba065c3bb077202c4065460d8c861952305cec31f0619c2064ce910191102630f84088bd3126c1f445db88d21a822e4c27d11f1171627989388b672b4c86941498292395c35743019f2a052418045818b020d6a1e0ca51078116b62ee8d8886bf38d41af404980923a7a2d3c635143d162e24890ef225111260ef8448874318bc487439187220e8441745819cf60d622b4c1f712c915862f587b48a77446c4b542d59a86380c7c782d5017e047a284c62705420a8c3b2849f05ee0452282c5790e3513be01382a115991386087888a89a7007429d811e891715e453a44778e4214247db442f9ea62aec17144278226185a204c6230c4e46c2203c4f5106a0e7c08984a4862b191c18a43f7986e34321d3cfd11d2a0e36074843e862b0cc483342f790162142171cde91db2) (ReplayFast.packedGroup 6 0x42c14e90890c9915c60c281090095158e27f8a728ab739144c84095891602522aac30f02f63fcc2528dd900de1e0a265c18301da1e0a0b9c5bf0bf1046e498861909961cc470b92010235014e0b9878f0aaa04ac029417382e6298c1148227189d15563c78d468a2715cc75e90d284cb099c1324511a2b623ba286c5970ca506e623784ed04fa201c0dc87730ee21c243a285128a071e7490a405b80b631d227bc46f15e5136e5d18131190912ce1118bac89633324668822319b512ae7208990848f3c3c3684185873a1d7c0c28ed282ef13d42f0839d094a2cac0bb8ea482d304241ca8e67094a11ec123816888e7437c207406b8ba201aa004c00909490cce6ea87811f6a0aaa099c643061a42fc198833321d6040c784813288bf3b4c1b5445592620f2c5de87cd1755006e00d85e2889b013c2bc811521f6151c8ce444791e213fc27488f4885302bc19b82ff10a5108619b903087df165c409855b1d260fba20dc52b2471083e087886282ff083c0bf43ef9be60fba209c7fb0e990fe627f881a87b324cc538420f8bda083a0a1c5d302850eb6023845e875701045dc42fb8c3a2b2a145c6470e01056e0ad828a85bb2f045ed41bb847e1ef2048d2691bb2379490f82dd038e0c3c32781830f0604443338091092206ec25880d8837737640e391d31df63ffa048c30f0cce044c08882dd0c9e37646f281c7093a0244554854b180e0f3c06c81bb10520bec11c438d84fa062a1c4c95b14d50dbe1a78c35172a04d40978b631cba2de203bc5eb0c8a417c03b43698bae25021b3c52b0bba00641d188a901aa371c56880c308190d9627d82950bb50cb68a983ac862b3f4403a91d107190bf62eb81f72041097e72682e904bd0b564928a9313ee28cc64142a985c2000213ccdd91ed63622135c49109c610a403042539412379a128c5e713cd09360738a070a3908de11f82e9062906461cc81908457119452b41bba33e43ea0cccd93069e41da0cacad524d237642818f470825040e8758331053e40c408186ba8323164c0cf418b8cc63d24384846b068e06ac28e4189814e0bfa0c2c04d0011040631f90bf06620a7c93b88530a023f8c5ae8ff3015e09b4080416f8c3e189c24a82d482c33edc172415da36615520a3cc23184e08945ac4133843e3e5487341279bfe39648284101865a439a07fc0a511d103ce2e48d0481d313d43d240e783920704588879b018903866e0826a81bb39248b2810081b305f439f8f6a80ef17ac58880ab0c8a01da068ce7f06d5029e23f8df08147011c07c816f022902361048000811716243af8e4d00f7013492240778a5217745cd87b519ea360491f8dc71c4a1152028ce7500a101b619883ac80d7179c13e876680b704c45ca405787ae380201fc057007e175c02d806b03fe0a141748cf704fa21344b1406b909a239a033c4c111e50176326863511e5016e02d803f166625a202dc4c100ad00fe142819900b6166c2d1855d00ba07fc1748cd3007e2f340988137192a396c62e403f877e0f940c183df007d01760cc828505d204d409c812f18ba2f345558c94807f33dc69a8d3b1a6e00f4386814706ca30a438a8ead007d016e0cc828505d234f202bc28503fe2dfc2e482e919ed01562cd8e6c80a30a1c420885c808b087c3228fde80774a441549170806f21647ef40319a6235b42b18d6a805f133420a400d88d20312002c6c9087100060028ccd001a001466680011c12315a004c11501fa1272000c0011a4a01bc819400180021cb40008005199a00247028c56801304dc5dd40018012347c0028ccd0002076c006c00d177500260048bbb000a3334006c13718ae396c51e4009984a34a4000807507be0e1c6904005800204e45dd8005191e049c6dd8c56800b001409a8c56800b04e45dd806d0003001466680010c4a1884056812f003a323a002c0010c4a188405680e51776007451e400180022eec0568a3d026e1e2a000c0e91a4a000469080e71a2617ec69580a31a51000606e8c2500ee039466680e71a2600040748d25018e003468f8005082e106c691836f2476136c2668cb902c20614004814501e603d472f8c8e8013111402d85111c3e1ac405386bf04f206ea002c0e91a4a11140728ccd01ba30940008877015a036439587290e2e1c7c349803718ae002400283ab095a210a004c0dd184a0394666803718ae031c056808b0012057c0b084cd0df632e2006c0e5199a0374612887701d23494210803b01b21cac3888b8680172da46e34009818e02b401b808b10ae2122000c0e91a4a349c2868d27000234840048c25005e3334072800b011a348a005c0e51776002c0748d25088e21dc063800d08e61ca4349876e801b03ac689807700b603a4692844710ee031c05880ad082e108402a8d1f1a220dbc7f2824d081e16940068e330dc21a747eb8191191e3c1c65c400d849a016c11b8f6503ae00346758051093200c403d8191032a32e407f8c8e80631c5c1d584b3093e396c647402f801601dc02d80e91a4a111c43b80c70162062c01781890d3a1c9c0188e3308e62eec20b841b0842039c6918d1f1a26011469483e510e900be00580e91a4a111c43b80311776039c6898251049a3474688802f0e561ca438b871f0d26015c69183690836480422683f9096632e42668c8f05fa057202bc0e91a4a)) (q (ReplayFast.packedGroup 6 0x1b9c47c88fb0a4223d432d829a83bb01d425d84ff11ed03fe03a84bf11de37cc8b5808f1bca247410780ff123505ee2798248811f01d425f88ef097637948b58df302860ad4047849f1bce3d4c252848d070241840bd894512ae24644b68959129e148429f829117e1023e03a84bb061e042c047872d1c123b741d5817d06ba25b409e831305023ffc4c8408f82160bf46f28075061e037425f88ef1be612ec6c485cf011e244448e89590522068c0e384470422369a047cde51b2601d41878d890226042c25f88ef1be60ad48b584bb011e0d3c0de81c3038e05ac14e895712da0bdc290802b105a0b5472286e714da1234247849d129e09ac5a286ae811f0dbc17e8de500ea0c3c06e8d89022612fc4778df3056a45ac25d8fb105ee00ac047896d04220774246848f094e253c1c283751d8a13720eec9570b9e0772108cb3b02722cb20eec2910a42077479a8210870b31f409c8b8283bb0a44246910b03b9023e1878fb1011d0dbe03a84bb1bca1eec047891885fb01d425f88ef0976379408c8131025e1a443dd81c71bb212042aa80911b762e8215ac6390c7a2472116cdbb0949081610291b70471023e04887fc80eb23cc03a86410ca216544d3806912d208b404780750c8219442ca85911bca07fc0fb82b116c21c14805422d80ea190432885911389023e03a86410ca216444e28de51b2601d432086510b2225a408582fd0b2a269c047804f022a01a407d849b0f123efc72481f70b1a2ddc80f86d5233a15dc1a78357045a25ec2b782b508a90bf604780750c8219442c887890b2a3efc2bc89a705fa01a41b742fd80ea190432889690b220bf21b7cbad07860f345d78eb7176504a670d87fc80eb25a46f2808f00ea271c4e283630252227a1b1c521021e303203ad16b00e90bb602082e2855f04c46438227191108be8638d711eed049628a880c8247153c2ce40cb8a9a167203ac9a7138e023c6f2806901960494104822f00ea048c05780e5043e04d40958c74845f042c6c98de506de08bc6b881e9043a087c7b18027017e055c09086a1021604ac5b28b7305da2632117c13502562e547508b78824b27b4087889e8197269c03489c7011e364c6f280cb045e04942bc83b90c2208741578611134e0a5c5e4864f1d0e13142268ba512da3b4c70e412580d22dc4262864f14b208245b1821f024a07343c1422f934e474403a8fbf1b2202bc10f822f055f08242628a58845f316c1e68c58819725a4047887f134e08bc8e880cb1b221a6c54f422f9bca25ec6f28d93122a269c03489c704120a443f482af0dda07cc36b822f04ea0d8c1aa8291134e01a410482af05fa199c3d385dd13910d8e6f283bb0fd90ac68e882599f7e12920d1c1c71025023e3fe808f056216544e3408f8ffa269c6f2808f0f56068c6c485e1098a0962197c96905fb07dc4e2425992da296458292711601068e1878667011e071c6ec92690f520c3c2f080d90b3a068c58887e0811f364c327830f04b2071c6ec91df0cce0f3c06c808f047203e419083f884b30ac44e385910906269c1878de51516037403484c512da2c0456f838508da2e14095825914b10ac6158855d061e3794197861f22ca19442ce8ea505fa071c34d8667079e0ae42a687ec85fb0ac417e432f893e0ac44d38de51b2625a4034855d02163efc4bd829104120dbc15781f7138a472c1e982fd934e13144e142b9986a2cd2047c30f1bb2199c8e38485011e3daa158c9691bca1ff42cb897b0252271214ec615057104a610482910c7614840fb90550e921d4437986d90de20aec1168129213905ee1878de5038e37640bd81831ec21e0a07fc0ff03590a5e50883d1079634b212cc29105f908d661a905906b105de2828db2828718b41d0403d828619640bb803d046a100c22f81f30ba215a425b4235a32e08d408481430cb205dc01e90cb04b206d43d78635140a2b1c42786bc84b307cc2b485a70f5d08d608481430cb200f422f81f3222a3ad42b48968828705dc0a1803d0c1e13242b182590b32196c22f81f3021225cc88a856882ef13040bb8973099216643078109007a14d457241778f8a14f401e86590ba605dc4008da90f5e08d41c0863503e612940858453117a1fe42648ee31066012c40b8109038a06d20bbc4b70ba600f427241438c96050c7a8839902ee13fc20141779ea2379c0bb806101f20e0408582971f721d4437884ff197e12dc0a88e45126d0a5e27f860e84b3130458541778c9637ac0a1c4ff095100f653984ff02ee050c3e2803d09d229cc14e866106c6130441f8ae50a4609641c08fc30d7a2b8a12cc4a50216283c36f893e82ef29cc8cc829c828729cc14e81430fca05dc11e4143807a13a41b1803d09d229cc14e814308be0e6479f81f3021609643d982b10de21e1c32686350c66293441f86bd109509662608a0e828700f4274832e807b29cc14e9199097a15ec2b18d7d0c9a1dfc3a59015007a0e04315877d0286148c3ad84c114362b744238723052e107412c456389822bf225ec4bd09822be225ec57b0c9a1dfc374845f03e6465c79f810b0562130450d429d8982158c539829d09e213ac56e84c90212269a14ec29d11262ab4435429d8ac60a7425e88d511ae13a40c287f2897b13c42758add030a2be214ec56314e612f431a8571036a0fec46481f31e7e) (ReplayFast.packedGroup 6 0x85c51790930b261e420cac077156505f66a58cdd067e34e20bbc2bd0d5d056e27f911882a7177c08441478aea395a049c64b007d023e2ef8437087e024c04741298a7a00fa009c0131ce1048e191832482332da451c40ff8ab625b2070c36d21f5037603888cb0446089432f8930819f07dc68740a5a20a0742047c08503d901ee2e38c430b9501d60169105022901864b6889703622232012c48b082900862708974801b0674006401b803601847a88d93004a0d3c01081bd231500960478061093a187c32884930036029403a8df309060ac40124075804201842528113061e3ec4428808f093a01ec6f2807501ba006c15c80cf06c204ec07040cf8042006c1bf807b0042018424e84a502260c3c7d888511bca0ae41028ff4811f006c03d8061093a45ac05282b10926033c137406180421ff4030854b1b1101866f2808f00c237cc1dd40619bca023c0528eaf00c1023e6c98021014a023c8f78df31d162624010808f23de1ff477a807b1bca01d418780dd00360382047cd930ffa3bd403d80211bca01d418780dd0036023c02b86191b120d5c2a580e18d4e12ec4eb407b80420c3c0ff807b093a1544333407b83fe008430f86510a9a3622012c04b0a262fa2010c02500421adc021916b0f12002424f8ef520c1008601280211c7600948308eeb093d008683180251b26193c070854900f6379401084a122ca03fa070c0250f121292067d1ef07722272065c3df207d024628783f680a3275c0d88712804b008404780751b2637943fe863f20ee434c89f80e1069a1fec01286191dea364c0109077069a01d46f2863f01c2023c3fe90d30ff644fc0128619007712940208008804b08ac2b9803a8043364c00d8021092236e43e3801b00421244461861f0ca2124c6f2805120d2086401286110949014600d80210922187c3288db9092612540288075010e379490f808f004a08b430c408782323af2030c3bb16220862012c0751bca487c052808f1dea009430c83bb23de37cc5888eaf043101460ff8e230a9e1292012c3d71d7900866c9802500ea379490f80a5011e12743b2849f0af20454308802100c2138c2308efd00a2021c15883fd1d6218648f78af0810f37cc08c821d02521862028c4e3069a3b942db86ae80431d9424f81150042184424e80751bca487c00d80a5011e18fc6dc865103b63a1c2268df307ae08740288618804b3c243ec401b810e006c129802501223c2404bc6fb093d00960438d930036094c01280a5011e01d46f285170b3e146481283570382032c0a9401b810e364c01280751bca029404780970a2e3c9c2cf8519204a0d3c1ab835501960ff430f86270926194422c830308ae1674242845d0035032e158891523de1b0c24280c3043e032a04bc0871b26009415880751bca2454047809706ae0d5433380cf23de3b0c1dd80cb8c323bf471180cb0f2d033e6f280a5004a364c04b808707fa187c328834f06aa0a74073859c812f147401291df014a121405780751bca2454158808702ee0f3c047809723de087c30c8efd1c461e5c09184a4812f00948ef80a51b2601d46f289150562021c0bb83cf011e0ff40ff861f09220dec30c865107761fec0ad82950d5e178c1a44091804a02940674087810e044c0e38025014a0f3c79d8194810f231c2524025a2d607fc04881dd033201d46f28d9302fa37cc04780250c9e2aa4043861906a60d3414e820e810f37940a384a4804b024401281990a3a12046f28df3014a023c3288e6d0c3e127c1cd8147010e09e404b41478572184410e40878e82021c0a34091833214741d581830f2d00961c580190332147424081d503ba00941f684a5012215e2107c1990a3a120402841dd833214740ee83b506ed06668b58d9306aa0d5c6f2807502fa37cc052808f041e084413581990536199c10f821d018607ac2f18de7045d06661078198853737946c98075011e05f41ab821103fe1862135c02b0032201410e8d970c310846107871b03bb37cc0ee420f838e364c1ab8de500ea05f46f9808f075615e43088789043a18645db811907b6145a0eec119077a11e428b41a3843e030c9044199971e1292052c199014a01d47a981dc833301d40cc80a503460eb4107866504060772107c19900ea0294733810903b9068e03a8199014a068c0eec4bf12c9066603a80a5024312ec4b640ff83321e0a052cd93014a03fc40983551cce042207fc12101fe01d20becea1243e1462090c0a51da607fc77e85e11b12364c7118de502420fbc35b817d1d4905ee31f87768233119476285951b3d029608c817b0c22029419e804d1da505f61aa878282f712941ce80a5814a01d208cc075061e3a94052c0a501ff12fc02540a5811e01d46f2916b1be63d4c08580ff0f56029408c84bb12fd046684e86ed0dce1d3c379811902f6405425d8b2682f712ec5914119852218f41048119057502960fb80a513c21e9c4ef413b8e5a382472591c302f903fe6f28f531c92042c6f982ed0c22087407f84bb00e903fe8b581ff1bca275c4bf909d0dde1a2404780751b261b8c08c8c7302760d5c157408f80ea12ec07f896d09fe01d425d80ff12da379425f88ef1be624448b5890f0a4224040478861056a050c486848f02f61cdc0ad890282f71ee40bd40ff80ea12fc4778df322d6023c07f81dd0a5e)))) (q (q (ReplayFast.packedGroup 6 0x9c46ff8efd1ebe189c876882e80bf012457f815909f90126012804906d637fc012804906d6188430f806d21da05a402f88a90079017e012804906d601b46e3916d03c2233419485dd00bd05a672c8f70809300940b486450c3a16240da839d0bc2192c2a98559009213e42d041b58c8e05a40128ea524fe17842c486450c3a192c0da81bd0aa615642d084f905ca0d7a0dec39d004906d6194832b0cda146a0b4c0250c8a00f40368ab31bfe05a41e288a90c3e472a0b4c025007a1914310830b064237145598efd0b1e083a012c03d004a0c3c733814a8113453433a405f85f619da012c03d00be08f40da816900ba1dfc3748781011201b41df80290c5609ac0de802515860cd43898e4082d3475c0b4405f80be02243e7823d029609340b4426b93ae09aa044c23d00da0c04610814b01121bec7a9408986023084190830b0b1d01b6144806d04de052c044803c851300f43d5826f02950a1e1ca843880db0c8494384d90616192c0b682870ce60b9414f81bf0afa01b2143c16d0f3109e641e8e411315081e45085a10c8a081a137c45f21de379c7a885511b121d8a135c4ab12d9099e323833910ce19d2130c9f10412244a0bec3f502f9077614886370f6607cc1b582891d2106f632d8ed6833301348944099945a0daa012c5d712dd007e00f85290c920a7c31487a1066206640de901b1e3d007e01e801f0a521e8432485dd0bde368c2b0401f804a14a4324805d0efe1ba4325908f03ba30fc2e7826704d6007c31382a10e3207f200fcc3f0cca14a400f908f0c921eb47b3849501320ba4089826084d707740f98e4105560a3c3d686dd04a5099e324801f25060a7c11f831b06160cb2130cefd1bfe3ebc0fe882f042a04b2012c02523ae00f2012c02500ba1e14343826112da259c4b1880711cd0986324825f0079009632492850bc20e7425b825f100213fc3cd8ee31d4a20cc3f08f15014e00920c8c6b723a2156202ec64d007a18c4325805d0322475c01f825f85f21e6c29884ff1736097c75290351c99097e2f58f3d05ba0b3c34b41918c9a18cc31a89c680bb1934319863500ba131c581405d80ba100c01e81911b91017629e805d0c9a18d401e86331442475c049405d8bae493402e41b583fe06d212ac5e12375094e2b486090c2638da10bc2c917bd00de53b8990803f27bc2c9801f047200dc1cc8529238a154c41b86650ca634f47d7825516fd00de2948593003e471465a839907d5007e0c883990b26195c11c801f211e42ec6ad80371aba160c1d885290c9244ac6aa83f10832010c422882f236100de2c18593211e0efc29e83dd07aa195c5f2912b1aaa3e24618870f083e46a44228e69013d007e11c8593211e14a432485871fc2007c10b80372176195c6e7904713cd00de1d885290b26161c84785dd24de3cf40ae8037167a109211cc191007908c683f821a8457493c3df421992da3aec4c8414189d61bdc399814107063c820edc9c1097e00a20d4c01b0f91060612f8e90825318847b88d3f0c8a0c842fc867703521f72014c21913aa00a44b589a9133a04a44e7822b11ea060484789d121a20c5c3bf87850f0e274c37486d70e12034480781f3046106064db836b0bb207cc2bd87b30d0a2d4c82d897c825300a410c8128805325ac10c89a904a627540ed8029047215ec326877f0dd206040f9836b01a204220c0ce410f6628c2014c9d503b60c8418582610af63a9432680290efe07cc37481810f660aac35484d11439060618585ad05e6071c8969005030109864ea8239898e27320edc15913aa263c7db83270e42076c23b8d99118602cc0d38e6906ba08e43328c3f176214ac0688dc71dfa37fc7118449025a22a481883910945076e2bd864d0efe1ba472081f306d603440ee837d18f105660ed839f02b1094e4ea89cf0bae14ec42642358a5604ca117c63f0cea13bc0a482d0843326a44b5821922d6175c4e74219803608ac10c422d821e4252115d1571339086600d899d1be627448c7916b11ea3d5c4e74211877e3842107c42302d90816323863f05c905b631f864705ca083c10284ff0c8a191c11a835b06b203ac31f861d0c3e199c1438e750bc2099c41381cd02da00a42a8849c82db27940b68dff0a9a0ef4718416d8bba178410c840f02da084210cc2190726155a10cc54b093908464f285dd0bc20ef42078e31137e152c49e420f841e1914323823506b618fc2cd8ea124c1017e02f8402841f08143228647046a000431f820f14de247c4f881f70b3607fc682420f89fe191c322805f041e12e452d42058c8a191c11a835b0c7e08140e38ea10422166c930821900be282a10cc9e514de247c4f88363114d08461ac82050c8a191c1ad81c7046a000407581ab0c7e188430f821113ca1f0404689f1114e043c14391dd04c23d8c51c408d811a22b46fc88ee84233a941ac835b005203ac30e82871bfe1b6c01e420f9646255c1048a68840b18fc10888ff0c8a191c31f823500020844102820f04122612108c6450c8e081425c86450c8e08d4102820f04220004104897e842319143238205097223da107c6450c7e279425c89d8840b08d44e3800111e608244bd41ed94c202344a641dd8f620daa0edc647061608fc14f885b1031074626d812f02722e2a0dec29f05ae0c247848778833314a432380c30bee) (q (ReplayFast.packedGroup 6 0x44c0ea803f1c0e074c08c8665239a2e4c8c59077034e07fc14286a70456275c25d86fc8233199c8bc843306a2468a082c0fd08f611d423e83951bca041424e8f531bd6187c091839f061e04ec19381188247127430f803b0026048c08cc1ff08ee3edc00f87c3034e172435341059da627cc0fe8efd0542077c0964101a11e0e5424e816f1da503f66f58119072a03f484785e1158903f607e81010209046607e81010e5a0954082d05d007d03f607e83951ea637a4249810500821cb40ea90b5087104166f4849302020e541f883e90b2a3b14869410181fa0e540808de90c86189c8ba82870e5a37cc3bb83e882030e542528105020203f408483950fee423c324856b0ae606ec6c181ff063a13d41f492791eb904167a98105008e191c174803f0302423c0b791288203040407e839502320fac6df8193007d0466396810584aa00fa080c0fd021204040828e4b08ed04161ca83f082030e542518a750c3e189c24a9175050e1cb41f592910b0604b207ec5df13f61cb408083950bbe10dc2028f531bd2188c2f480fd1edd04067a98de90bbe27ec0238395086e170c2e091cd080a10043968815158a079c6b1921b081103f602583f080ab13d41ca805481e749bc7d040e783c201ea05ec39d033e16841ce819f15f602f2064cafb148902f601482e517bd01f62ee841300f902ee1c983a3105d02e62628028801b0b94006409788da00a204ac28516fe0b84614408d8b4248e203ec26924c5012e2338eb2805316a402591ef005226ba035c63f066204041178235037d00a60468997017a1da438180290b52012c03e88ef04fa0234035809701720a14723900f012a0c4c0d580bb0d5e1f5c46285e50a56180c2358191100642bc43d89ab101e0bfa05ec029009601f4477827d011a01ac2ae80b90dd20a1404a8747118a012c29589650b52025c3338e4d026607cc8dc4095812e199c1ce8315093a12947698b2f01fa388c09c8175168100a603e88ef04fa02340358029012902ee88e8d8a812b02e42d489a512ca176488e86a2805316a402588ef04fa18fc2ae80970c0e18bc3f88a03037225b427f8667100200a43408939182213cc280873912e614ac17f8133015e0a141888821045501f64bb808d0b52157447783bb04120b7c000406b8b52006c2d4806b0c86012c3eb807d03de24ac4008c1123960c6440084070cd6084c210407d809616a427f858b135601f474884ed134901ae4bb88ef012e16a431f804b0cce14444cb806b056e26c405d809505de0c6204bc965011a265c02585e1134a025c49584ed09fe26aa04bc04b011a16a428885dd136217844d2862f0b9e02e43c98d8b17f61cec18989ab20ee13fc27989a70a4a00a204ac5a90c7e088408283fa811b006c2d44083944a25b203cc01f012501b64738963101221ca02ec2a51fb501264b682f1132101162ee8fdc806301743bf86e906d607cc13c8252801f007c007400b80163ffa006d14500170c8493a830b001613fc0e381c9006244fc339825b001900c600581c7032e187c3108dc509fe025a005c00b06fe065c190830b0b0207346da800b003600c426c816d0ce61144172829f017900c6190830b02521f0a012ca5f11dd002e0058645162214c405591d70bd619cc190834f006202c40128c17008a020c85b4045852a135c02240318c8a17ac339834f06960c847f480ab0a622c441b28b3e804b002c32285eb0ce60d3c1a583211fd209740558b11103e039c27991d70356007c01881c311a600944b68a1913f211bc2ec865d16963782012c8d30092009457340498bb23a840248f7b09762042024ca8f045a236a018c6450bd619cc1908fe901562cfc1d984a8804b12ec57a400b8016006c0128031003e07fc07940318036002c2cd40258036002c2cd801b004a417417240258be2006c1728fb7024a006c1728fb7033a0d5c00581ff029a00940e48b44804b006c005801f0b921594687400b8036009400584830a56177400f89e514a6168482685530892380401885f10a5617740ae904d024e07f46c486111bcd002e02480af01d601b482e87df00f20b94005828280f31abc1a7850c80db01240e180b1015a14ac2ee806d064219bc1418dff1dfa2b4420681571e4d01b629585dd00da165c83b863f03c61a6452e406d804a01b43348025009201b46dc858b15d901b600f806c80930094937801f009217cc5cc800d0f3a01b67db805f93ca2bc417281ed000212ec1c44049804a17740248d89059a09cc33b80790a0e400a024cf3d0fbe34fc27d9079078a0a0a012d26f0a5617740d5801f09fe36240e081c917320bfc2a08af1004a0efc8b5802913ca0b94000808d04c2229c087892123ba0462012c1c103922e6493782ff09fe17748ff86730cee1d0c17d82070a59007e0368025003e1624024805f0bc21f4c3d080c9073a025202fc049004a007c2c48efd1c461d7a024c025003e0124325926f00ee017c82e85f3072e3bf47c7812d0c4e0e440cc84a280bf017c14c801e80bf00940ca802500be14ac00f8049002e16241ce92450949017e00f802524de017c1ce89e91029017e012852b00923c64314401f80920094036836b00be007c01e85dd0a562b4438e83af1b4a0904454401f804a007c193872100be0dac024806d02d211441b3812682d341747db8327016a) (ReplayFast.packedGroup 6 0x3f600f898481bb007c4e540d1803e25d205ac01f11fd01ee00f823a80db007c4f3405b803e44d201ec01f0cea3eac58940318922076a00fc01f00b600c401e864b232e02d4036842706ce00fa036c0b50c96007c8cb803d007e177429580d1073237fc72c8f5100f5016e8cb803d0062007c325803f24de177406880dd00b5019e134821d186a4012018c0fd007a192c00f803f0bba14ac5598449011a01b40ee80670cc21aa411b803080cf03f401e864b003e00fc55981f300ce01b4199876b0a56023407f825280db03f44b8864b01fa007c01f803d0a56023441e8ab300ce18ac86887850f0e1e04343870901fe01b433f896d09fe0a9a046c00f011903fe39a849121da39643ef85e50c021cbc13e84f1133103f607f80fd0c96052c01f40ff801e03f401e864b0b4605fa07ec239232d039e876912881bb054405440b5801e465a035c30d00d502a6186873d1b9502667a181da811f13740ed40799e4e076a038c5df031101ae3339123066203bc6e785b91fc5016e00789f305ee00ac29c80e680af18bc3c640398352016c3fe803900ae011e1b683d70a2500e64008c11008e01ac01c80fd0d5e179483b8d930ffa016c400801b0c7e072c0548071057e15d472b858506e23e5400b8f090fea0c443338c0702a61ff402d801b0622199c2a585cf070213fc0ed865b0e6a01e44b1896f0c5a0e3203cc1010fa2261c4a989a080e3364c00d880100d6072c05480fd0d5e1ff46c690770a2a00e402d8ef5013218fc16d80dd0a1200a2035c03901fa1abc83b8d930ffa016c77a8801013218fc02385151b1a071403582db01ba186401487db0a1101ae357917b0aea023a023c03901fa1abc6c987fd00b63bd404c801b0a3a370c3f687830936161201cc0fd20ee13cc3578d930ffa016c77a88010702026400d84ff03b618fc28580470f06013c24d8585095e0b6c0c7862505460a8414f92451072057c28e8aa908d610c46e18029234601e47d288f311fa0ffc01c4047803603f4357917b0ffa016c400804723de01ac2a586670622071426a80b5017610a2023c0fd0d5e1ff483b85150356006c02d8ef5013213fc0ed865b0286011c01480710fa2042405781c50e2613ac2ce8b070aea17ac0c588e705161ae40d0404780b61edc02385e5070213fc0ed80ff0fde17cc47e88f90f4623c207fcb070286076c32d886d0cfe239c47c90ab10bd03f63fe805b00360c4c19b80fd0b2e0f8407f851d03562c1c0a184ff03b6196c3db88ed0fde38e4007886c81ff364c3fe805b01fa006c1428e6505863bd404c83bf09fe192c285804707c6046a07ec0fd21a6364c16187fd00b6399404c801b00523bd414280ff097e23ca07fc4ff01ba366c3f640fd8036364c16187fd00b639941898ef50132179433780fd0a2e11ac6e180ff0c32266c36991691c8d03fe337851708ba1ff46c982bd066e016c73288010c7e04148f784d50a8e03fa082c45d0b3a1edc2b58b9301ff293c26540fd8cde016c26187fc80b7364c00d82df0ffa18fc02d80fd020a182a07ec05b1be646540bd405b81fe006c1428d9305be200407e80990ffa18fc325850b0126016c01485971be611ec2408479011e04643aa85f309a6056c08d4119805211e424088010a163a3449a811a820b1e6c2b981770f21023e0a482131f89016e6c9801b05be1ff41df805b042e0b0c15f808f0b3a035442940ff81fa03fc049851706ee021a07fc01b1b260b7c07f847f08f61ff408281098b3a1edc419410581fe026476940ff81fa026427f81db021247bc8b588950792024c23588e701fe18bc08241099b2604242f286af1cca434c4dd80fd0132006c27f81db05be0a1419882bd0232024c6cd822b0f061a9c478810b0fa213a40d0909511cd046631f8379010d042624e8493137603f427f81db02861edc1248087012611ac08240d784fa035a082c65b11e213a47d341018c5e0c7a07fd1ef01aa23ec2f388fc81fb03f470484a481fb1ff428e83e723ca129204cc7fd03fe153c07e809901263a4c28e40fd8ffa38a400d81ff050a45ac014854f1bfe47bc77b8247097e1bf206bc7eb1c8d02668f7916b1129024e5f483e90051023e31f867d0d5d016e14b89310d5a22d41e184b280732ae4353822b01ae016c01c83cb16a901e655c822b01ae31f40988b9c80bf0dc487d405d89fe076a007c00f008f006c6f4861f01fa3dd2007c00f00f2011c007c5e1001e0e5424e8f530012188c7e7404781fa011c00781051bd6237c0ed8a230bae196c01091311309011e0a98f530406011c171800f801e2c8423d8dd91039015627386e901fd003e0078e07001e0c341ca87e51ea611ec54c8111011e028c02e400f8202015407e800f0bbe007c1ca849d0012188c0498f53009a026202ac055021203f4082908f00bd042602a81850209015602a8101885e042202ac101072a00ec29e8054820337ac46f862d0a7a076c32d83950202177c74b83f3156e1e4c24e873b091a295401f4101872a14f424e8f530c4e18440804105964a12ec5864101807e3dc4588824281fb37ac0808105007e37cc08c80fd0202041401f8de9092a189c7a98611002611f423a8149007e2e4c35d4101820a040208cc105023204068b582e90201046607e810508f611d423e83951ea604646f44123998e32cc2678cc28233))) (q (q (ReplayFast.packedGroup 6 0x6425283e502722dba00ccc690032010c63381b51dea2dba021c0191c0200046348047003331940d38b6f00e6031462f8c6918ca069c5b78fd10006067c63381b318b62cdc59c80190086314c77c8058818b006c6328c69034e2dbc0cf8c670ef600643558db2817b45ac00040b5803602d205cc01b133502d616f809880ef006c03b40a798fe04ac0978c4c813b364c00040998002183404c8c611c92328c097813117c6382466f4099826a04dc0958cdf17c60474651403f9d7e00fa048ce0114f900e604e8001007225b4053800f013212ec50780911215029e00080390b6225b204ec0010036266c01c8120813737cc000409188de024204cc001001e45ac2278a1509ee243a04ac01b133618644824029805224c2048c5d715e5006e00d8000811b2c6c241408b8342139c7d34081925a2abc4de8ab080f7003c434407782d6073a038c62d0c5e050c30c8a1e80df02e4353406d8cb6059c2278369128a07dc02d4067877a024a02dc091024500b64378b8911c1007e2418092801b00e4000c01f0212003400040218102019a006c00d004200c48e5400d801a173c096805b005a0084007841b062a02f40c085a0805b0084007841b01920e7406a801f025216841428207074e05a42f5816d212e12240dd400d800201b432d801f0042003c2f0839d001a04cc0688f4b0d0e00b43e98129050a0e9c302846b02d900b6016802080db01bc07f84e70266008400080d1150207cc72086ed0dce1d5c379802100024a141ce85e1001e037408c80a7182603f44198071029201b429386390332052c2b3406f8cb603fc0688001052600846d38a910dd500fe6d1808e804300fc00fc021000201bc036807b003e01dc3928c21142604cc6d48f091e6901ee3228529011501de05a806f00da007c0688e3d01fd01be000800f004205fc03b85a280bb00c456d8098808b00c470d403d89261272010c021000200b62f0808d001e0e74311861d01ce404a010c59b027607fc05a80d10292007c2908001001e30340858a750772342c0cc80dc801b01147ee400b818a06440c2802c800305840008119001601b432e805d01a218bc082812507ea13a477687330ea631bc0a4864501ba171488640018002034408c800b00423914373800d00de16b402e800b0236050424780dc801b008402e82eb0c8a17ac3cd82f90a62475c1898545046606e42e6400181a2046401f805d001619740968109024a13a400081010169002e07f812500160564006400b807a002c09380b5050a0b845a4812d02662d1c33187090eea1a1c01f807b01360254068813301fa44c4084811b02ca0d1a04dc6c90136311c04e80af148e087c5d441278662034405a8133025a042408d812700ba3f8c32d85e50201049e08c812715e5002e13a800b02510226044857e82a306d4672407d80fa064205cc0b913ad053e5f984cf17e9035e6748ce7099e32da054c1cf11721b340ab4097834217fa000c05d09d217940008021012e05247e0807709e601b41fa8293055a1b9c56b80dc8003017427485e50c5e000403685e70292458c18981291f020422000c417025a017427485e5052618bc175865d1e7a17743ef80dd0a6e3604054848f02d20f640a482e70abe0002054c6471fc619c426b9232812f17942f3806d0fbe08cc20b812d00ba16b408d84e905e9021632384b480fb44e40c9407b812e1812033c0850321015e231869e808b177c03d403d829e0c3401e81251d4a00fa01ec0670292105c05a814f02122c84082827d0bb20a140c480d1007e0b845a4807d027a054427480570d461ccc18980450f36191401e91e31042065c0be407d84fa0c3405480d7054a063c03e8dcf1eda0c120c7c6c11752164c3418d95012e34ea06bc5d906060c1c18982690d82035c2c9809683130a7c0a7806702922c84068803f0c5e3d9c246805d008a0cc485e8d8700d9019e033806b01f9019e2ae80b5029e0acc10480670551053e0a791411641058625d80dc818b06240c7819080df008400f8149027606b40684005800a024a010c06f021600848e3827b1c161102037c01b021601bc0e4834f0382070c0b08469093e187c3118627003a0b9416d8271020a03120b0c01b02c101be08584a50a3a146403792370f05070e1a7801b1fc60b92010c01b004102fe83b917b08a202fc2bf41bf87160e3c241405180a222e40308543117506f6018849e8377116c2bf408f8062023a0dcc3af0d3d00a61e38028836b0f2c01441a787a200a2034c069005106862388028833f0f0c014419d897e00a20ccc3a90051065e2668410832b13346fb419389be076a0c8c4e303b5063e20581da8317141c0ed415182a2076a0c4c49703b5061624c81da829f08fc0a741818c92097a0bbc5950a2502460d5809081b3199406c417384da05ca0bac0390a0505be01c81d280fb01f4578416d878200a20b4c6450ac1057627484ed03b613fc4b64133826613fc0ed84eb0235056e4eb87d121921c4a0abc871121e255c19a892682a7054c5f9844b17dd054e222844317d905364b682811321007e00f89e2812b007c04a4021803e00820a5c01f04a1052600f89e48277007c2e44133803e2b62096c01f15d504a600f8b7e824f007c2b24125803e26fa08dc01f1115046600f89dc8213007c4d14105803e1f9a07fc01f1329) (ReplayFast.packedGroup 6 0x9c00b853302ca05840c381f08033037c07680e5003200cc0498043199604aa021c49b00c500ce05880da8033011c04e800d020203b407280eb035602c4056802b004e008c00b83b70b3a024c42a854f0a9604ac04280d109363a440de8fdd0afe007401a8129024a05242e585e506260b0c119801100320d0c3838687006600a6014807e80670f2404b40198cb604fc04a862f0115004602486f90e0600cc05f8344800f006404c80111f7e08140218067023605d403b849b00f2332c91880510bca03347d48061051e03ec160804520322bdc00381431f4e17fc3b486e9055a057448440078022026400c8fbf008605d4102811b00ee126c03c8067199648c402880cd1f5203ec160804f1072011474582bd0aba01fc7348907018e01a45f78bc5170a2f9c0a984ad000d01fe49881b504ed01160748f99008a1eda028c099003200440218067040a003408d8077093648c4665804f02ea028427a808100a2424c03f80d0810315b475880b70f3d014604c801900223efc102804300ce00340ba8077014213d424d8ccb009e0e0404090930a62014403fc111154e01d4332807e8143017c0708625057e424a03bc099040a01dc08d4043802200640508fbf0085028600c809900220814006811b012300042ce408182a22e7a000c11b0936019c027854b0a8e0e4c3338629248a05c4150882f057a20ac0c8926f0001011630c8931065e011203bcfbf00ed01e62a7924280ef024c24e8091092605da030cb31036a2d42022c1b51765010e04880928023011400c800f002238246dd872d0162018403b80310936124c34f8043025e339467184ad0dca24fa03bc0111c36011a030c099003200446dd872d0162382428e804524f22aac0208e4b1dba02f464d8c7f183a04dc0af811105ee08140158043195a018434a871700ee35a40bf8c8a80ef00c424d857f1956368465840619d3607fc645404380220f7c0234011801e004400c804300f22e12021c011008a006402180a1178a003408b809901a207d403b813502be044c0968b9100ce081417b80f5031a0acc284814b03ae0b6c5eb819b049e082c36586cf0d6636bc0a28eff0afe2fd2022c01100320204022800d001e01e45c28061014304bc5cf40798132392407b82c105b23fcc72f820501822e4403c814f1faa1a7a01ec3bd1d5200f2030cbc5017a02640fa80a5026a019c102814b0a122fdc5eb80a1044645c45d985e92485011605e81ff0102026400c8067155649e46dd80b11c1214740208e4b1dba003c05e806105ee00ac02380ef008a386c1ef91c30afe1a7c06b80b502fe445a030c51d001201841f284b080c30024030813907ca033a05ac17d065e33f2040c0990032010c6dd80b1015e392c704851d016a0b0c04d82cb006215fc09240438032004404c805917ee04640508043013207a40088bd705922e1404080c322e22fbc256817c8103026400c821b059600ac062401b8036020205fc01b2291000605f800080a3006c028415b8036056a054c01b01510606132800082ff006c3ea417d80361bf20bdc01b2105021e043800080eb006c03a417782ee0002052c01b014905d68f7800082df006c0ba800082db05ec0004061803601820b5c4730001040e081800082d31aec00040638002006c03141678002006c0b741658002006c35a416180361bd40004159803645820abc01b0cf1052e00d81b6829316cc00041418f3a000209fc01b04ad04ee00d813e8273006c45c41378036219209ac01b1fcd04ce00d8b28826345ec000412d80364412095c1a9000104a68698000824f358c0004125a0ee0002091cfbd000104863578000823b006c188411b8ca2000208cc64f000104263218000820b190400041018c7e000207fc01b116d03f600d89fc81cf006c55240dd80362232069c01b0675034600d81ce8193164400040a18b2a0002033c01b05bd019632a80008067006c4cf4011806600446a4805980360a12019c0010022006404c8595006602d402c82c90142006c03286ab04c6208c10d849b0056019a050c1311935016600d82851a31010e0d185e9241500ce0088033044a00042cb801b050a07fc67e4033803600042ca8597002200cc021858d0e061da430286030bae1794497915d0681010e488890f0bae30f47be40338036026401981d900861b143638e190d1a39ac0508e808087076401981fb03b200cc0fc80010bae004430287690dd21dac04c800f0b2a193c0328dd3055a010c1c0828f093a1d8401884e909ce250a021c5d70c0a1da4374862d221e3d22008c0430032004400d809900b239dc064405980b204c472d8c8a8193089c069803304221f8a02cc13919890046000801b22d6019400c80991bb63e84402905703ca1ffc56d80110bd20fc42ca88b08087010c000916b03fd010e00c80590452343c67880c900560e2c02140c98002165404c864f0192482c16481311915016600c8059008d032603280c5916217a202cc0010b2a026432780650192016424e8093092622c202cc01b009e0e2c24d8201018a02bc0888aa100b1032609c8131199e396c64840c59bea08c202cc01b10ca36f40e7813118fd011e3fe80008087000403280990452343c678864f0b2a086c0f48093018645c200cc0010ffa006425283e516de127c24a8043189a04c47798c448087)) (q (ReplayFast.packedGroup 6 0x11c0068007035605bc0bd81350296059c0a08825037a129424f8493092a002c01e893b023e15fc31186650252052471d85e500a600140078e910245001600683130cb6002400f869f0792172c478823304fe13a4008800508de02f40388fa6800f000402381bd094a009c77a8782800702740008047001a034400582c50f063bd43968183004600643ac80030072218413e80dc8007027400c800b058a003406880010f06008c02381830e5a3bd40048013021e000c0038017035e005200cc09d00160b1400680d100021e0c0658046802b043c00380030eb217f400a81b1002f31241c38c4a802b264400d813b2129004e04e800b058a003406880010f06008c02381830e5a3bd415e816d0eb2004c07f84bb0171004e023800d01a200043c1818304fa04dc43780a708de01ec0d0400b8016004c0928001003e397c818849e8027027400f8109054646f416d400b8002007c084862505b6009c0de4009803e011c084829f0662040c098812105b6188c7d481730495000600f8047001a002c004806b0226044400086270926126c0188267006a0654094804b0026026c2fa8073012600bc0ab80d90119004e0a480190065000604e810b003e011c0068109093a3bd403c8013004e000400a800f02c6001c00b866703ea016435387ed13ae11bc478401780160054000800f0bc500560008013008e042424e807900120444089800d0b3a0054665838f080e292c03a4015813a011c77a810b003e00340848483000e009402f80e1057a00a473480168003027424e800d021205d40004013808e127477a80090222044c035800b0216007c006803b0042004c090812502d217940c582a10a1220bc203882b0b3a06fc57b81910b5e001c78280a301e2020c01b82751c8a1db43764013813a008401d80470212127403c8ef507020024088811300d6002c085800d06260af4162862906e2175428f8123001e058c0b5807d15ee001c047813d1e0a19bc0a686a7005a09d4009828108de186c5434013802642bc381874b0a7e28ea009c46f01f9002600680d1003e011c084801d002600548ce80f7041a002477a80590fd9004e00e80130af20034068801f008e0454711804f00821d94313803104ce009c01a87ed0252027c0258092803b15e400680d10016007c023801d022a388c02780410eca189c0188267004e00d4094804b01260064064809b00dd007600680d10016007c0238109002a0a8c8ce80f7041a002416d85471dea0c4c198814310621a9c494815a8017007c023810900560b6400e8031093a1d94010803b007e0e2c284808505b6055429c8331022203e400585bb023a199a01fc59d007e406201dc0470062042424e80210a8e02ec527401d813a00ac16c810b008e0034084801706260cc400e86230926126c8e18035025202ac2f2804b00763bc402182c7009a03cc41a8b4503fe02f40024043808e060c235801f001a03540388123001e05643f6865b001a25142ff8fa700aa1da201dc0470252012c006809305621cb40b78023007602f400791a300ae07fc2e582330086275c25d817d0eb1010e02d8218806b15fc0dd8087006702c46dd8092803b0274084802b002e0af416c810b003e011c0068629093a2dd42a38ef50246058c003801d025215fc73a8135005b08ac2fd81d0803b027402381090056005c15e801f16ea127431485470246058c77a8381021a14e41b9851f0eca0cc416c810b001a19bc2da85bd0cce07d47e6801d106a01643f687b6803b048c007803304ea048c007800d051a001c32d801d12da264401685ab00350076006828d08de01b400e8a8701ce16ac4674033801a0a3400f806d015100ae04e801f008e003408480b3034a0ce41338121206214242f580910939007e04e8047001a042416181310242051c13885750c2e37d4228801f0056126c01880d5002e048c0568e4b0bd2003c243402b813a042402382c30242051c6fa8125005601ac083857504e211440f581e7026200340de84a50266005c33281410b9605e421580348057027402382c30242051c30884a51dea003406882c90f05009e04e8109058a069400b4023830237f200fc09d058647c40904017801a005a00ec03911210066094845d0291005e0448124800b00148e88259000b011c006812b0212001401580270046005c2ce839d1da6017400b80050b3a0e7405884a500b20064056857f013a049472e822b033a05f200bc12b002e008c01380b1005600141db848301263abc42a882f021200640568a4f008900160828065000a0a840334005808e03240ff801d003e177c0578005048a011c18e8042800b007400f8059006619940118027002e14cc082801900561d744168629000a11fc1698f0902490016058851d01e20b4c21684351b660012019c049003f011c064802b002e0e940068033003d0126082806500ce007402380c90bbe0cc405680af01a6091421d401d8256085400b802b004620bc0568027003a047c932401d80920034241801d0256085401580b10046009c00b8533024e01243378105105e18a407180b1005600c421e80ab005d00760248023004e005c2998105005604ac41780470c5202b424d801d0995012609580170056008c41780270a66041400c80b1015a36cc049862909360414022c01d0f05010e06481ff0046) (ReplayFast.packedGroup 0 0x4ac0038141001a04d40018ee3104a0004031849e8007000c0048001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25704 : (runProg 6 (evenMask 217) (s25704,get4 s25704 0) p25704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h52 h56 h64 h76 h84 h86 h90 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25704 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4306 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5345 u90 90),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1900,Z6888,Z1900,Z1900⟩,(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4929 u22 22) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u22 22),Z5528,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2074,Z7199,Z2074,Z2074⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R (R Z5073 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R Z5796 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2435 127),(R Z7520 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3614⟩,⟨⟨(R Z704 u110 110),(R (R Z5216 u22 22) u86 86),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1712,Z6755,Z1712,Z1712⟩,Z2657,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5385 u90 90) u107 107),Z969,Z969⟩,⟨Z1937,Z6941,Z1937,Z1937⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z305 7),Z4958,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z5596,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7251 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3386⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5103 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u127 Z1583 127),Z5833,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2509 57),(R Z7590 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3666⟩,⟨⟨(R u71 Z745 71),(R (R Z5241 u22 22) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z6791 u52 52),Z1757,Z1757⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4054 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4530,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z5446,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z7043 u28 28),Z1977,Z1977⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),Z4994,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,(R Z5673 u107 107),Z1370,Z1370⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7400,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3470⟩,⟨⟨Z609,(R Z5140 u84 84),Z609,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6305,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z7705,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3757⟩,⟨⟨Z794,(R (R (R Z5277 u22 22) u86 86) u107 107),Z794,Z794⟩,⟨Z1819,Z6811,Z1819,Z1819⟩,Z2761,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4905 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5479 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z7132 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z363 71),Z5036,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5719 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7451 u28 28) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3524⟩,⟨⟨Z654,(R (R (R Z5194 u22 22) u86 86) u90 90),Z654,Z654⟩,⟨(R Z1658 u128 128),Z6734,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2629,(R (R Z7768 u28 28) u52 52),Z2629,Z2629⟩,Z3822⟩,⟨⟨(R u65 Z843 65),(R (R Z5299 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,(R Z6841 u28 28),Z1856,Z1856⟩,(R u126 Z2815 126),(R (R Z4228 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4322,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5356 u90 90),Z926,Z926⟩,⟨Z1911,Z6892,Z1911,Z1911⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z268 u22 22),(R (R Z4933 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5551 u107 107),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R Z2081 u120 120),Z7204,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3337⟩,⟨⟨Z436,(R (R Z5077 u84 84) u90 90),Z436,Z436⟩,⟨(R Z1499 u125 125),(R Z5802 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),Z7547,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3619⟩,⟨⟨(R u7 Z713 7),(R (R Z5223 u22 22) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R Z6762 u52 52),Z1735,Z1735⟩,Z2662,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R Z5398 u90 90),Z982,Z982⟩,⟨Z1956,(R Z6982 u28 28),Z1956,Z1956⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z318 71),Z4967,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1282 u90 90),(R Z5620 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2194 44),(R Z7256 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3425⟩,⟨⟨(R u12 Z548 12),(R Z5111 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u127 Z1588 127),Z5845,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2535 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u71 Z751 71),(R (R Z5250 u22 22) u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z6796 u28 28),Z1773,Z1773⟩,Z2735,Z4064⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4592 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z5450,Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z7074,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z335 7),Z5000,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z5678 u107 107),Z1375,Z1375⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z7409 u52 52),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3498⟩,⟨⟨Z626,(R (R Z5159 u84 84) u107 107),Z626,Z626⟩,⟨Z1633,(R Z6495 u28 28),Z1633,Z1633⟩,⟨Z2590,(R Z7725 u52 52),Z2590,Z2590⟩,Z3775⟩,⟨⟨Z804,(R (R (R Z5281 u22 22) u86 86) u107 107),Z804,Z804⟩,⟨Z1825,(R Z6816 u52 52),Z1825,Z1825⟩,(R Z2769 u125 125),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4910 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1167 71),Z5488,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z7165 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5058 u22 22) u84 84) u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5726,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z7480,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3564⟩,⟨⟨(R Z678 u30 30),(R (R (R (R Z5199 u22 22) u86 86) u90 90) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z7824,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨(R u65 Z851 65),(R Z5315 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),Z6856,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2851 u63 63),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4336 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5365 u90 90),Z943,Z943⟩,⟨Z1921,Z6896,Z1921,Z1921⟩,(R u57 Z2942 57)⟩,⟨⟨Z288,(R Z4941 u90 90),Z288,Z288⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7222,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3372⟩,⟨⟨(R u106 Z473 106),(R (R Z5083 u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5809 u107 107),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u44 Z2472 44),(R Z7568 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3635⟩,⟨⟨(R u7 Z720 7),(R (R Z5228 u22 22) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6774,Z1744,Z1744⟩,Z2694,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4480 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5423,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1963,(R (R Z6999 u28 28) u52 52),Z1963,Z1963⟩,Z3018⟩,⟨⟨(R u71 Z322 71),Z4979,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5633,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2206,Z7284,Z2206,Z2206⟩,Z3441⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R Z5129 u84 84) u107 107),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u127 Z1592 127),Z6011,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2544 121),(R Z7625 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3725⟩,⟨⟨(R u12 Z771 12),(R (R Z5254 u22 22) u86 86),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1794,Z6800,Z1794,Z1794⟩,Z2743,Z4100⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4602 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5457,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z339 7),Z5008,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨Z2316,(R Z7421 u52 52),Z2316,Z2316⟩,Z3505⟩,⟨⟨Z635,(R Z5167 u84 84),Z635,Z635⟩,⟨Z1640,Z6635,Z1640,Z1640⟩,⟨Z2605,(R Z7742 u28 28),Z2605,Z2605⟩,Z3783⟩,⟨⟨Z808,(R (R Z5287 u22 22) u86 86),Z808,Z808⟩,⟨(R u44 Z1833 44),Z6831,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4200 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4915 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1174 71),Z5501,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2047 56),Z7179,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z386,(R (R (R Z5062 u22 22) u84 84) u86 86),Z386,Z386⟩,⟨(R Z1469 u30 30),Z5733,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2368 62),Z7496,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3570⟩,⟨⟨Z684,(R (R (R Z5203 u22 22) u86 86) u90 90),Z684,Z684⟩,⟨(R u65 Z1694 65),(R Z6746 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z3831⟩,⟨⟨Z859,(R Z5325 u90 90),Z859,Z859⟩,⟨(R Z1870 u108 108),Z6866,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 Z2865 127),(R Z4268 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R Z5371 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,Z6906,Z1925,Z1925⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z296 u86 86),(R Z4947 u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u57 Z1248 57),(R Z5589 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z7241,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨(R u12 Z503 12),(R Z5095 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1577 u63 63),Z5819,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7583,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),(R (R Z5236 u22 22) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1752 106),(R Z6783 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z2713 u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,Z5429,Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z7039,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z327 71),Z4985,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5655,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2248 44),(R Z7322 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3454⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R Z5133 u84 84),(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u127 Z1598 127),Z6151,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2551 121),(R Z7691 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3738⟩,⟨⟨(R u12 Z777 12),(R (R Z5261 u22 22) u86 86),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1815 u107 107),Z6807,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2749,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5474 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),Z7099,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z343 7),(R Z5024 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨Z2334,Z7439,Z2334,Z2334⟩,Z3515⟩,⟨⟨Z647,(R Z5173 u84 84),Z647,Z647⟩,⟨(R Z1654 u128 128),(R Z6729 u52 52),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2611 u122 122),(R Z7754 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),(R (R Z5293 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z6836,Z1848,Z1848⟩,(R u62 (R u56 Z2786 56) 62),(R (R (R Z4218 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4924 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1191 56),(R Z5523 u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2061,(R Z7192 u28 28),Z2061,Z2061⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5067 u22 22) u84 84) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1478,(R Z5790 u107 107),Z1478,Z1478⟩,⟨(R Z2425 u63 63),Z7515,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩,⟨⟨(R Z700 u110 110),(R (R Z5211 u22 22) u86 86),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),Z6751,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2649,Z3837⟩,⟨⟨(R Z885 u22 22),(R Z5338 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,(R Z2874 u120 120),(R (R Z4280 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4314,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5352 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1902,Z6889,Z1902,Z1902⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4930 u22 22) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5530,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z2077 u120 120),(R Z7200 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3328⟩,⟨⟨(R u65 Z428 65),(R (R Z5074 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R Z5797 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2437 127),(R Z7525 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3615⟩,⟨⟨Z705,(R (R Z5218 u22 22) u86 86),Z705,Z705⟩,⟨Z1718,Z6757,Z1718,Z1718⟩,Z2658,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4424,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5388 u90 90) u107 107),Z971,Z971⟩,⟨Z1945,(R Z6957 u52 52),Z1945,Z1945⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),Z4959,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5601,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7252 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5104 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1584,Z5838,Z1584,Z1584⟩,⟨(R u57 Z2512 57),(R Z7591 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u71 Z746 71),(R (R Z5245 u22 22) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1758 106),Z6792,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4056 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4546,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),Z5447,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1981 7),Z7044,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z332 71),Z4995,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1372,(R Z5674 u107 107),Z1372,Z1372⟩,⟨(R u44 Z2259 44),Z7405,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3472⟩,⟨⟨Z620,(R Z5141 u84 84),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6395 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z7707,Z2585,Z2585⟩,Z3759⟩,⟨⟨Z798,(R (R (R Z5278 u22 22) u86 86) u107 107),Z798,Z798⟩,⟨(R u44 Z1820 44),Z6812,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2764,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1161 71),Z5481,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z7135 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),Z5038,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5720 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7463,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3546⟩,⟨⟨Z656,(R (R (R Z5195 u22 22) u86 86) u90 90),Z656,Z656⟩,⟨Z1659,Z6735,Z1659,Z1659⟩,⟨Z2632,Z7798,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z5301 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z6843 u28 28),Z1857,Z1857⟩,(R (R Z2821 u86 86) u120 120),(R (R Z4230 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4324,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R Z5357 u90 90),Z938,Z938⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,(R u57 Z2939 57)⟩,⟨⟨Z269,(R (R Z4935 u22 22) u86 86),Z269,Z269⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5552 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z7210,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3351⟩,⟨⟨Z440,(R (R (R Z5079 u84 84) u90 90) u107 107),Z440,Z440⟩,⟨(R u126 Z1530 126),(R Z5803 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z7550 u52 52),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u7 Z714 7),(R (R Z5224 u22 22) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1740 106),Z6763,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2663,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4450,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5399 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1957,(R Z6993 u28 28),Z1957,Z1957⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4968,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5623 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2196 44),Z7267,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3427⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R Z5115 u84 84),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u127 Z1589 127),Z5848,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2538 121),(R Z7596 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨Z758,(R (R Z5251 u22 22) u86 86),Z758,Z758⟩,⟨Z1787,Z6797,Z1787,Z1787⟩,Z2738,Z4068⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4594 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z5452,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z7075,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071⟩,⟨⟨(R u7 Z336 7),(R Z5003 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,Z5680,Z1376,Z1376⟩,⟨(R u44 (R Z2263 u42 42) 44),Z7412,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,Z3500⟩,⟨⟨Z628,(R (R Z5160 u84 84) u107 107),Z628,Z628⟩,⟨Z1635,(R Z6549 u28 28),Z1635,Z1635⟩,⟨Z2598,(R Z7735 u28 28),Z2598,Z2598⟩,Z3776⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5283 u22 22) u86 86) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u44 Z1827 44),Z6818,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2770 u125 125),(R (R (R Z4190 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4912 u84 84) u107 107),Z164,Z164⟩,⟨(R u71 Z1169 71),Z5492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z7173,Z2030,Z2030⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5059 u22 22) u84 84) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,Z5727,Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R Z7491 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3566⟩,⟨⟨Z679,(R (R (R Z5200 u22 22) u86 86) u90 90),Z679,Z679⟩,⟨(R u1 Z1675 1),Z6739,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R Z7825 u52 52),Z2640,Z2640⟩,Z3828⟩,⟨⟨(R u65 Z853 65),(R Z5316 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1867,Z6858,Z1867,Z1867⟩,(R u127 Z2862 127),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R Z5366 u90 90),Z954,Z954⟩,⟨Z1922,Z6898,Z1922,Z1922⟩,(R u57 Z2944 57)⟩,⟨⟨Z291,(R (R Z4943 u90 90) u107 107),Z291,Z291⟩,⟨(R u57 Z1242 57),Z5567,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7224,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3373⟩,⟨⟨(R u106 Z484 106),(R (R Z5086 u84 84) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,(R Z5812 u107 107),Z1553,Z1553⟩,⟨(R Z2478 u64 64),(R Z7578 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R (R Z5229 u22 22) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1746 106),Z6779,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2695,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4486,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5424,Z1023,Z1023⟩,⟨Z1966,Z7017,Z1966,Z1966⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z324 71),Z4980,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5634,Z1341,Z1341⟩,⟨Z2207,Z7293,Z2207,Z2207⟩,Z3443⟩,⟨⟨(R u12 Z557 12),(R Z5130 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1594 127),Z6029,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨Z773,(R (R Z5256 u22 22) u86 86),Z773,Z773⟩,⟨Z1797,Z6801,Z1797,Z1797⟩,Z2744,Z4104⟩⟩,⟨⟨⟨Z88,(R Z4614 u107 107),Z88,Z88⟩,⟨(R u7 Z1139 7),Z5458,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z7090,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),Z5010,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,Z5687,Z1389,Z1389⟩,⟨Z2318,(R Z7434 u28 28),Z2318,Z2318⟩,Z3506⟩,⟨⟨Z641,(R Z5168 u84 84),Z641,Z641⟩,⟨Z1643,Z6713,Z1643,Z1643⟩,⟨(R Z2607 u122 122),(R Z7743 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3784⟩,⟨⟨(R Z809 u76 76),(R (R Z5288 u22 22) u86 86),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u44 Z1836 44),Z6832,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u62 Z2777 62),(R (R Z4205 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4921 u22 22) u86 86) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5504,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z7188,Z2052,Z2052⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z387,(R (R (R (R Z5064 u22 22) u84 84) u86 86) u107 107),Z387,Z387⟩,⟨(R Z1470 u30 30),Z5734,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z7498,Z2401,Z2401⟩,Z3572⟩,⟨⟨Z689,(R (R (R Z5204 u22 22) u86 86) u90 90),Z689,Z689⟩,⟨(R u65 Z1695 65),Z6748,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3832⟩,⟨⟨Z864,(R Z5328 u90 90),Z864,Z864⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,(R u127 Z2866 127),(R (R Z4277 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z5382 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R Z6907 u28 28),Z1928,Z1928⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z297 u86 86),Z4954,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u57 Z1250 57),Z5590,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2171 106),Z7243,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3382⟩,⟨⟨Z519,(R Z5096 u84 84),Z519,Z519⟩,⟨Z1580,Z5821,Z1580,Z1580⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7586 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5238 u22 22) u86 86) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1753 106),Z6784,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2714 u84 84) u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,Z5431,Z1060,Z1060⟩,⟨(R Z1974 u110 110),Z7040,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z328 71),Z4987,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),Z5656,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7341 u52 52),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3456⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z5134 u84 84),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨Z1600,Z6175,Z1600,Z1600⟩,⟨Z2556,(R Z7692 u28 28),Z2556,Z2556⟩,Z3739⟩,⟨⟨Z782,(R (R Z5262 u22 22) u86 86),Z782,Z782⟩,⟨(R Z1816 u107 107),(R Z6808 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2751,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4714,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5475 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z7102,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z5027 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,Z5703,Z1393,Z1393⟩,⟨Z2336,(R Z7442 u52 52),Z2336,Z2336⟩,Z3519⟩,⟨⟨Z649,(R Z5176 u84 84),Z649,Z649⟩,⟨(R Z1655 u128 128),Z6731,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2612 u122 122),(R (R Z7757 u28 28) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3803⟩,⟨⟨(R u1 Z817 1),(R (R Z5294 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,(R Z6837 u52 52),Z1850,Z1850⟩,(R u62 Z2789 62),(R (R (R Z4220 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4925 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,Z5524,Z1199,Z1199⟩,⟨Z2067,Z7193,Z2067,Z2067⟩,Z3318⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5068 u22 22) u84 84) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z5791 u107 107),Z1485,Z1485⟩,⟨(R Z2427 u63 63),Z7516,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3593⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5213 u22 22) u86 86) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1703 65),Z6752,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3854⟩,⟨⟨(R Z887 u22 22),(R Z5340 u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1894,Z6885,Z1894,Z1894⟩,(R u56 Z2888 56),(R Z4284 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4316,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5354 u90 90) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1903,Z6890,Z1903,Z1903⟩,(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4931 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z5534,(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨(R Z2079 u120 120),Z7201,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R (R Z5075 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R Z5798 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),(R (R Z7529 u28 28) u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3616⟩,⟨⟨(R u7 Z707 7),(R (R Z5220 u22 22) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z6759,Z1724,Z1724⟩,Z2660,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4434 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R Z5390 u90 90),Z973,Z973⟩,⟨Z1951,(R Z6961 u28 28),Z1951,Z1951⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),Z4960,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),Z5602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7254 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3390⟩,⟨⟨(R Z545 u107 107),(R Z5108 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1585,Z5841,Z1585,Z1585⟩,⟨(R u57 Z2515 57),(R Z7592 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩,⟨⟨(R u71 Z748 71),(R (R Z5247 u22 22) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,Z6793,Z1761,Z1761⟩,Z2719,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u86 86),Z5448,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1984 7),Z7048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z333 71),Z4996,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1373,(R Z5675 u107 107),Z1373,Z1373⟩,⟨(R u44 (R u12 Z2260 12) 44),Z7406,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3488⟩,⟨⟨Z621,(R Z5142 u84 84),Z621,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6443 u52 52),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2586 u52 52),Z7713,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3762⟩,⟨⟨Z799,(R (R (R Z5279 u22 22) u86 86) u107 107),Z799,Z799⟩,⟨Z1822,Z6813,Z1822,Z1822⟩,(R Z2766 u125 125),(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4908 u84 84),Z141,Z141⟩,⟨(R u71 Z1163 71),Z5484,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z7147,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5721 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z7469,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩,⟨⟨Z663,(R (R (R Z5196 u22 22) u86 86) u90 90),Z663,Z663⟩,⟨(R u1 Z1663 1),Z6736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,(R Z7801 u52 52),Z2633,Z2633⟩,Z3824⟩,⟨⟨(R u65 Z847 65),(R (R Z5305 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,(R (R Z6846 u28 28) u52 52),Z1860,Z1860⟩,Z2825,(R (R Z4246 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4333 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5361 u90 90),Z940,Z940⟩,⟨Z1919,Z6894,Z1919,Z1919⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z270 u22 22),(R Z4939 u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5554 u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2083,Z7216,Z2083,Z2083⟩,Z3352⟩,⟨⟨Z446,(R (R Z5080 u84 84) u90 90),Z446,Z446⟩,⟨(R u126 Z1536 126),(R Z5805 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2459 44),Z7558,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3632⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5226 u22 22) u86 86) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z6766,Z1741,Z1741⟩,Z2664,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5401 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1960,(R Z6995 u28 28),Z1960,Z1960⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z320 71),Z4971,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5625,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2198 44),Z7273,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3430⟩,⟨⟨(R u12 Z551 12),(R Z5120 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1590,Z5963,Z1590,Z1590⟩,⟨(R u121 Z2541 121),Z7605,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u12 Z764 12),(R (R Z5252 u22 22) u86 86),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1788,Z6798,Z1788,Z1788⟩,Z2740,Z4076⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4598 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5455 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z7077,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z337 7),Z5005,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5681,Z1377,Z1377⟩,⟨Z2295,(R Z7413 u28 28),Z2295,Z2295⟩,Z3501⟩,⟨⟨Z629,(R (R Z5163 u84 84) u107 107),Z629,Z629⟩,⟨Z1637,(R (R Z6563 u28 28) u52 52),Z1637,Z1637⟩,⟨Z2599,(R (R Z7739 u28 28) u52 52),Z2599,Z2599⟩,Z3778⟩,⟨⟨(R Z806 u76 76),(R (R Z5285 u22 22) u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u44 Z1829 44),(R Z6829 u28 28),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2771 u125 125),(R (R (R Z4192 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4913 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2042 56),Z7175,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5060 u22 22) u84 84) u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,Z5730,Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z7494,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3568⟩,⟨⟨Z680,(R (R (R Z5201 u22 22) u86 86) u90 90),Z680,Z680⟩,⟨(R u65 Z1689 65),Z6741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2642,(R Z7848 u52 52),Z2642,Z2642⟩,Z3829⟩,⟨⟨(R u65 Z854 65),(R (R Z5318 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z6863,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2863,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5367 u90 90),Z958,Z958⟩,⟨Z1923,(R Z6899 u52 52),Z1923,Z1923⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z294 u86 86),(R Z4944 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u57 Z1244 57),Z5573,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7238 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3375⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5090 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,Z5817,Z1554,Z1554⟩,⟨Z2489,Z7581,Z2489,Z2489⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R (R Z5233 u22 22) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1749 106),Z6780,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2700,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4490,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),Z5425,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1969,Z7037,Z1969,Z1969⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z325 71),Z4983,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,Z5636,Z1358,Z1358⟩,⟨Z2215,Z7298,Z2215,Z2215⟩,Z3445⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z5131 u84 84),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u127 Z1595 127),Z6031,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),(R Z7689 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨Z774,(R (R (R Z5259 u22 22) u86 86) u107 107),Z774,Z774⟩,⟨(R Z1813 u107 107),Z6803,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2746,(R (R (R Z4122 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4642,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z7096,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z5021 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,Z5689,Z1390,Z1390⟩,⟨Z2320,Z7436,Z2320,Z2320⟩,Z3509⟩,⟨⟨Z644,(R Z5170 u84 84),Z644,Z644⟩,⟨Z1644,Z6716,Z1644,Z1644⟩,⟨(R Z2608 u122 122),(R (R Z7746 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3787⟩,⟨⟨(R Z810 u76 76),(R (R Z5290 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1845,Z6833,Z1845,Z1845⟩,(R u62 Z2780 62),(R (R Z4206 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4922 u22 22) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1182,Z5509,Z1182,Z1182⟩,⟨Z2057,Z7189,Z2057,Z2057⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5065 u22 22) u84 84) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),Z5736,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,(R Z7499 u52 52),Z2402,Z2402⟩,Z3574⟩,⟨⟨Z690,(R (R (R Z5206 u22 22) u86 86) u90 90),Z690,Z690⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3833⟩,⟨⟨Z878,(R Z5332 u90 90),Z878,Z878⟩,⟨Z1879,Z6875,Z1879,Z1879⟩,(R u127 Z2868 127),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4388 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z5383 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1929,Z6912,Z1929,Z1929⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z298 u86 86),Z4955,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u57 Z1251 57),Z5591,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7245,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R Z540 u76 76),(R Z5097 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1581,Z5824,Z1581,Z1581⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7588 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3651⟩,⟨⟨(R u71 Z740 71),(R (R Z5239 u22 22) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1755 106),Z6786,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2715 u84 84) u120 120),Z3967⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R Z5434 u107 107),Z1064,Z1064⟩,⟨(R Z1975 u110 110),Z7041,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z329 71),Z4991,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R u44 Z2250 44),(R (R Z7360 u28 28) u52 52),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3458⟩,⟨⟨Z599,(R Z5136 u84 84),Z599,Z599⟩,⟨Z1606,(R Z6195 u28 28),Z1606,Z1606⟩,⟨Z2560,(R (R Z7695 u28 28) u52 52),Z2560,Z2560⟩,Z3754⟩,⟨⟨Z787,(R (R Z5264 u22 22) u86 86),Z787,Z787⟩,⟨(R Z1817 u107 107),Z6809,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2757,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5476 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z7118 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z361 71),Z5030,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5717 u107 107),Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7447 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z651,(R Z5179 u84 84),Z651,Z651⟩,⟨(R Z1656 u128 128),Z6732,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2613,(R (R Z7761 u28 28) u52 52),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u1 Z823 1),(R (R Z5296 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z6838,Z1851,Z1851⟩,(R u126 Z2803 126),(R (R Z4224 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4926 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1200 56),Z5525,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2069,Z7195,Z2069,Z2069⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5069 u22 22) u84 84) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R Z5792 u107 107),Z1487,Z1487⟩,⟨Z2429,Z7517,Z2429,Z2429⟩,Z3610⟩,⟨⟨(R Z702 u110 110),(R (R Z5214 u22 22) u86 86),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1704 65),Z6753,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2652,Z3858⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5341 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1895,Z6886,Z1895,Z1895⟩,(R u56 Z2894 56),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4318,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5355 u90 90),Z917,Z917⟩,⟨Z1905,(R Z6891 u28 28),Z1905,Z1905⟩,(R u57 Z2936 57)⟩,⟨⟨Z247,(R (R Z4932 u22 22) u86 86),Z247,Z247⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5536,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨(R Z2080 u120 120),Z7202,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3335⟩,⟨⟨(R u65 Z431 65),(R (R Z5076 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R Z5800 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),Z7539,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3617⟩,⟨⟨(R u7 Z710 7),(R (R Z5222 u22 22) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u42 42),Z6761,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2661,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4438,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z5397 u90 90),Z976,Z976⟩,⟨Z1953,(R Z6969 u52 52),Z1953,Z1953⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z317 7),Z4964,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1280 121),(R Z5618 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2191 44),(R (R Z7255 u28 28) u52 52),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3424⟩,⟨⟨(R u12 Z547 12),(R Z5109 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u127 Z1586 127),Z5843,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2518 57),(R Z7594 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5249 u22 22) u86 86) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z6795,Z1771,Z1771⟩,Z2729,Z4062⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4589 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),Z5449,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1986 7),Z7055,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z334,Z4998,Z334,Z334⟩,⟨Z1374,(R Z5676 u107 107),Z1374,Z1374⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7408,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3489⟩,⟨⟨Z625,(R (R Z5158 u84 84) u107 107),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6493 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z7724,Z2589,Z2589⟩,Z3763⟩,⟨⟨Z800,(R (R (R Z5280 u22 22) u86 86) u107 107),Z800,Z800⟩,⟨(R u44 Z1823 44),Z6815,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2767 u125 125),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4909 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1165 71),Z5486,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z7153,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5057 u22 22) u84 84) u86 86) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5723 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2351 62),Z7474,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3563⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5197 u22 22) u86 86) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1666 1),Z6737,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),(R Z7810 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨(R u65 Z849 65),(R (R Z5308 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,Z6851,Z1863,Z1863⟩,(R u56 Z2826 56),(R (R Z4248 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R Z5364 u90 90) u107 107),Z942,Z942⟩,⟨Z1920,Z6895,Z1920,Z1920⟩,(R u57 Z2941 57)⟩,⟨⟨Z284,(R Z4940 u90 90),Z284,Z284⟩,⟨Z1235,(R Z5557 u107 107),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z7217 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u12 Z452 12),(R (R Z5082 u84 84) u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1542 126),(R Z5807 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2461 44),(R Z7559 u52 52),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3633⟩,⟨⟨(R u7 Z719 7),(R (R Z5227 u22 22) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1743 106),Z6768,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2665,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4478 u107 107),Z35,Z35⟩,⟨(R (R Z995 u28 28) u52 52),Z5419,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1962,(R Z6996 u28 28),Z1962,Z1962⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z321 71),Z4973,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),Z5632,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2200,Z7278,Z2200,Z2200⟩,Z3437⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R Z5121 u84 84),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1591,Z5985,Z1591,Z1591⟩,⟨(R u121 Z2542 121),Z7613,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩,⟨⟨(R u12 Z770 12),(R (R Z5253 u22 22) u86 86),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1790,Z6799,Z1790,Z1790⟩,Z2741,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4600 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z5456,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z7082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3106⟩,⟨⟨(R u7 Z338 7),Z5006,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z5683,Z1378,Z1378⟩,⟨Z2310,Z7418,Z2310,Z2310⟩,Z3503⟩,⟨⟨Z631,(R Z5165 u84 84),Z631,Z631⟩,⟨Z1638,(R Z6595 u52 52),Z1638,Z1638⟩,⟨Z2602,(R Z7741 u28 28),Z2602,Z2602⟩,Z3780⟩,⟨⟨(R Z807 u76 76),(R (R Z5286 u22 22) u86 86),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1831,Z6830,Z1831,Z1831⟩,Z2772,(R (R Z4196 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4914 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1172 71),Z5497,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2044 56),(R Z7178 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5061 u22 22) u84 84) u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,Z5732,Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z7495,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3569⟩,⟨⟨Z683,(R (R (R Z5202 u22 22) u86 86) u90 90),Z683,Z683⟩,⟨(R u65 Z1692 65),Z6743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2643,Z3830⟩,⟨⟨(R u65 Z856 65),(R Z5320 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),Z6864,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2864,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5368 u90 90),Z961,Z961⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,(R u57 Z2946 57)⟩,⟨⟨Z295,(R Z4945 u90 90),Z295,Z295⟩,⟨(R u57 Z1245 57),Z5587,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z7240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376⟩,⟨⟨Z493,(R (R Z5093 u84 84) u107 107),Z493,Z493⟩,⟨Z1559,Z5818,Z1559,Z1559⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7582,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3645⟩,⟨⟨(R u71 Z733 71),(R (R Z5235 u22 22) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,Z6782,Z1750,Z1750⟩,Z2706,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),Z5427,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1971 u110 110),Z7038,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),Z4984,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z5654 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2247 44),Z7302,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3446⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z5132 u84 84),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u127 Z1597 127),Z6149,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2550 121),(R Z7690 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩,⟨⟨(R u12 Z775 12),(R (R Z5260 u22 22) u86 86),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1814,(R Z6804 u52 52),Z1814,Z1814⟩,Z2748,(R (R (R Z4124 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5473 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u7 Z342 7),(R Z5023 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,Z5691,Z1391,Z1391⟩,⟨Z2332,Z7437,Z2332,Z2332⟩,Z3512⟩,⟨⟨Z646,(R Z5172 u84 84),Z646,Z646⟩,⟨Z1649,Z6718,Z1649,Z1649⟩,⟨(R Z2610 u122 122),(R (R Z7752 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3789⟩,⟨⟨Z811,(R (R Z5292 u22 22) u86 86),Z811,Z811⟩,⟨Z1847,Z6834,Z1847,Z1847⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4208 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4923 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,Z5521,Z1187,Z1187⟩,⟨Z2058,Z7191,Z2058,Z2058⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5066 u22 22) u84 84) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,Z5739,Z1475,Z1475⟩,⟨Z2423,(R Z7512 u28 28),Z2423,Z2423⟩,Z3589⟩,⟨⟨Z695,(R (R Z5210 u22 22) u86 86),Z695,Z695⟩,⟨(R u65 Z1700 65),Z6750,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2647,Z3835⟩,⟨⟨Z879,(R Z5333 u90 90),Z879,Z879⟩,⟨Z1885,(R Z6876 u52 52),Z1885,Z1885⟩,(R u127 Z2869 127),(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5384 u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1931,Z6935,Z1931,Z1931⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z304 7),(R Z4957 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1274 121),Z5592,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7250 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5100 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1582,Z5830,Z1582,Z1582⟩,⟨Z2507,(R Z7589 u28 28),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u71 Z742 71),(R (R Z5240 u22 22) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1756 106),Z6788,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2716 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4520 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z5445 u107 107),Z1067,Z1067⟩,⟨(R Z1976 u110 110),Z7042,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z330 71),(R Z4993 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,(R Z5672 u107 107),Z1369,Z1369⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7398,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3469⟩,⟨⟨Z603,(R (R Z5139 u84 84) u107 107),Z603,Z603⟩,⟨Z1614,(R Z6227 u52 52),Z1614,Z1614⟩,⟨(R Z2581 u52 52),(R Z7696 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3756⟩,⟨⟨Z788,(R (R Z5266 u22 22) u86 86),Z788,Z788⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,Z2758,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4904 u22 22) u84 84) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5477 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z7123,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z362 71),Z5034,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5718 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7448 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3522⟩,⟨⟨Z652,(R (R (R Z5193 u22 22) u86 86) u90 90),Z652,Z652⟩,⟨(R Z1657 u128 128),Z6733,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2626,(R (R Z7766 u28 28) u52 52),Z2626,Z2626⟩,Z3806⟩,⟨⟨(R u65 Z840 65),(R (R Z5298 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,(R Z6840 u28 28),Z1854,Z1854⟩,(R u126 Z2806 126),(R (R Z4226 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4928 u22 22) u86 86) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 Z1202 56),Z5526,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2071,Z7197,Z2071,Z2071⟩,Z3321⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5071 u22 22) u84 84) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z5794 u107 107),Z1490,Z1490⟩,⟨(R u127 Z2430 127),Z7519,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3613⟩,⟨⟨(R Z703 u110 110),(R (R Z5215 u22 22) u86 86),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1706,(R Z6754 u28 28),Z1706,Z1706⟩,Z2656,Z3859⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5344 u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1897,Z6887,Z1897,Z1897⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z4296 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25704 ok25704)
