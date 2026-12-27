import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s37808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 7969930279830390702118) (lf 90117)) (node (lf 368677) (lf 10470015004) (lf 368677) (lf 368677)) (node (lf 128107668971721) (lf 9150593983432754987092) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076801067) (lf 1130514570432561222) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 10537246853) (lf 3441023) (lf 10537246853) (lf 10537246853)) (node (lf 11068532857727317475340) (lf 125355869110316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 972878683977744396) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 12483387450) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 1053967664244621366) (lf 16644571321) (lf 16644571321)) (node (lf 1126020867820241098) (lf 1130488178931875862) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1941725) (lf 7674584207470803320854) (lf 1941725) (lf 1941725))) (node (node (lf 88521223348365) (lf 15033524320) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 1008911876090413120) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 7305703374689027883040) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1044936280431722544) (lf 1204359)) (node (lf 3691372583) (lf 8264979109117012951084) (lf 3691372583) (lf 3691372583)) (node (lf 1712331) (lf 1026940568519524438) (lf 1712331) (lf 1712331)) (node (lf 7315693613) (lf 1103509466550960216) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 981870489734168604) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 1035930175722176566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531274456747122708) (lf 16644030584) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 8523800631) (lf 7674539170375017906196) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458901) (lf 116557561380948) (lf 12416458901) (lf 12416458901)) (node (lf 9224227824150620029098) (lf 8486367067296275890234) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 1130491477735243802) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 891813891356016662) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 12885934144) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1130531060959739942) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506477) (lf 7305658340891777351716) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3539307) (lf 1071961177267748926) (lf 10000375941)) (node (lf 860197) (lf 109962706092076) (lf 860197) (lf 860197)) (node (lf 663631) (lf 1117021358502264918) (lf 663631) (lf 663631)) (node (lf 13503516619794991923246) (lf 7969660049559096819724) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 1035922481624170540) (lf 11879456909) (lf 11879456909)) (node (lf 4362477615) (lf 109956934729782) (lf 4362477615) (lf 4362477615)) (node (lf 1777753) (lf 1130500272888872972) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 7674593213570546450452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897477251082) (lf 123154631229526) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 1053944574500323386) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913288354633530064926) (lf 1103472079396962336) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3178765) (lf 7010483408616565243930) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919820304) (lf 85767678771228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 981894678385999944) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1130512369932877872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 1071957877390688292) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 3449251) (lf 8560181067388035842110) (lf 614411)) (node (lf 1053936882281627786) (lf 94566456410156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396644407632502259728) (lf 128657491050586) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007699) (lf 6272613637970259607564) (lf 1007699) (lf 1007699))) (node (node (lf 14161191059) (lf 123154631229494) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 128649974693942) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1130493676355878932) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056379) (lf 7969930269934786052116) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 1026940571136852058) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 128655343566906) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 1103475378200330276) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3227927) (lf 1044936278955327514) (lf 3227927) (lf 3227927))) (node (node (lf 8265006124671624773776) (lf 10469687324) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436416071) (lf 1117002667207360584) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 138002669437008) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 7969786164642314584102) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 828759099868315690) (lf 155659)) (node (lf 6778363941) (lf 94563771793452) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500754599946) (lf 125358553464916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288167125515646877738) (lf 1103509465343000646) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253969) (lf 9060401163) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 128654404042796) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 1035953267077333092) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7969885229540465754124) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 981890281211904064) (lf 47832447049751) (lf 47832447049751)) (node (lf 32439015923739) (lf 126452293746742) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 1130496975025029142) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523800639) (lf 7010510428015306260502) (lf 8523800639) (lf 8523800639))) (node (node (lf 8117414157133615939732) (lf 1053967666459263076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545760) (lf 8412724209487914467392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1603338648727339044) (lf 134702523793446) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227943) (lf 7305766425083811184672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7453376415266868084784) (lf 1335435)) (node (lf 11208507526) (lf 837764097147093036) (lf 11208507526) (lf 11208507526)) (node (lf 1663117) (lf 119855223881814) (lf 1663117) (lf 1663117)) (node (lf 15906726061) (lf 5534689831825006821388) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 1026906486276390940) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 102263037575222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368533) (lf 1130485979237498892) (lf 14564368533) (lf 14564368533)) (node (lf 16712130791) (lf 7010483405318030360596) (lf 16712130791) (lf 16712130791))) (node (node (lf 101165808402580) (lf 1053958870097805396) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953559227) (lf 864793391492759610) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 1044936278686892054) (lf 3326211) (lf 3326211))) (node (node (lf 10805829783) (lf 1032203) (lf 10805829783) (lf 10805829783)) (node (lf 1745091) (lf 8412670170690432434248) (lf 1745091) (lf 1745091)) (node (lf 131407277777123) (lf 138001058709546) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391797) (lf 7010528450110397169700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1220741) (lf 3309935) (lf 1044943977549987910) (lf 1220741)) (node (lf 58827026571307) (lf 8043735273822407524396) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 136347898544214) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 6124994649384040972300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14027202705) (lf 94567329153068) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 116554004594742) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 1103490769752735756) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 7674638249566820237332) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102814874558611) (lf 128649974693899) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705591) (lf 8486484160886587736122) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 1130500274231050272) (lf 6510288929) (lf 6510288929)) (node (lf 3293453) (lf 828752501724708890) (lf 3293453) (lf 3293453))) (node (node (lf 106113677910173) (lf 85770363125788) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736550504854519879) (lf 9150593976835685220424) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870067985174806694) (lf 1130517867491098672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277119) (lf 7969885242734605287460) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1663115) (lf 3187075) (lf 7969930297422576746566) (lf 1663115)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 14630764634) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 6272631652368769122316) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1105974) (lf 12013756563) (lf 12013756563)) (node (lf 169328146415636) (lf 1008926169741606966) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272265) (lf 1130496974890811412) (lf 15101272265) (lf 15101272265)) (node (lf 208915397443676) (lf 6125012669280108625942) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 18143888187405) (lf 14630871130) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 1116994970625966138) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 1130500274499485732) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 6272631663363885400096) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 119857237147676) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 14227783764) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 134705745166440) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457353) (lf 891813892429758502) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 936849888971980842) (lf 548899)) (node (lf 125355869642914) (lf 1035922479140749356) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698537163) (lf 1035944470984310868) (lf 14698537163) (lf 14698537163)) (node (lf 9224444023324234498250) (lf 1130522267282505802) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647215) (lf 85771235541020) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 11543756844) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 136354743648356) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 6124994653782087483412) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044239291965458) (lf 12886040640) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11585104749883086422042) (lf 16643981366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 1103490770423824406) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 828755799991205910) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 15435874315) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8486529200181396406336) (lf 1597507) (lf 1597507)) (node (lf 15369789605) (lf 1130512369261789222) (lf 15369789605) (lf 15369789605)) (node (lf 3457321) (lf 8560181050895361425440) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3424615) (lf 7969930285327948841008) (lf 1597603)) (node (lf 3288653861) (lf 8412580083304722071596) (lf 3288653861) (lf 3288653861)) (node (lf 1712269) (lf 123153758814294) (lf 1712269) (lf 1712269)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 10470121500) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1008911876090232886) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161192) (lf 6125057704176870785044) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118759605141654) (lf 14228217940) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953559197) (lf 954865381355978810) (lf 12953559197) (lf 12953559197)) (node (lf 8523620439) (lf 1130507970409906202) (lf 8523620439) (lf 8523620439)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 12819095703) (lf 12819095703)) (node (lf 1646725) (lf 954873080621727816) (lf 1646725) (lf 1646725)) (node (lf 131407277777063) (lf 1130517867088445482) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 7674638258362913259556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3424627) (lf 972891881070067792) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 9150593986731289870426) (lf 14027448523) (lf 14027448523)) (node (lf 16040935630) (lf 8559964867118130970636) (lf 16040935630) (lf 16040935630))) (node (node (lf 1812111379) (lf 116557292929078) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 1035944469373550646) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854496202495295672) (lf 1044936278552674324) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073868947) (lf 1138774) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 8412724206189379584058) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709890896033) (lf 1130512368859136032) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303))) (node (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 9150611991234194735176) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 1130531061630828592) (lf 7047274597) (lf 7047274597)) (node (lf 3408193) (lf 8560262117887677497380) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887580933094851559428) (lf 3416479) (lf 8560262142076933308496) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 8412724198492798189612) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027399313) (lf 125359358771296) (lf 14027399313) (lf 14027399313)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 5704491029) (lf 864793387331960843) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 1117012562409111606) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 138001058529300) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 6125039690877872898070) (lf 2056381) (lf 2056381))) (node (node (lf 10478164980977407000588) (lf 119855223881739) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389089) (lf 109964048269376) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1103490771363348516) (lf 15504023779) (lf 15504023779)) (node (lf 3326235) (lf 7969732118148251156512) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 8634103132980131954716) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 8412697198885266473044) (lf 14564270279) (lf 14564270279)) (node (lf 136355080093896) (lf 1130512370872401982) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260747) (lf 1044936279760633894) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 891813893100847152) (lf 1204357)) (node (lf 125355869642884) (lf 94566456148012) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772377291) (lf 136353669906516) (lf 15772377291) (lf 15772377291)) (node (lf 9224444022773874507946) (lf 1130522267685158992) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302673) (lf 954848891969896476) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 102260353220662) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531274456747122770) (lf 15436071014) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 13422362635) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276715) (lf 7822284280641524072506) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1103509462121775126) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 7674638250666331865110) (lf 3187075) (lf 3187075))) (node (node (lf 270367) (lf 126453166358630) (lf 270367) (lf 270367)) (node (lf 1728707) (lf 1035933475868033088) (lf 1728707) (lf 1728707)) (node (lf 61029942616135) (lf 1130517866820010022) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260715) (lf 6272640672762163413028) (lf 3260715) (lf 3260715)))) (node (node (node (lf 303109) (lf 3391851) (lf 909831590682116158) (lf 303109)) (node (lf 7046832167) (lf 7822320301741961707564) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472298791052) (lf 125352782102614) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826438324303) (lf 7010429357724455305228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 837764092583575563) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 12885426230) (lf 4228243495) (lf 4228243495)) (node (lf 5839052823) (lf 1130494775330652172) (lf 5839052823) (lf 5839052823)) (node (lf 141303956299993) (lf 8560027921910960783380) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 50029725442067) (lf 119852807929867) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 954865384040333370) (lf 35738356244535) (lf 35738356244535)) (node (lf 8523538511) (lf 1130517866014703642) (lf 8523538511) (lf 8523538511)) (node (lf 3211529) (lf 7969930271034297679894) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 1745029) (lf 109959619199048) (lf 1745029) (lf 1745029)) (node (lf 131407143526599) (lf 1130534359763107882) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522871) (lf 891813892295540772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1071975470918910040) (lf 1138699)) (node (lf 129204227498147) (lf 1026915279752052780) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1026940570264436826) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 6493947545257412608012) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 9328836662) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 116556688949302) (lf 483379) (lf 483379)) (node (lf 12691900407449987498068) (lf 1103466581033435156) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1007707) (lf 7674737328758622568468) (lf 1007707) (lf 1007707))) (node (node (lf 8043618171440365453450) (lf 9329164374) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12886466746) (lf 125356808634426) (lf 12886466746) (lf 12886466746)) (node (lf 141302345375905) (lf 1103509462792863776) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178773) (lf 7305703371390492999706) (lf 3178773) (lf 3178773))) (node (node (lf 123705863938193) (lf 8265042150715703230492) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278150) (lf 128656283091016) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500738633) (lf 138001461477438) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522881) (lf 7453250308979743342630) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 126458870415456) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 981886979388424203) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 1053965465221333046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107521051) (lf 1130517865612050452) (lf 6107521051) (lf 6107521051)) (node (lf 2105533) (lf 7674566193072293806102) (lf 2105533) (lf 2105533))) (node (node (lf 103914654638235) (lf 1053965467167572064) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 8265096213702441074752) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 1130517866685792292) (lf 15504007363) (lf 15504007363)) (node (lf 3473693) (lf 7305658338692754096160) (lf 3473693) (lf 3473693))) (node (node (lf 12013887651) (lf 1035913684658733084) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906183) (lf 981901275455766612) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030211084363) (lf 1130522266477199422) (lf 61030211084363) (lf 61030211084363)) (node (lf 3244369) (lf 8560145025396877279270) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 8560262118987189125158) (lf 155653)) (node (lf 6778363941) (lf 837764092583657516) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045382) (lf 1008922873220038740) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030076604459) (lf 1103496271203270726) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786243596) (lf 9150611975841031946284) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 15033417824) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 1044936278015803404) (lf 2056371) (lf 2056371))) (node (node (lf 954848892909928580) (lf 102263910547514) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 15301640246) (lf 1531963) (lf 1531963)) (node (lf 1126020867820241050) (lf 1130491477466808342) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1941693) (lf 8560027923010472411158) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 1117015861950873696) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197630113) (lf 12885606464) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930162520101) (lf 1130496976098770982) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244321) (lf 891813892027105312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1071957878195994672) (lf 1335431)) (node (lf 6912663591) (lf 8412553061706957799468) (lf 6912663591) (lf 6912663591)) (node (lf 15906513099) (lf 1053962166686400598) (lf 15906513099) (lf 15906513099)) (node (lf 1639370194860933164) (lf 1130534362850115672) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1695879) (lf 981870490002604060) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 1053944574500094006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564368595) (lf 134701181263908) (lf 14564368595) (lf 14564368595)) (node (lf 7986798679) (lf 8559982885914686996500) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942549) (lf 1008922873824018516) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029082) (lf 8633941019886220738618) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843421) (lf 1103472078994309146) (lf 1843421) (lf 1843421)) (node (lf 3260675) (lf 909828289865531414) (lf 3260675) (lf 3260675))) (node (node (lf 253975) (lf 16643981323) (lf 253975) (lf 253975)) (node (lf 1646787) (lf 1116998269160849472) (lf 1646787) (lf 1646787)) (node (lf 108203214782563847118798918) (lf 1130534359494672422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 7969741127546529169444) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 909835988728627270) (lf 11074117765)) (node (lf 860209) (lf 9150485875051465343020) (lf 860209) (lf 860209)) (node (lf 7449747535) (lf 128651317035094) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 8559955859918876213260) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14026940557) (lf 1053936880133685292) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 1008916274136809526) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348821) (lf 134702523580428) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185273) (lf 8560036929110215540756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897410068490) (lf 125353654517846) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 12482953274) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225552) (lf 1008892084880850972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687883331) (lf 8412724213885960978504) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 1103492971191943216) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 7305766427282834440228) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155211) (lf 3473785) (lf 7969903271426765963326) (lf 1155211)) (node (lf 1053944578930204810) (lf 8265123224305089069100) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1513254010252492816) (lf 9150639022727563657306) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007667) (lf 828750301761896460) (lf 1007667) (lf 1007667))) (node (node (lf 10403111059) (lf 125351036895243) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 704566) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564368585) (lf 1103473178103300116) (lf 14564368585) (lf 14564368585)) (node (lf 1007725) (lf 8560226080294565445652) (lf 1007725) (lf 1007725))) (node (node (lf 15944730714125) (lf 1053962166686400523) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 1053944575842664506) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214162190496) (lf 1130496975964553252) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277079) (lf 7969849208440028119066) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 1116978477548617756) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 981901273039814740) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 134704671424600) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260743) (lf 8560081975002093977638) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 7305703380186586021930) (lf 286731)) (node (lf 125905692565667) (lf 981879282806997036) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175328513094792527882) (lf 9150611997831264501844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176132714901618730) (lf 1130531063107223622) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385041) (lf 1105931) (lf 385041) (lf 385041)) (node (lf 103915460059301) (lf 9150638997438796218412) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 128658162139236) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 8560181039900245147660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1252030385236402194) (lf 1008911876090232843) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11585104751532957909034) (lf 15704342582) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 1130500273559961622) (lf 1810525) (lf 1810525)) (node (lf 8523735103) (lf 7305658333195195957270) (lf 8523735103) (lf 8523735103))) (node (node (lf 8117414157133615939724) (lf 15301640203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595480224) (lf 123158187999296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1603340847750594596) (lf 138001058676774) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260711) (lf 7674701306558673305632) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3506533) (lf 7674737344151785357360) (lf 1597579)) (node (lf 126455045701766) (lf 7822284272944942678060) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906463885) (lf 1026943867054456918) (lf 15906463885) (lf 15906463885)) (node (lf 1941733) (lf 5682263784414951669772) (lf 1941733) (lf 1941733))) (node (node (lf 139277) (lf 1053928084040663068) (lf 139277) (lf 139277)) (node (lf 3288719403) (lf 900825483422728246) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406036) (lf 1103466580496564236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16645021926) (lf 7305631310497920057364) (lf 16645021926) (lf 16645021926))) (node (node (lf 118757994446996) (lf 1053958870366240852) (lf 118757994446996) (lf 118757994446996)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 1810589) (lf 1130500273828397082) (lf 1810589) (lf 1810589)) (node (lf 3350935) (lf 7305766419586253045782) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1138814) (lf 12819112095) (lf 12819112095)) (node (lf 1876163) (lf 8634031099575349706824) (lf 1876163) (lf 1876163)) (node (lf 128108608643271) (lf 1130507971483648042) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424565) (lf 828759099465662500) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1351813) (lf 3482023) (lf 1071965575314260038) (lf 1351813)) (node (lf 58827831877675) (lf 8265096202707324796972) (lf 58827831877675) (lf 58827831877675)) (node (lf 647239) (lf 8412724223781565628506) (lf 647239) (lf 647239)) (node (lf 131407344877774) (lf 6493929530858903093260) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 936845490254913676) (lf 102258474139659) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105564995944592) (lf 981901273039798326) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769431) (lf 1130512367516958732) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 8560081965106489327636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407060603027) (lf 128652189450326) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705583) (lf 8634058113476532584506) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510223393) (lf 138001058627616) (lf 6510223393) (lf 6510223393)) (node (lf 3326221) (lf 6272640667264605274138) (lf 3326221) (lf 3326221))) (node (node (lf 123705863954589) (lf 7084387479601361141788) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511682) (lf 1008916276150272072) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 1103500667773452336) (lf 1908841) (lf 1908841)) (node (lf 3309887) (lf 8560181053094384680996) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1155085) (lf 3219847) (lf 8560226107782356140102) (lf 1155085)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 1117012562812010586) (lf 15101206735) (lf 15101206735)) (node (lf 13651140118577370775602) (lf 7010501415318493364236) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161240211) (lf 442379) (lf 14161240211) (lf 14161240211)) (node (lf 20669825044) (lf 1026940568519524406) (lf 20669825044) (lf 20669825044)) (node (lf 16711950553) (lf 1103478675661520916) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 828747003898052630) (lf 2105595) (lf 2105595))) (node (node (lf 10477894764999764770828) (lf 1117012563415990362) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691421881) (lf 7822320312737077985344) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 134702523777060) (lf 7181475939) (lf 7181475939)) (node (lf 3195163) (lf 6493992592248802672672) (lf 3195163) (lf 3195163))) (node (node (lf 11208532131) (lf 981870489130188828) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 1117009263874195540) (lf 7047159881) (lf 7047159881)) (node (lf 136355080093924) (lf 127555697860712) (lf 136355080093924) (lf 136355080093924)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9518817198302440800260) (lf 3391835) (lf 1044936280029069354) (lf 9518817198302440800260)) (node (lf 1026915284114751620) (lf 1053936877918666796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 128657088397396) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234498218) (lf 1130531063375659082) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 9961593105864873607178) (lf 837755296490422283) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 97318390243469) (lf 1116987274044571692) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 15301853284) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 6493929535256949604372) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 105561572507659) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559979) (lf 1032246) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 7305676347593705472022) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846491) (lf 15436177510) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 125357211287616) (lf 5033746499) (lf 5033746499)) (node (lf 15638241445) (lf 1103492970520854566) (lf 15638241445) (lf 15638241445)) (node (lf 3522857) (lf 7969930276531855818784) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 8560226095687728234544) (lf 7158066364012550996100)) (node (lf 319525) (lf 8633941012189639344172) (lf 319525) (lf 319525)) (node (lf 15906513037) (lf 1053967664244621398) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 270353) (lf 1116978478555529244) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 1026926274868150326) (lf 3154468903) (lf 3154468903)) (node (lf 5839151175) (lf 1103472078054785036) (lf 5839151175) (lf 5839151175)) (node (lf 206716307161176) (lf 6493992585651732906004) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118759605141652) (lf 1117009264881107028) (lf 118759605141652) (lf 118759605141652)) (node (lf 12684992669) (lf 8265096210403906191418) (lf 12684992669) (lf 12684992669)) (node (lf 8523620383) (lf 1103490770692259866) (lf 8523620383) (lf 8523620383)) (node (lf 3547567) (lf 7969885235038023893014) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187414) (lf 8043555121041219354652) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369674953) (lf 1026930672914841672) (lf 15369674953) (lf 15369674953)) (node (lf 135805324288199) (lf 1130522265135022122) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 7969786163542802956324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598021) (lf 3473779) (lf 1044949475108126800) (lf 598021)) (node (lf 90068884532267570048622602) (lf 954857687458938924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1008926171754922074) (lf 14027448519) (lf 14027448519)) (node (lf 16040902862) (lf 6051225687487578062860) (lf 16040902862) (lf 16040902862))) (node (node (lf 5570207763) (lf 116553870131211) (lf 5570207763) (lf 5570207763)) (node (lf 12886352016) (lf 1053958868151468086) (lf 12886352016) (lf 12886352016)) (node (lf 66526426865737) (lf 1103509461450686476) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056315) (lf 7305766418486741418004) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 136348502523990) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 8634085135074296856634) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345441489) (lf 1130514567882424352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687))) (node (node (lf 12953329821) (lf 837755301054070812) (lf 12953329821) (lf 12953329821)) (node (lf 927851487757353094) (lf 1026930674659786824) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500755017) (lf 1103512762401538096) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440961) (lf 6494019617145101828134) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 8486511174787770613804) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206673) (lf 9150612004428334268512) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 7305658327697637818380) (lf 2007251) (lf 2007251))) (node (node (lf 5704425477) (lf 864793392365174842) (lf 5704425477) (lf 5704425477)) (node (lf 65425170161703) (lf 119855223881782) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241869907) (lf 1130507970007253012) (lf 6241869907) (lf 6241869907)) (node (lf 2105589) (lf 6493974572352735019030) (lf 2105589) (lf 2105589))) (node (node (lf 10478164982626875768844) (lf 119856096591962) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197744825) (lf 900825487046672448) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772459235) (lf 1130512369127571492) (lf 15772459235) (lf 15772459235)) (node (lf 3375389) (lf 8560027928508030550048) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 8634058127770183745620) (lf 15638012103) (lf 15638012103)) (node (lf 136355080077512) (lf 1130514569895690302) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 909828291610361904) (lf 1335429)) (node (lf 1368103) (lf 7084387488397454164012) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 14228111444) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1103509466014089296) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 954848892238331932) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 981886979388424246) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429731860) (lf 136355146301546) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458903) (lf 13422911560) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276699) (lf 8043645209526441345082) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1130531059885998102) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 15704342539) (lf 2080595991) (lf 2080595991)) (node (lf 1859779) (lf 128655746220096) (lf 1859779) (lf 1859779)) (node (lf 61029942616103) (lf 1103500667102363686) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3441003) (lf 936853188446388286) (lf 1409392645)) (node (lf 860199) (lf 900814489246040108) (lf 860199) (lf 860199)) (node (lf 1695823) (lf 1053968763756265558) (lf 1695823) (lf 1695823)) (node (lf 69826438324271) (lf 7305577262904345001996) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436088337) (lf 954857684640038923) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1116998268757737526) (lf 7449468967) (lf 7449468967)) (node (lf 7986667543) (lf 1103475376589717516) (lf 7986667543) (lf 7986667543)) (node (lf 141303956299961) (lf 6494001592850987663380) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738724379) (lf 119856096297046) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244511) (lf 981886979388653626) (lf 35738356244511) (lf 35738356244511)) (node (lf 8523538463) (lf 1130522264061280282) (lf 8523538463) (lf 8523538463)) (node (lf 3227913) (lf 8560226081394077073430) (lf 3227913) (lf 3227913))) (node (node (lf 10625612834976808796176) (lf 837755296490635292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1876101) (lf 8265123239698251857992) (lf 1876101) (lf 1876101)) (node (lf 135805726941383) (lf 138001058758704) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359035) (lf 936849888569327652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3375481) (lf 1071984267011932264) (lf 106507)) (node (lf 129205167038635) (lf 1053936877918928940) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 8634112174264247173210) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 828747003226963980) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 119855827861558) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 119852807929910) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498056) (lf 1130488178797658132) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007675) (lf 7969885233938512265236) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539877081226) (lf 1008926172358901850) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105565935583390) (lf 9150611983537613340730) (lf 105565935583390) (lf 105565935583390)) (node (lf 1153045214430691536) (lf 1130534359092019232) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227925) (lf 855785094605422618) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 109961632350236) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 1053952272424058952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032805) (lf 138001998348358) (lf 8121032805) (lf 8121032805)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10537279629) (lf 3359103) (lf 10537279629) (lf 10537279629)) (node (lf 59926403915789) (lf 1008900882987483180) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 128657893703776) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7305703363693911605260) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 981886982677020730) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578646) (lf 15033172022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1103509461987557396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007277) (lf 8560009908611962896406) (lf 2007277) (lf 2007277))) (node (node (lf 86322065875085) (lf 1053965467436007520) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557105825) (lf 8412670166292385923136) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 1103500666968145956) (lf 15504007331) (lf 15504007331)) (node (lf 3490077) (lf 8560036935707285307424) (lf 3490077) (lf 3490077))) (node (node (lf 15235113123) (lf 128653330300956) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 8412724220483030745172) (lf 14564335817) (lf 14564335817)) (node (lf 61030211084331) (lf 1103509464806129726) (lf 61030211084331) (lf 61030211084331)) (node (lf 3260753) (lf 7674737338654227218470) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 8781623047872106397734) (lf 286725)) (node (lf 827429) (lf 864785690750533676) (lf 827429) (lf 827429)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 1130517868967493702) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11611119757) (lf 85770966892555) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292645) (lf 1026915281496997932) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 1117015861346893920) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 7305766414088694906892) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 125352782102582) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126020867820175514) (lf 1130493676490096662) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1810621) (lf 6494001593950499291158) (lf 1810621) (lf 1810621))) (node (node (lf 6936696433977169445004) (lf 123153758814219) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7121298999747529801888) (lf 119859653066816) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1603340847951945826) (lf 1103478676869480486) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3277089) (lf 936849888300892192) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3391845) (lf 7305766433879904206896) (lf 1597575)) (node (lf 56628540203047) (lf 8633913990591875072044) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415693) (lf 14630469718) (lf 14027415693) (lf 14027415693)) (node (lf 15906726117) (lf 1103512766159634536) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 1008892087498440732) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 12482723894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916693) (lf 1103463281961631756) (lf 14295916693) (lf 14295916693)) (node (lf 7986798647) (lf 6272613642368306118676) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 1008922874092453972) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150619963546) (lf 105565599039546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304989) (lf 1130493676758532122) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 936849887629803542) (lf 3285391) (lf 3285391))) (node (node (lf 516127) (lf 16644137080) (lf 516127) (lf 516127)) (node (lf 14295834819) (lf 954873077937373256) (lf 14295834819) (lf 14295834819)) (node (lf 108203214782563847118798886) (lf 1103478677137915946) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309873) (lf 8560036937906308562980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155205) (lf 3260783) (lf 936857586492899398) (lf 1155205)) (node (lf 1333122667527847972) (lf 900814491930394668) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5302214727) (lf 16643981398) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 8781316788803793485836) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 11543085067) (lf 11879587985) (lf 11879587985)) (node (lf 4362477585) (lf 13422362678) (lf 4362477585) (lf 4362477585)) (node (lf 48934106603593) (lf 138001058463756) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956054201) (lf 8781397857995132813332) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 102815008792731) (lf 126450683002891) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 102263037804602) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321697) (lf 1130494776672829472) (lf 6510321697) (lf 6510321697)) (node (lf 3244301) (lf 6272631660065350516762) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516209168) (lf 1026906483658768412) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027664488512367419458) (lf 8634085142770878251080) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9076843046387410583718) (lf 1130514568956166192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 8560145024297365651492) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1269899) (lf 3506553) (lf 7969930293024530235454) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8412697176895033917484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513262256791076880) (lf 1053962168028708954) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 811091) (lf 7010483400919983849484) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 125353654517814) (lf 12013723795) (lf 12013723795)) (node (lf 20669939748) (lf 136347495612470) (lf 20669939748) (lf 20669939748)) (node (lf 16711885013) (lf 1130494775867523092) (lf 16711885013) (lf 16711885013)) (node (lf 1007709) (lf 8781623037976501747732) (lf 1007709) (lf 1007709))) (node (node (lf 51129237069845) (lf 1053962168901124186) (lf 51129237069845) (lf 51129237069845)) (node (lf 175926223028272) (lf 136351925076026) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746396616225063072) (lf 1103478676735262756) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3293463) (lf 7674737332057157451802) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 85770363387932) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1008922871206690900) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 118759604838488) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 8781442903887011250214) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 855785095679164458) (lf 286739)) (node (lf 125905692565637) (lf 1008900880973873196) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328519692063694858) (lf 1026937271729553492) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962027) (lf 1130534361642156102) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 774704906874748956) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1053936879261270060) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 9150639028225121796196) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 8560262104693537964044) (lf 2040053) (lf 2040053))) (node (node (lf 1252047977422446610) (lf 12886007872) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11585104751532957909018) (lf 1117021358502264886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 138001058545686) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902529086) (lf 7674593214670058078230) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8117414155484147122316) (lf 15301959780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933327044768) (lf 9150593972437638709312) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1603340847951945764) (lf 1130507971215212582) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3309863) (lf 7969849211738563002400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7969885249331675054128) (lf 1335443)) (node (lf 15436406918) (lf 8043645201829859950636) (lf 15436406918) (lf 15436406918)) (node (lf 1810641) (lf 15033172054) (lf 1810641) (lf 1810641)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 10470088732) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 954868679756480566) (lf 3288719399) (lf 3288719399)) (node (lf 5973401671) (lf 1130488178260787212) (lf 5973401671) (lf 5973401671)) (node (lf 2039929) (lf 7674566191972782178324) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320429716) (lf 14228185172) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12685107357) (lf 109963645616186) (lf 12685107357) (lf 12685107357)) (node (lf 6510305367) (lf 134702523695130) (lf 6510305367) (lf 6510305367)) (node (lf 3416479) (lf 7969849206241004863510) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 774704901438930972) (lf 10671579287) (lf 10671579287)) (node (lf 1745097) (lf 116561655005256) (lf 1745097) (lf 1745097)) (node (lf 135805726957799) (lf 1130512369530224682) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473717) (lf 7010555471708161441828) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3359091) (lf 936859785516154954) (lf 1237127)) (node (lf 58827831894059) (lf 8634031084182186917932) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 8634085152666482901082) (lf 7449731143) (lf 7449731143)) (node (lf 16040935654) (lf 7305586270103599759372) (lf 16040935654) (lf 16040935654))) (node (node (lf 1204243) (lf 102263909990454) (lf 1204243) (lf 1204243)) (node (lf 12886352044) (lf 1008922871206674486) (lf 12886352044) (lf 12886352044)) (node (lf 66526426882121) (lf 1130514566540247052) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812229816) (lf 891813891221798932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120409073885339) (lf 1106006) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 119859250413626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944727638820388896) (lf 1130507970812559392) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 12953329823) (lf 837755298369716252) (lf 12953329823) (lf 12953329823)) (node (lf 113812943986883) (lf 8486529204579442917448) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 1130522265537675312) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 8560199067492894195748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 8560262136579375169606) (lf 24740957921293)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 8486529217773582450784) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 7305649320498383061004) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1138742) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 1053962166686400566) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 1130500273425743892) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 7010456384819777716246) (lf 2056429) (lf 2056429))) (node (node (lf 10478164982626875818004) (lf 1117012563684425818) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691421873) (lf 900825484362317888) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806307) (lf 138001058660388) (lf 6778806307) (lf 6778806307)) (node (lf 3244315) (lf 828752502127362080) (lf 3244315) (lf 3244315))) (node (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593321030) (lf 116556688965716) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 128108541542600) (lf 138004682702958) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195211) (lf 936849888703545382) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 7674737340853250474026) (lf 1106053)) (node (lf 125355399856260) (lf 11543167020) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 9150639019429028773972) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023324234301610) (lf 1130534361910591562) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187979) (lf 864776894657298443) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 900822184887795766) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995624981) (lf 128658296356966) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805764245) (lf 1053952273296474184) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 136347898544182) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321693) (lf 1130514567211335702) (lf 6510321693) (lf 6510321693)) (node (lf 141303889002688) (lf 828759098526138390) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214846487) (lf 126452897923174) (lf 2214846487) (lf 2214846487)) (node (lf 1630403) (lf 1026926276613275712) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229092) (lf 1130514568285077542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195179) (lf 8560262115688654241824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106501) (lf 3539303) (lf 8560262124484747264048) (lf 106501)) (node (lf 7046750245) (lf 105564659515436) (lf 7046750245) (lf 7046750245)) (node (lf 1810573) (lf 15301640278) (lf 1810573) (lf 1810573)) (node (lf 61030076833871) (lf 6493920523659648335884) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 401425) (lf 85770362912779) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 1035933474257109046) (lf 4228243499) (lf 4228243499)) (node (lf 5839151127) (lf 1130493675819008012) (lf 5839151127) (lf 5839151127)) (node (lf 206716307046488) (lf 828752501322055700) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1269787) (lf 116556688949259) (lf 1269787) (lf 1269787)) (node (lf 864795044787617948) (lf 8412670162993851039802) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8523571287) (lf 1130512368456482842) (lf 8523571287) (lf 8523571287)) (node (lf 3383707) (lf 8560181045397803286550) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 15369576581) (lf 13422477384) (lf 15369576581) (lf 15369576581)) (node (lf 135805324288167) (lf 1103509463463952426) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 8560081973902582349860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 3506547) (lf 1071971072872398928) (lf 598033)) (node (lf 90068884532267569981440010) (lf 981879282807259180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 8634103167064992415834) (lf 16040730831) (lf 16040730831)) (node (lf 131407344877774) (lf 6125012663782550487052) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1812127763) (lf 116557561364534) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 14227767350) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1130534357749841932) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 8560145015501272629268) (lf 1040507) (lf 1040507))) (node (node (lf 8043492070650799079562) (lf 9060728918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 123157785346106) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 1130517866417356832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455))) (node (node (lf 15100813469) (lf 105563585773596) (lf 15100813469) (lf 15100813469)) (node (lf 8486430125394151096454) (lf 126457259802696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032807) (lf 1130534360165761072) (lf 8121032807) (lf 8121032807)) (node (lf 3473729) (lf 828755801064947750) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9887652997286160605194) (lf 3473789) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941055082509) (lf 8634085127377715462188) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 1026943868799320160) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 10182981046450943836164) (lf 954865381221548043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 1026943867054456886) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241869851) (lf 1130512368053829652) (lf 6241869851) (lf 6241869851)) (node (lf 2105581) (lf 7010483406417541988374) (lf 2105581) (lf 2105581))) (node (node (lf 88521223397525) (lf 1026943869671735392) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 954868679890862144) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (node (lf 3391773) (lf 6494001599448057430048) (lf 3391773) (lf 3391773))) (node (node (lf 12013854883) (lf 1026906485403975708) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 119860995244116) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 1130517868430622782) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 7305766428382346068006) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 936849889374634032) (lf 1597573)) (node (lf 3154436131) (lf 7822257251347178405932) (lf 3154436131) (lf 3154436131)) (node (lf 129207314768067) (lf 1117009264277127252) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742821) (lf 1130531063778312272) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302667) (lf 85770967367708) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 1008908577555300406) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 15704506474) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942551) (lf 116557292945492) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 8265006138411358617658) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810651) (lf 1130534358420930582) (lf 1810651) (lf 1810651)) (node (lf 3219847) (lf 8560081966206000955414) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 15704612970) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1053947874377547840) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1130522264866586662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391789) (lf 828753601907441700) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3457387) (lf 972881985465417790) (lf 2483134469)) (node (lf 401445) (lf 8265042159511796252716) (lf 401445) (lf 401445)) (node (lf 5436465227) (lf 15435874390) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291535) (lf 7453151215494289850380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 981879282806915083) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 105561572507702) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 1130496974353940492) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 828753600833699860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85231410240267290920763402) (lf 123154362794070) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 1008908577555529786) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153246644708950046) (lf 1103509462390210586) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3260681) (lf 6125039693076896153626) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884652048) (lf 864776894657511452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276696379524) (lf 8634058121173113978952) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 131407143297191) (lf 1130507971886301232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 972878685588357156) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 3408249) (lf 7674737351848366751806) (lf 221195)) (node (lf 129205167022243) (lf 11543429164) (lf 129205167022243) (lf 129205167022243)) (node (lf 1071971074416656582) (lf 126458467762266) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974899) (lf 7010456379322219577356) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 119856096297014) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 123151745466422) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 1130491477332590612) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 8560181044298291658772) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 12886466718) (lf 1026922978078392378) (lf 12886466718) (lf 12886466718)) (node (lf 1013430876934635680) (lf 1103473179177041956) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162391) (lf 891813891624452122) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 116558702215196) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 138002266783818) (lf 7047258185) (lf 7047258185)) (node (lf 3162439) (lf 7010555472807673069606) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 11068262641749675245580) (lf 8486529189186280128556) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 9150639026026098540640) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 891813890684928012) (lf 2023603) (lf 2023603))) (node (node (lf 14295474325) (lf 1026922976333217803) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503480342) (lf 123153758814262) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733373595) (lf 1130531059751780372) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007261) (lf 6272631657866327261206) (lf 2007261) (lf 2007261))) (node (node (lf 103914386186389) (lf 15033491552) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115288670369) (lf 116561118134336) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 1103509463061299236) (lf 15772442819) (lf 15772442819)) (node (lf 3522845) (lf 828755800662294560) (lf 3522845) (lf 3522845))) (node (node (lf 8338730055520019054755) (lf 1053928083168247836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 8634085149367948017748) (lf 15638077641) (lf 15638077641)) (node (lf 59930565173291) (lf 1130531062570352702) (lf 59930565173291) (lf 59930565173291)) (node (lf 3293521) (lf 7969885243834116915238) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 8781695105466144456742) (lf 548869)) (node (lf 3020201989) (lf 954857684640120876) (lf 3020201989) (lf 3020201989)) (node (lf 58829979607107) (lf 8634103163766457532500) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609002) (lf 1103500669249847366) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 9060139019) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 126459138850916) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7674737324360576057356) (lf 1859763) (lf 1859763))) (node (node (lf 47832446984211) (lf 981890277923356683) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 15435874358) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445858999802391134396) (lf 828753600967917590) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 8117288054694580748428) (lf 123154631475296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595545776) (lf 981890280339488832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134568226422340206628) (lf 1130500274633703462) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3326241) (lf 1044936279357980704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3424613) (lf 8560145030894435418160) (lf 1204363)) (node (lf 10847144912193109418018) (lf 102266124582956) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1810635) (lf 1117012562409111638) (lf 1810635) (lf 1810635)) (node (lf 1941739) (lf 1130534363923857512) (lf 1941739) (lf 1941739))) (node (node (lf 927828394321723526) (lf 1008892087766876188) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 8707709974640019669132) (lf 1116994970222805046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832836821) (lf 1130484879725854732) (lf 14832836821) (lf 14832836821)) (node (lf 7986667575) (lf 828750302298767380) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139169) (lf 1026937269984591883) (lf 14564139169) (lf 14564139169)) (node (lf 9224218816401005428890) (lf 9150449853951027707962) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810645) (lf 1130494776270176282) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1106046) (lf 10805829787) (lf 10805829787)) (node (lf 15369576643) (lf 8265096218100487585864) (lf 15369576643) (lf 15369576643)) (node (lf 108203214755541699262988326) (lf 1130500274902138922) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375413) (lf 6494019616045590200356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 972886383511928902) (lf 11074183301)) (node (lf 1400875) (lf 954857684774584364) (lf 1400875) (lf 1400875)) (node (lf 647243) (lf 1032278) (lf 647243) (lf 647243)) (node (lf 110621361574202983892762670) (lf 5682272791614206427148) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14027071633) (lf 11543863340) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 109959619084342) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 1130507969470382092) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 7305703368091958116372) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194837147) (lf 126453166162006) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 8265123232001670463546) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 1130496975696117792) (lf 6510288977) (lf 6510288977)) (node (lf 3260685) (lf 6493992588950267789338) (lf 3260685) (lf 3260685))) (node (node (lf 10805829789) (lf 10469425180) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106405347394) (lf 123158724870216) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9076870068535266164902) (lf 1103496269726875696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244351) (lf 7674737337554715590692) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1400971) (lf 3539321) (lf 8560262132181328658494) (lf 1400971)) (node (lf 1053944578863022218) (lf 8486484153190006341676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396644407632502259728) (lf 136354072559706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 7305631306099873546252) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 128652189450294) (lf 14161207443) (lf 14161207443)) (node (lf 20669939732) (lf 8456421430) (lf 20669939732) (lf 20669939732)) (node (lf 136904298930377) (lf 1103475377126588436) (lf 136904298930377) (lf 136904298930377)) (node (lf 893021) (lf 5903651740395191353366) (lf 893021) (lf 893021))) (node (node (lf 51129237069837) (lf 14630469643) (lf 51129237069837) (lf 51129237069837)) (node (lf 175926223028256) (lf 12483280954) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 792723702625468452) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 6125057710773940551712) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 8265123215508996046876) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 1026937269984608340) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 138003206307928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408201) (lf 855785095410728998) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 909828291207708714) (lf 548883)) (node (lf 94569074278532) (lf 1026915279751790636) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 126458065109076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1130517869235929162) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 774704900767711243) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 136350985551916) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698569875) (lf 1053967665586847844) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 5682272796012252938260) (lf 2007269) (lf 2007269))) (node (node (lf 1252047979033116695) (lf 12885426187) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11585104751532957843482) (lf 128651317035062) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1130507970141470742) (lf 6241869909) (lf 6241869909)) (node (lf 17249018081) (lf 7969741119849947774998) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615890572) (lf 15436144742) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602263833815416992) (lf 1008911878103760960) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241507) (lf 1103490771497566246) (lf 15638241507) (lf 15638241507)) (node (lf 3408169) (lf 8560145022098342395936) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3359079) (lf 8560181059691454447664) (lf 1597587)) (node (lf 126455045701766) (lf 8265006130714777223212) (lf 126455045701766) (lf 126455045701766)) (node (lf 1941713) (lf 1117015860944044118) (lf 1941713) (lf 1941713)) (node (lf 1941677) (lf 6051198665889813790732) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 10469212171) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 981890277923356726) (lf 4228259887) (lf 4228259887)) (node (lf 5973401623) (lf 1103469879031496716) (lf 5973401623) (lf 5973401623)) (node (lf 1693419988264484952) (lf 8560009907512451268628) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118759605059732) (lf 14227767307) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559213) (lf 900822188511789114) (lf 12953559213) (lf 12953559213)) (node (lf 8523620443) (lf 138001058578458) (lf 8523620443) (lf 8523620443)) (node (lf 3449251) (lf 8560145016600784257046) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 6862963500321660567580) (lf 12819095707) (lf 12819095707)) (node (lf 1876169) (lf 9150539933640156676168) (lf 1876169) (lf 1876169)) (node (lf 131407277777095) (lf 1130514568553513002) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 7305703376888051138596) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3391859) (lf 1044946176573243466) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 123159932829786) (lf 909391) (lf 909391)) (node (lf 131407344877774) (lf 7674521151578461880332) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1543675923) (lf 105557411676171) (lf 1543675923) (lf 1543675923)) (node (lf 11879678096) (lf 1026937269984591926) (lf 11879678096) (lf 11879678096)) (node (lf 53332287332425) (lf 1130517865075179532) (lf 53332287332425) (lf 53332287332425)) (node (lf 9187586568371679461560) (lf 936849887495585812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120407194820755) (lf 704523) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608856825886) (lf 981886981804605498) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709890961617) (lf 1103490771094913056) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 15100813471) (lf 8412553052910864777244) (lf 15100813471) (lf 15100813471)) (node (lf 127007083520195) (lf 125357748158536) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 1103509463866605616) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375425) (lf 7969930278730879074340) (lf 3375425) (lf 3375425)))) (node (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 8781695123058330501190) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 981879285223211052) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 8634103170363527299168) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 8560027917512914272268) (lf 2056437) (lf 2056437))) (node (node (lf 5704425491) (lf 136348502523958) (lf 5704425491) (lf 5704425491)) (node (lf 34638307680279) (lf 14630469686) (lf 34638307680279) (lf 34638307680279)) (node (lf 1117015867454554312) (lf 134702523645972) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056413) (lf 7674539171474529533974) (lf 2056413) (lf 2056413))) (node (node (lf 10478164982626875817996) (lf 119855828156506) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130507971080994852) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 7305649331493499338784) (lf 3277083) (lf 3277083))) (node (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8265123246295321624660) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425608) (lf 1103490773108179006) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244363) (lf 972878685722574886) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 855785096081817648) (lf 1138821)) (node (lf 1026915284114751620) (lf 1116987273641377836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246211) (lf 1053958869493825620) (lf 15772246211) (lf 15772246211)) (node (lf 9224435015574619766954) (lf 1103500669920936016) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187975) (lf 900805696709787676) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 954865381221548086) (lf 103915728511117) (lf 103915728511117)) (node (lf 51133264076821) (lf 136354877866086) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 13422878792) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 7379562422871689527354) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 1130517865746268182) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 4228128799) (lf 126452293746699) (lf 4228128799) (lf 4228128799)) (node (lf 1663171) (lf 126456722931776) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1103496269055787046) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 8781623044573571514400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 172037) (lf 3359083) (lf 891817192172601406) (lf 172037)) (node (lf 401447) (lf 864785694911365164) (lf 401447) (lf 401447)) (node (lf 1941645) (lf 1117018059967332438) (lf 1941645) (lf 1941645)) (node (lf 61030076833839) (lf 828743704692031500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 663569) (lf 85771236130844) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 1053947873035026486) (lf 7449468971) (lf 7449468971)) (node (lf 7986667591) (lf 1103473177566429196) (lf 7986667591) (lf 7986667591)) (node (lf 141303956300009) (lf 7305649324896429572116) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 32437539397651) (lf 119855827861590) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 8523571279) (lf 1130514567479771162) (lf 8523571279) (lf 8523571279)) (node (lf 3178761) (lf 7674755344256643710998) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 8633850931400998748188) (lf 53328528777233) (lf 53328528777233)) (node (lf 1876181) (lf 1117002666804428872) (lf 1876181) (lf 1876181)) (node (lf 128108608413863) (lf 1130531061228175402) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 855785095276511268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 145140366835716) (lf 3539315) (lf 1044953873154637912) (lf 145140366835716)) (node (lf 102815948431523) (lf 1008900880974135340) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 125358956118106) (lf 13893198023) (lf 13893198023)) (node (lf 1007735) (lf 6272586616372495335436) (lf 1007735) (lf 1007735))) (node (node (lf 3422773267) (lf 9060401206) (lf 3422773267) (lf 3422773267)) (node (lf 450611) (lf 1117009263874179126) (lf 450611) (lf 450611)) (node (lf 12691792317210438565960) (lf 1130485979774369812) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007723) (lf 7453376399873705295892) (lf 1007723) (lf 1007723))) (node (node (lf 8043618172539944263818) (lf 8456421387) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105565935583390) (lf 1008908579568877626) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345441441) (lf 1103500666699710496) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 864776898818342940) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035937878814244998) (lf 1035937873914544200) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274569) (lf 134702926594110) (lf 7047274569) (lf 7047274569)) (node (lf 3506497) (lf 7010528451209908797478) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9887652997285959254020) (lf 3506557) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 8634112177562782056544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056439) (lf 828759097855049740) (lf 2056439) (lf 2056439))) (node (node (lf 10537312403) (lf 102260353220619) (lf 10537312403) (lf 10537312403)) (node (lf 11437260579116744491030) (lf 1035951066443415606) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107586587) (lf 1130514567077117972) (lf 6107586587) (lf 6107586587)) (node (lf 2105565) (lf 7305631311597431685142) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397517) (lf 1035951068926492768) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 8043735284817523802176) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772475619) (lf 1103496268921569316) (lf 15772475619) (lf 15772475619)) (node (lf 3440925) (lf 828753601639006240) (lf 3440925) (lf 3440925))) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035271) (lf 9150566961834990714964) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030211084387) (lf 1103500668712976446) (lf 61030211084387) (lf 61030211084387)) (node (lf 3211601) (lf 7453340380972290916390) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 972878686393663536) (lf 1138823)) (node (lf 3691307043) (lf 8043618180232095678508) (lf 3691307043) (lf 3691307043)) (node (lf 8634058124478159274122) (lf 1008926169741606998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742765) (lf 1130534362313244752) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695883) (lf 85767678558219) (lf 1695883) (lf 1695883)) (node (lf 6936768500368374268044) (lf 1026922976333217846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531274456545771540) (lf 1117021358905032810) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8523800663) (lf 7305604288900155785236) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139159) (lf 116554004594699) (lf 14564139159) (lf 14564139159)) (node (lf 102816351084699) (lf 8412580091001303466042) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1103469879971020826) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 128652189614186) (lf 253979) (lf 253979)) (node (lf 14161600707) (lf 136352327729216) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 1103509463195516966) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457325) (lf 7010510435711887654948) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3506539) (lf 1044939579503476798) (lf 2483200005)) (node (lf 7046832165) (lf 8633977040986658373676) (lf 7046832165) (lf 7046832165)) (node (lf 5436465223) (lf 126452293746774) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 7674512144379207122956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715085) (lf 1008900883591462956) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 954873077803057206) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1103478675124649996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456441) (lf 7305658332095684329492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 123151745466379) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 1026922976333447226) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932333383710) (lf 1130534358689366042) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3326217) (lf 6272613645666841002010) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516225564) (lf 954848888547098652) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 119860189937736) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1103490772168654896) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 1044936279626416164) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3424633) (lf 7969885257028256448574) (lf 352267)) (node (lf 837764100167843978) (lf 1116987273641639980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 1035947769519194202) (lf 1712209) (lf 1712209)) (node (lf 1007715) (lf 7305604284502109274124) (lf 1007715) (lf 1007715))) (node (node (lf 12013707411) (lf 123151745204235) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 125351037157430) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1103472078591655956) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 8560199058696801173524) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 1026940568519524363) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819316894) (lf 1035930177333149754) (lf 12819316894) (lf 12819316894)) (node (lf 1153045214430691488) (lf 1130494776941264932) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3211543) (lf 936849887898239002) (lf 3211543) (lf 3211543))) (node (node (lf 15101075617) (lf 1026906483659030556) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852103) (lf 13422805064) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 134704134553680) (lf 8121032777) (lf 8121032777)) (node (lf 3211591) (lf 7305703377987562766374) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292772) (lf 8634103141776224976940) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933443) (lf 1053965466563592288) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 936849886958714892) (lf 2056419) (lf 2056419))) (node (node (lf 14295408773) (lf 12482723851) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1035953265466703926) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1130534358286712852) (lf 120410684874907) (lf 120410684874907)) (node (lf 2007229) (lf 828752501456273430) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186381) (lf 15033171979) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695665) (lf 954868682575216704) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 1044925281758674980) (lf 15772442787) (lf 15772442787)) (node (lf 3178785) (lf 7305676353091263610912) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 123159530176596) (lf 15638143177) (lf 15638143177)) (node (lf 61030076801099) (lf 1130534361105285182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342673) (lf 8560181054193896308774) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p37808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c1ac8d4506c2064c08b8ce502be44f238cc71d0e4202d46838719032a44a46a247218dc21b7402c805d00be349c6c181af22e51c6638e8d071bda468415886e101261d343a887190e421dfc3b091a51b06465c8938d44a32f465c37086df0dba04341ac8361038612e429685311b22319486686031b29469637086dd00ce099c0f691a3847a357a8d0c6df0dba1124226919f9b2a43346c8519d81261c9c0885197819a03548cb519b85ca43c4186519990fa1eea8cbd1311a4d4656052835ea3271b7c36e90cd19961094702519185ca463e88086b0a31b12bc611518b8dba2c2a8c4cd950b4238028c3c86b0e85425633586e9212a2132896c66b225a208a8c2c043010d460e4358794a3031d344348740a2ff11242268e00a2fb1f94395c0930e561d5a8bdc751012545e642c87e0a2d31bc437586e122d145de1c9917589720f2a8b9d10922e300b4133516fa2a235228b6c6df0dba1124226916b9b8a43346e051618c060e4c27c840e8433019410c51418ec2042a38ecded22821c748b5514d8dc206ac1af512b80d21144053471da29a44ac02786f10dde1b8436f86dd22520d7c114809d014a06440d7803103c607ac0c5841f22c21c746a48d2b198235a46d38dc502c213e413789b28e3b458c8b6916f0e3a09ac1368cb4a2df0ac46a98ccd1a6e02e40b0844f226d45b637886ef03161b7c65e8d631a52351c6d7827502c213e44d951618362027489591611a114506027910f228145ae37886eb0dc244cc0d59169871e0d628b3c72701251c9639280928f4b21643b047278ec221643a847258e4a1d4a163c0930eaa0b1c39387a4a2c7017402f8d28a2bf018c0c0911c8ebb21a43ae5121a2421cda8a0d141228f013c11451418de21bb4031915d054237b436f86dd003600b401891312266026405281910356021c20f815d228206c48af5141805a44c402f82b722c6451c11e8d2b1b8a035422784f90c0610348a0813ea2cb211c3b7471d856e017c36f86dd0892180c53482510f2a1c743a78093017213e469051479ad234946a18d7501aa02e48a351638de21bb48ae82a10dc20d7c8b0c02d226200c436f86dd014a06c420f8d0b1a0a340468a826b0c0613e4534515f9a12351c6d38d291b5e02e4158805d01aa451e22784f9228d457637086dd03e6099a8adc597079545661b081baa2af1b841b783588e4b1c943b1810aa2ab0d841ac51538336042a8a8c1772271453e435876aa29b1bc437686e10dba0a94154914b80ce07b4133514990d21f728a3c13f0ed61c748a2c74f0125450e0d586e106ea0d6a8a0c76f108e1fc289fc77f037944d606a9134a27b06ec049913ba2421dfa89cc6e10dbe055e0328156a23f447c0b0806319a944de06a8093226b1d343a787510e321c74390877f0ed61d840de813f0a5a0432899c6e106bd44c60d79108a25f1d8c423878aa25b21f4426512b8dc21b7403382628f1b1c9c3c6512390fe20e6438883884331b8436f91228423084400d8218a2531b84893c37106b1449603291229bdb445c6f6512381c6056a890c8690e99447e0ae815f02c233fc66a911d8082021a88dc6df0dba112c22391199c1a433470a51178dc202841af51159b4608dc6ea4ded8dc20d646f6836f1baa08dc11e8da32227443c6c05111809e443e0f58228a21b1a5438690850d5d442e028839507ad21ee00e8031041d1cd634e870d10f61cd4436c86d0dd1442637086df220f01940ad5087899a29823dcc695210d1cce39987b88e5b0c343dd87bd0e6a1cb43d3885b0f6a0b94358823505f143c687887baa20b07d40fb868aa1b70cc429590daa2071a3427085e50d911cc63988864a1cf439c3dd510190ba1ea643887a88e5f217c39787d306c943fe15f8364a1fb1c6487dc7f508c543e639a87cea1ef1f3c3d9c87d0f6543d607e81888f571eac1b3872f0fa543ce43d90f190fa1e9a877c2e721731ba485c87aaa1db0b5c11182f890a32144335480590c22012408c81110fa1dca875c81510421f0a874c87d1021439e43e885aa1cb076c2b2480b90fa202a871c6e106460c9416f8260a1c31ddc86fc8610f554376295807b03b2062a86dc1d700f6062a86cc3310e0d435e350834305f143560f781ed2195434e86590d180ce07b413050cf83da0a2c12f50cd80d2115c1ce841e8da31c3c36843278dc20cac19350cb8dc20c9a864c32f0e0d431e02883d2a18b1f8c861c8470ec543061ea85ab8b5616cc34550bf813e028c01950bd8b1a42ee37488272173218443950b783de07c434550b580a2115c1e950b380a21b2435483daa163148c21c50af8e221b42856c6a90d9d42ae21e8464903321a440c50a9812e02840f050a789ce1b42852c68d0da1428e36e86e116c54286062909f86fa0b4a84ec8690fe915662ac85510e0d426e439872f0f5621bc396885d20f1426629583330e0d425e2958706a12b21f4436509383e6097a848c6b10b0e423e42e882590e22092846c6810ce6422e31790898a461c1a843c6b10e1a421642d908390fa21ea840c6850cf608a42e2507fa0fe2ffc2638c2ca0ff132c2688be8a0fb1a6c359507b8912122c01950798d6641de32e82e4a0eb1b6c16d833906152dbe0f9822e95872b0c26584cd16dd2b0e5b684d517012b065618ac109aa2b72561c4cb099a2b0a839c2230489) (ReplayFast.packedGroup 6 0x48d48ff9237173a024c654874d0ea200d443488590e821e241198d0504ca34240f49239044e05642cb815d0caa01bc68e824b0e162aa28ffc2190c6a08dc6854635834e47fc31a9243816602d46a44635a3fe45d40d781350e5a069c0c880a5046e08cc6de8d491ad218d442387630f0a48b491e9232a483113c88d523d8dbe1b84579833d153548b63c287630322027436f86e10216043c066852d02b205740de51ff81320b4c0d3823323c245d40c880a5013a1b743708361247a0ae48ff92411ac6487c1338cb503c6194402d922d1b021c2c1a8524184ca064405280990dba0b3c32882931b7232f4227870b00b6024c1a88753108e1f2291fcd4704ca350a8f0c099016602ac6a191e1196147fe15c9175026a1cb40d38191014a1b7431a88470ec61e143e4835123fe48ce0c8809d0dbe1b84919523da2ea04d439681a7035e0644052809d0dbe1b846a68d6f016609946d58635108e1d8c3c29233821606ec0669232a2eb04d439681a7035e0644052809d0dbe1b7491e82f11a9a08dc1198221044602cc6de8d6f04ca36ac02f86511bfe113c30180931be61d44866841f10b237c41c887e122e944ee049913b038548f60d78219247a08dc8ac523d84322e746548035246a06bc68782b9034e340c0598191246e024c3a688690efe1d0404c809d0dbe1b8491c815902ba06ec0378361247709a416552398432069c68180dd19ae05a40384b9d843248d40d78d0f0572069c68180b3032248dc049874d10d21dfc8de82331a0a2e748c2523780be016c684921f195148d636f86dd088e112c68a90cd1a2548ce0ae8158a46306bc0d38d4d0166064436f86dd246233cc067810d097237c48668df300c2111c0495231835e069c6a680b30322027436f86e1237a0374663815900b6057404984470882112c89e8df2a2b336f41788d0a973b05740d38219032234146819159173948ae0c880990de21bb41538d4322b20b2a31ac2b303d2017c36e87530f16024c11385970c6a48aa8edc0a9016602ac6908cad06fa476a8a5c0d50336017c18382f1027a483c3d2876c96472a8c591479b903a1e6a6b4c6dd0dc235a48a58da6a45f1b740f4922d069a0d44183870b0ca234fa916c6dd0f8e1f2c42c881d0f121d5411380930b2e113c915c6552235489e9138d3e84cb07b4132509d8a96110484e52298fea119a913c3071b71489620f8dc4a44707b415247e58f9a1f92910c36f05a5487e03186dd0dc20a1c131521d83da083a84ec09308ce42743a651c1816602ac6a291c11971486e06880cf1a4e0864683521980ce457290bcb4106d148560ae8161230a3312132c6dd0dc2019c1428264a42702ac9094ce1806a00dc6708ca7230a33b2909c06f00ae48463908744a41f0354085520d860e093a905c52d18e948263288dd4a40f017c127520585860da2901c0650de21bbc36f86e10032011c021815902b6069c0c75201867a0d928ffc70b23fb19446ad51fb90fe1ef643887bca3f302cc0ca81bb021647de3d28782a3eb211c3cc51f381320b4a8f8c0c123c147be06282d28e971ffc3e6874aa3db014422991eb872a0f4a8f4c79b103a1d228f3cd2523cb03048edc2930595461603180c1052646128e4c1df0ac92d0642f87d28e571cac3ff472d8e5a2d048ed86df0dba2bb458785352391478e3858d1ca3c30a4c16751df8d624776374885d10e221ba8edc3490dba32728ecc24523af1eb43c8c84b0f21474e042818ea243024c8908056a3931b7457083491885466e37886eb022e04541c4518b8ca23472398c731100d315611e8d248e5b1cb45a0c6df0dba1b845a58b4121452e7637886ef0132069c5ce82ca968314d45a0472d8e5a462a61dc6950d611cb636982db0e5a07fc8cd4b9d8526063a409c7191b0d1eee43888128e5b2e7435082db0da61cb418687bb0f7e21f443087a70f6e0b9417c82050446474c337867f0dda31548e486df0dba316c29a8c3a98ab1b7c36e8c550a6a30ca8e4c5e10b291cb635086d305b61cb25cec2db0da61b745ce8c9f0d361cb25cec6dd23922e7437082ff1bb2470c69751c98dba462c64e86d305b60c343df88610f6e1eec43e87a72392475686b823105c9474e36e8c9f0dbe318c29a8c40a3a31a6c35882f904720d9242fc86110bd473e3aa8092a39b34c410c8d0e900721c440151cb85b20b9a55bc41f1be52a8e1b086dd0dc22adc55190a2956f1b7455b833906922e7255bc6dd161e0cf455b51c9a37643e61b290f90f752a8e1a18aa2a38f0b6417251c580ca1b743708262a38706bc1af509ba1361ba28e0c1a722a108660d68218a37b019436f86e1237946fe03286df0dc200d401b8cc719e646f606e817b02b146ee16d83490619457e05f915ea373115432851b785b20c343dd887d10b61ac28dacd290c0634da8d9c47d212946b638e91ad046e362a8d8c455014d467e2258447233d46be36e8650a263037489851ad857e08dc8d48718a23b026404e911c99b746b466d8ca702be32b266dc16902c2336a8d6ccdd1a42058c65851ab8dc20bfc1ac51a98dc20d7c8d3c6dd234b029432851a185b2466a8cbc7530f16024c31e8226a2e71b7c36e8daf219a36b289ed193006a01c2894c8590f11449e0858d088e771e0c390c8590e751c666f682b10e3a1b848d080b50e421c640d882192252)) (q (ReplayFast.packedGroup 6 0x3522082c10506c21e2c38c8099046e2abc8a6833e955f02641698dbc909f21c4427866a820b04143c5433f85a63522082c2f1247a0cdc1b0810504921b840d98b29067e0cf4557433f84921b7c37686dd15ce12bc25c852d1a7634d457e90cd0aaa0cfc8584d5f8aaa33b61fa847696530cdc0828249036648f458d833d027627240e58afd0a5a2b9a58dc6e115522abe29a8a988f171c6412480a5013a1b7c36e86e11a4e35148a68d8d0f162abc27c8d95219a107c6c880310972099c6c1830715320d0c5a24aaf8dbe1b8491e833906862d3a3c5c0a50dba1e2c8cf493f8dbe1b845578b8706922c6a3c5c7191a8a45346c682491a4e1b84385878b1b060c1c0e68b288f171c646a2914d1b1a1c2c1248d27014a027436f86dd0dc2099c01881ed083e357c6ca84f9170e362c1be924a8e3346f48a0878b0e32455c6c54719a28246f43c581b5014a1b746c391690ca21c623c5c0b304920644052809d0dbe1b743c5893f19da1e0c3c28859108e1c7c3b087531b9a08dc110821f1a56017406a80930026111c1c892249b9b02cc0c88001000600d408682370442024c25c8441088e464c6e24ced832202cc0dd81c30dd61b841ac86f1036a24fc1c78249046e34ac0af854919da04946e64cc584d2447249fd157127e08cc6b6493f849234bc02e80b30322099490a8da9037644d415987850126211c220844708961d1c89e8ddc8f17092411b878b1a5634bc1b78e128f17064411b80b300ba035490791f90ec605740b088471c261d4c3c58233127e0dbc66291851ad946f6370836106b245060da8105049206ca66ec03519b9384e1248099046e384c1698d2a9c27064411b80b300ba483c3b188470ea61e2c8f98233127d382e2cb865499bb05840374b9d9b7209946c0493f8322029436e8d6903d20acc049822722da165c31ac6551ba90cfe12482370466479c69542498322029404e86df0dba1b840d781a70c6a2e7419f8249238236346a2915b2462360c8e2826704d200b40188159083e05746ca8061127e0d8c91e8d87245a487c4238cb90e8e01ba49fd15b238206ec8fc87852436211c6728747237a01bc65c4249973a069c05286dd24321d0c70582488e871bbc375805f00b601846a38cbd1b5e45cc21284b90ac236c42a5893e8493486419f8b9d034e06bc0c882491b56351c0598cdd01261d443a188590006450266ed219014a1b7415e86511b711d0e5ce81a72432351c05981af1b560cfc0c88099013a1b7c370874d0ea221a442c87410efe1d840859233019a0d841b181591b4e05741658cdd04d201ba124c743067e2e740d781910492000c8df810b056a459a124c743067e2e740d78191014a028404e86df0dba1b841248159005a00bc066841f02161d8c42387530fc6024c15a82b7045637cc6ff85970b7a45dc6f847438156384a124c1a70492490c0d7824923fa057419f8b9d026a1cb40d3819101261d343a8875319ba21a442c88470e861dfc3b087c904da092c0878d491b7a06f42988352a3fb0ad41558dbc849305740d78191014a1b741248e1319ba024c15a82b70ca237fa66ec33f173a069c0c886df0e9a1d443a9886910b2211c3bf87610216043c0678cdd245a06f42988af299bb32c48de8cdc9c2704d439681a7014a1b7405980b71aaa32c421291fd1aa509260ae9219026a1cb40d3819100d602ac3a18269049209bc049874d10d21dfc91581eb2406083a3a1c0ab067e2e740d78191014a028403792130e8a1d0c1ee885910d61d843a7810f012612e415a82b71be237fc2de83d88fbb16f432a433f8c6a069c0d78191014a027436f86dd0dc21f748e08d8d1a8a384c8ad92311b0647141338269005a00c40f68159083e357c0ae8d9500c20cfc435874300de32e490f924b847a361a19fc74f0f02024c19f81baa46318d409a872d014a1b7491c8d950c06467e3288da2a2b700d401b8cb9237a3392709c6df0dba467a3eec0a50dba1f74705c44f0ca2446a3eed219173a06bc70587dd0fc21f8c4348859108e1d043a8876322b6384c6d59231056e37fc1208d1b1bf9384e8ad8e0b0fc221643a89219034e06449258d47016609047098db700c2346c049924d857a36e2925d15b1c161f8442c8751026a1cb40d38191014a1b7402f82b5012602cc70991fd8c0647f28adce0b0fc221643a881a7035e064492292471ade350c02f82b50166024a705c0a11c16456c8879249814a027436f86dd246e35d2923d219248a358a8adce0b1c2508be05280a1013a1b7c36e8df3219a107c6f88031072212e48ad822e9c2748645ce81a7035e064405280a1013a1b7c36e86e1045208b4016803102b2107c0ae8d531be636bc059805f056a024c3a6824110d2384c3bf85b7037638041a1833909722d12705d219173a04d439680a11c16180c9228d63048208b46db85970b6e45dc6d652458142443a705ce0b1739444e05091129c170284114822d03d6165c8bb8e0b1c1a36042db82411c4d382e2de8d1b1ae609047055239814a027436f86dd246f0e5c20f51ff8b2e08aa8bac54b08cd346e05286dd0b6219525cec2190c6a341c90c8d09026a1cb405280a1013a1b7c36e910f045208b468280310482107c68d8d150b62180c68e4635826a1cb40d381af04320644052809d0dbe1b7437091750c6a340c68780b30572) (q (ReplayFast.packedGroup 6 0x34ee12481052432458c2258191234e17fc049875110b21f8405083c71a5f165c1164d2186c20b2a68dc6df0dc22d3c5a284f90972345266ec1052432092462ac72d236a34fa551c603081d27ae08292191a8e092469486f10dde32f43eec18b02c21b7c38584f913d518d60c881a91a1212e438584f90a8117fe15a924c8bf3028411444bba2ae3432206c7210ff10b1e08282490322029436e82c71a5610346de81b10e3a342c32a8d1b096603542cb8dd11b820f9422584b9021a43141e4440d858e029436e840d22da4822206c10524320b1c6d382b5049234ac8b18191014a1b7c36e80930e9e21ac3b587950fda10346e090cd1b8a09542598dd50c06102a259c6dd0fb9095615a8307001e00440a1840704a9103612481052432458c1638da7056a0644049875110b21f84052809d0dbe1b742068dd107ca12cc1e3839107264892259c0a50dba165c2cc8634881b09241638d2b020a0294050809d1a36375490c8da7060e1b7c36e86e10e162d3c27c8dc505eb107c018822885db12e43858b44858f029436e8651058e0924082921922c6064438e8b1b05da1034227840d0e160924082921922c61c7458d819101261d4c42387c905ea0d3c259823d248d12ce1248105060e491462a440d820a08f488942f5820a486438e8b1b058e09248b18191014a027436f86dd081a0bd469f8d5b244e06a468e80d52236024c3a7886b0ed612cc0a142f584920414163871d24322c6c20680a5013a1b7c36e8aa3097617ec3018601089e1c2c17a92371a6d0bd618386e10dbe2d3c1638249020a48648b181910da6024c3a7875310d6211c3b587c906a617e40d482f501aa04f428882ef09062d122fcd2190de21bb437092451a860a841358a2885eb48e468a42ef85ea0bbc84a44bba2c6064436986e11a8e34a422781a9012634243a787510ea60354385886b10b2211c3b5876110360c148b984b902220ce45a243058e16035427c85ff0bf2050c09f853f0a820c1428a84bb096a4252206d21922c60644176cd4d1a6237fc6d581a905da343c049874f10d61fb4206822f83220bb4049875110b21f841174ab78972467231cc105243236ac1249163014a027436f86dd0072079c00982510722180c55b42c78dd61bc40da8105014a1b74328871d0716486437082c705862e845928b9b049636e43858daa858f041490c80a50dba194438e8b1b0dd61bc40da838b0492064466e91630dba1b841638ba1164a2e6c31c92271bfd33761b18105047a3372681d17f1c1a111470a4d018e9a024a676c4251be533769228d6e963747f41578daa820b029436e865102092abe6e885af1b8124fe1838b4685db1b7c36e8447089637cc8668df0820b04140d882ed0e331c6415d82bd1b191c666d182b91bfd0bb638c8105035206c404e86dd0dc20bb46d18d5b1bfe24fc6dc826703da08cc6c0493f849234fc02e81912236024c3a7886b0f2a1dac0528099013a1b7c36e830703d2093c134911f028212ce27c92371c290bb608281a903621bc436f86eb09660e2c176893f24722c6c6a28d8d1b2a361c3858aae963708dc1198d68955f0d8c27c8b86927f092446742ed8966092417688cf9a4e08dc69544b38492029404e86df0dba12cc3968d27119e48dc8da48cf849212de13282331a4912ce08281a905da12cc6a28233247d12ce22787190322017404982ed24721d4c423881b0e9a21a43a08105035206c4124809d0dba1b8425984b7127e1c2c46784f91b5e098c90f826919ba333249fc05d013a1b743708dab04c6487c1348cdd198d233e08281a90322029404c853f0a8615242a588cf1b5a36cc6768db0919f092437886ef0dbe487c132818b13d605843e3c233196912de37886ef0dbe36346ca8d830e1613e490f818b197205844f544b3889e1c640c8805d01260bb491c8753108e206c3a7886b0fda04140d886df0cfe19dc36986e1077e17243e38d8d1b2a1c2c27c8393081e2d3c2a0853f18be15bc2fc8305096e12cc2a290948f8f113c0c8805d01261d344348741013a1b7437085a10f8e098c90f826504d208cc66e8cb48f8f1b7c6d58daf0e1613e462f42ed889e1c640c8805d01261d4c42387c90e9e21ac3f681050362029404e86df0dba48dc176478b8a9613d61f0846085db0174227819105da37cc206c4f905e7180c20642ed8dbe1b4c36e86e10e160c1c5a7835316c613e427b84f50c0217ec6ca82f305da425219fc6df0dba1b8419f8d4c8e3304140d481b104921b7c36e86e1016602d405580b71a4235346ad8d491962355490f84251a8e0cfe6a983070c0613e45a54105820a027436e86e11a0e0cfc684826703da08cc682433f820a029436e918b020a341c15992350492340402e81910dbe1b7491c8d1509f2180c632870b1a1e453468180b301261d3c43587ed0819041638c878b020a0cfc17882b904920644052823704661f1c6908d2f1a5634941be826523b6233c9178d288f8f08cc11b82f10572064405286dd0dc2017449f8d4923c248fc0f4830715520d343e387c910b2211c3c49197044e382c6ad493f846608dc1788aaf060e35a458d837d127e2af409d852f137a072c5584b1b9b5209946b64aaf8dbe1b8458d8a9a867f1e2c38c833f1a9a08dc6ec8dbd06fa2aba594c6031b550cfe38c878b229a026411b8d4b2442) (ReplayFast.packedGroup 6 0xbd60c880990dbe1b7417a875719ae37c4679d0cd19b70bcc6f94cd78dbe1b845c3c3070e162d3a3abcd5b1bfe447c18382690286003412742f58dbe36ac6a38ce11b721c2c29f81b923362e1a177c757012504e60028249020a48648b18191014a028404e86df0dba04e40d481ab097618ec117878b060e024c3a7875310d6211c3b587c9234e0bd486689eb198a0bbc06a813c85df0c1c369851109ee1c2c85182ef06a5331627c8d1493d713e431a42f58dbe1b7427c82f51c0118ee31d82b5056e37c42598dfe8c7748646d58dad096617fa129c5ff19ad04e609c81052432001411782490c7606cc4f58ded056e1e2c8b181910dbe1b7427c8253219a354c89b8d1484a7001412481052432458c0c88d51226e344a09cc13b02ba0924082921922c60b1c002878b032208bc31d81b313d637b415b80930ea221643b0874f10d61e5436f86dd09f204e48668d5302be058467b8ccd230a094c88e413989f204e409d81910dde1bac3708d511a2638040868161232614b429a845f0ac22d5a4f5c2c7020a09240d99157000a02942598dda8c770414002878b243208bc1249163032206c425d8307056a024c31d874f10d61dac3ca91a7027a003412782690492041490c91630322024c3a988470f920014163809909f218d43858d21069d1e2e05291af248118ee0829219000a08bc0d884bb056a09248b1819101261d4c42387c9234e12ec15a83070dbe1b7427c86350e160d3c31d8d51219a0cfa31dc6ef0dd61b840af81b916ae157c08f811919e118d636f86dd223112ee36f86dd1be2433427c8df2845f13e48b94005800a1e2a09bc6031be5001636f8005026e1b845a68005045e112c8d38249020a48648b1819119b612ec00286348977001411791a7027233144f54005845e00148d3810524321b7c36e81ab1b5637fc91c8d0f097237cc30184f9184504de09b822f0896469c12481052432458c0c88cf30976024c36f86dd036618ec6f644bb845e00141638249020a48648b181910e9e21ac3b5813f01aa12ec6874cf3826e08bc22591a70492041490c9163032218d466dccc50125335e6d582b71bfd331608292190492029404e86df0dba06cc6f682b709f248dc6d746358e9a21a43bf822f058e09240c886e10366455c6a59155037508be002844b234e0924082921922c606440d88dab1bfe0adc049874f10d61fb491c91611be504de00291a70492041490c91630dbe1b7409d81370c6a06a40d58d0f1b5637fc25c82b71846180c1174635a34e18d46f681b1020a486436f86dd13d618ee15b8d090972308c31d8c2893d718d40d882c7020a455c22582492432458c0c880930ea221643b08d0d0c7312e4086463582ba001422591a7058e0924082921922c606446d58dff1a9a0adc0af8161012633cc663874f230a44744358d6f04d21c6c3ca8638800b112c8d38249020a48648b18191014217fc049874f0ea21d4c4358859108e1dac3ca87e1103627ac3c580050352350c66d8635027a331400680d101aa093c66b8269221e457c682826f195118d60d4810524320924052809d0dbe1b7491383070c6a36c46848daf07c212e420f83910789350e8b186df0dc2350c5a7814301aa478a6a1d227060e342438584b90a81336e0ae8249020a48648b1844b0322469c2ff80930f1600140d4874f10d61e54050813b198a336c6a1910f1ac63734129c26904a5373604c809d1a75358e3708cd505da32a26a1c6e102c633fc1768cd699b702840c88105049248648b1844b234e17fc049878b000a06a466289eb0e9e21ac3ca80a5013a1bbc36f86ed0dba443c1298269223a48dc21c42538492041490c9163049e094c0f38d810c064922662c6e11b720bb4684478ba34e029404e86df0dba48dc66e40058f16001412481052432458c2258191234e17fc049874f10d61e543b582c701320c1c09e800d049e09a4167478b93d60924082921922c6112c0c891a70bfe024c3a688690fea36c43c58d46800b0924082921922c6112c0c891a70bfe024c3a7886b0f2a1dac04c809d02ba00146628cdb19c20c1c0a1800d049e09a469dc045010d33866a3815f19d13316002815d13d60924082921922c6112c0c891a70bfe024c3a7886b0f2a1dac04c809d198a0c1c6e681431a86003c0068049049e09a40438d3b07c2333a662c15d13d60924082921922c6112c0c891a70bfe024c3a688690e6e0b1c6d88d4707c2058465e91851ac632d601c8056800b057412481052432458c2258191234e17fc049874f10d61e5416382bf027637346a18e0b000a00e46708d63196a33141274e0b93d61bbc37585611c150bbe2fd860105dd350e0b08d471a86079c137824e9c17469c2258249020a48648b181910bfe024c4f5813b027205743a7886b0f2a1c6c19b80a50142027437786df0dda1b740d98e0b02be384c06d804922260ea420f80330872078c88e801304d20e4c1278daea227036c0814e138dc233e467f854b0e162d5a705c1052432469c19b80a5013a1b7c36e8d5b1a8e48dc19f4dcda48a04124f5c249020a48648b1844b0322469c2ff80930ea6211c40d923919ba37346dc8daf0c6a10c44f54dcda34e48e466e8249020a48648b1844b032217fc049874f10d61e541838e0b049e09a46e64e0b820a02840f182289b9b0b1c6b6c099059d)))) (q (q (ReplayFast.packedGroup 6 0x450c6a88561223944de1f085a122ea36348a18d449bbb01740cf82b7012604ec6ee91369bb71b7436f90cd000a1b841638df106b60dbc6ed4ddd8e9a21a43bf80051bba07066f881c12286152c6a85137800a1b846c6913706b537763aa881d10920adc6ee511f80d21b7c36e913ca22b0014370835f1be907063708df106b6450c1b081c11aa10d4e09c8b2300ea067c02e86e1060e447c1a980ab016e32a21a9cda3056a19dc36e86df219a19fc2e4924101261d343a98869108e1fd43e491150dba1b7c8668e0d00d249040028353058e387c89ec4510192337666e841e858f0f8416343538dc22d7c1118352858f14bc2304075800a1b8403a82c724320d7c6d551339b1a1f1e11b8dbc858f44cc09c80751bfe2c8c00286e1058e1f1c38c82b105760d6c6c3913786de362a3e3c6dd00d21b8413381ed04c609a4920819f00ba024c3a688690e8244d421487c69bff37b46ff513380ea38446d5422f998210946e44075964604e41638075243208bc21090fda43236c41f0924100ba067c2ff8d81812643f43a642c780d2001436e86e1015202d405580b7058e099c01180a708a2372490f8cce80eb04e419b87190dba2c8c0349241033e017437080930e9a21a43a08d810e1644cc131826703da01d409d8b66a26b00d4039407584d2024c3a688690e8201d43e3808514011f1e3e38cb8a2671c2c09c924100ba067c19b871901261d5440e8849045e360c6eec5a10c893606034805d0dba1b846dc826304ce09a40f68d81085200e40398cd485eb02cc05a82f51aa51e2e3a988470f92114c7008e15056e067c183870b069e1e2c1b0911b1b8a0d8c6a9811b1bb9446e04d82d2964713e409c80050dc204146d7911b1645447e3858b66a23b152c5ab41058dba1b84082511b9c2a0c1c88cc70b0dc22d9a889c7210f2d428e21e83931c270f841e34e11800a44ca705c5970c99330605a80ab1981357e6cc82371b9134ee6c882371b81346e6e28cc5846e365209cc6dd0ca204e427c80050dc2116459142f5a286371209cc6dd237204e2176c6dd0dc2019c133802305e904e636e89eb02720ad46af84f9033e0bb402e86dd198a383c06a80b70882024c3a7875110d621643b587950fc204f43288e0f0882027c051809b08b638041f08d3b1a36093a6afc6dd2372357a17ac6f10dda1b74370806704c6099c05381ed05e9357e17686dd02720ad44f586dd1abe19426e6c441016e35d61f084670a5a0f226afc05d09f2383c05b819f0882024c3a888590fc21d3c43587950ed61d344348737009a027c04d845b1c020f8469d824f1a3604f46a4c00300ad34ee0f1801103d20f1c8ff8d949a3705741348d3b0dde1bb421c4cdd804a029a176c6dd13d60bb427c80050dc22c8e1af8df293d7116432842f581860aa2176c3070271092605f80a6839b11548d7413989f21b7c36e813700d2116491b41378dba1b846d7810580ce45741338d9503da08cc6ba40058dba02941248005015602dc0828cad1a7210943288cdc820b04140e68005015602dc1769193027206ac36f86dd0dc20bd45a58b4f13d61c2c09b49eb839a1b8436f82f5169e029400280b7235e04e40d48d1d1c3e2cec25785311c4615545a342f5820a029400280b705da46bc0e680ab232604e40d581a90dbe1b741838d0f1bfe37cc30182f5231a37e217ac1390356029400280b705da04141838df51a3637c2082c0a5020a001405b82ed235e073409c81ab0352486405086df1b5636b46848db91b621c2c61484af1b660fd48f541cd800a02ac05b80a505da464c09c81ab0352041490c86e1097608bc17a8307235e27ac0e6870b164638442578b4496470bb409c80a5000a02ac05b9193039a383c68d8e00839b0bb409c80a5020a46bc4f59219045e06ac25d83070dba1b8430181cd1645346e04c8d5e99db155423b42ed827206ac0d48005016e02ac08292190dbe1b848d382ed1962336c1838b3b169e1c2c25c8d1c99b71b7c36e8d0f1bfe37d466384b9084a04dc6114cb18dbe36ac6848db909721c2c61442eda34e04e40d481ab000a02dc055810524320b1c17a833f060e0bb427c878a85db32a437082ec995333542128e1e8f1738543858d1a867f37d466384f919d90bd66628ca9084a345a163ccbd1b6213e42128dae8273001405a80b31a9204e48ab8d4a8273001405980ab196202dc6aa8425020a48646a391a7067e356a002c1050492029436f86dd000a04e469a90cd0966337209cc0050492041490c91630322029409c82c7035206ac31d878b01261d3c3a9886b108e1dac3ca87ed1036373425986dd0dbe37348668e0b1a420bd406a8143060e336a690cd1d1a4237fa705c6df0da61b746d591731a1236e4385830518c937366898dad1be2348606a830702853436003805685eb343c68a825515450b1e082921905ea469c05280050c7637b415b82c722ae36a217ad1a7020a0b1c002878b0272092490c91630322024c17a91571bda348468686dd0dbe433412481052432458c0c880930e9e21ac3f6874d10d21cdc09c8dcd154637726e6c0a501420e4400383d31ac70f7402b4d21800a376a686c105243236a217ac753108e206c3a7886b0fda1e543b5916303221b7c36e81b305ea050409f800f1a1a0c1c6f88dff219a2a8c6f94d0d8e9e21ac3f6840922e5) (q (ReplayFast.packedGroup 6 0x317e0ce805d01261d4c423881b00ea1b7c33f8677077e17246658d991b461c2c2a08c5f095a0f042cc8d9d178210046d04ccb80ea1b7c6658cdd8b424452665c19d00ba024c3a7886b0fda1e543b580751c3e08bc228878b04ab09542044789833a004403a805d000a116422a845b1c1e366470283930572024c3a7875110d621643b587e107a645dc1e38d1707c6386408e8dda87a71b7470543c390d61fb21c8c067014d004622f807500ba1b7c36e83c3002211041c88d8d1be2067c8668df3235e1c64049874f10d61dac3f68ccb08110e4600883c300ea46bc38c82f30dba1b7c866805d033a024c03a86e119ba0f9c1c883d3060e2d3c385819d00ba01d43a7886b0ed624fc690811d1c450f4e3a7886b0fda01d402e878887230f74028839107a533763a7886b0ed61d344348737033a01d402e8cdd1a870c1c6a4814299bb1b7c03a8ddd045d0bce36f8ddd1c1900461e1807500ba1b7c36e809f087600446f8819f219a116c6f987191bfe024c3a6874f10d221ac3a087ed0812001c66e82f31b55337636e86e1243e098c66e8cc699971b7436f90cd00ea017437786ed001e04fc119815d1ade461421c401188760f0c03a805d0dbe1b74370819d19961c64049874f10d61fb467090cd1ae600445c3878988be1bbc37684091bc245ca008c3c300ea332c21d805d033a1c640498d7319c21d3c435876b0ea6211c40d86dd0dbe43346a28d4307ba1d5440e88490ea221643c480a30722003c008814307ae165c11383490c8935ce3a7886b0f2a1dac0ce805d0c6a08bc12a8d729a8b067421d805d0dbe1b4c36e8d951b461c2c632853f0a96151c182910f1a89350e36f80751a8635cc6eec70b18d135ce3a7886b0fda10ec03a805d081218d22a0c70b0a81350e3a688690e6e3432670c0750dbe1b846c88e0d0e162d3c1838dad04ca08cc6b94ccb833a10ec04f805d0dba1b8422c845b1c02364415c80930e9a1d3c434886b0e821dac3ca87ed0812001c12a8dad243e098c6658cdd84d201ca1e1c07500ba1b7c33f8677077e10fc1f08ce1235e1c642e483c31b1a37fc0cf85a10126317c3a6875110d221643fa87e108ce14c46a143c399c246bc38c83e1087e017400286df0dba0674049875110b21f846a18ddd018a0f0c0348cdc87871d4442c87e10e9e21ac3f68677077e19fc2e4843f00ea01741e18e13222e10248c451199b06487c65c5117887e01d433b83bf0cfe17241e1874f10d61fb402e84091c290f0e36f83930786385488ac70b18bd37768d7875110b21f843a688690fea1cdc49f83e1087e343470985a122ea351249fc45f0dd61bbc2b080750dbe1b846ad822f0a9624fa6a1c3bf078a0f241c883931a5e462470a4ce187c210fc1df807500ba1b7c33f867719c236340cf8d431bfe1c642e485a10126317c3a6875110d221643fa87e108ce14c41e44d43887e01d402e86dd08b237cc1c98d431c16428a6a1c7df1a0b21ac3f6840899cb331c90f8daa99c30f8421f805d033a377438c80930e9a1d3c3a8886910d6216439b876b0fc244546828ce1022a015c00380371c2633fc2d08ce499c3028c03a800519c1341602e819d01261d4c423881b0e9e21ac3b58075026a350c13284b91a0a08cc68351158ea221643f0874d10d21cdc1f0843f1aa1443e683811d1b39377622c819d087e117c02e86ef0dda377404982b50572360c6f0d21f0871377622c843f0dba1d3c3a8886b10b21dac3f081371c16384a6edc0a319c3044c0ce809f00ba1b74370802d019a036c1338143027e0c1c6704137833a01d402e800f0726050c18381369b9b024c393810c9aa3015c00383c49a7703045574d2f8dbe1b74654c069083d2e7688b80a696470ac415d8d86955f013c0534813999e487c6d844bb9b72487c66a433f846e08ec5574139833a017409c42c781360b3a117cdb900ce45746d182331739070615782b91b0d04e606a82f1233901d609c8005164601d411782c7038202cc05580b7067e34ec38e41c180ea04e4591822f058e37fc15b9241033e0174049874d10d21d043fa81c10e3a36f425d834f06a60cfa0e0c139248201740cf8075164608bc1638dff056e024c3a688690fea001488f81c11026001488f86dd0dbe433437786eb0dc2376c1a78d508383001488f805d033e0adc09d81c1102737d48ab8de08383024c3a688690efe1b7436f90cd000a07043e4c0930e9a21a43fa834f87c2118a163c19f00ba0c1c16380b701560014034804f0152029c2288429199d0b1e15a8247069e446492082b501261d3443487f50e821b7436f90cd0dc238346ea87c9058e2d9a3e4cca906a709b489a434fa482024c3a988470f920d4c385834f06c2013c37886ed05a6030488782a705990d4e002911f2482024c3a988470f921d3443487f5009e1b7436f90cd1c1a387c163834f06c234bc049875110b21f8403486df0dba384c1c8911b083d08be591800506a6204c05980b5015602dc19f822f1a77447c8a18d54902701d409c83530dba1b7c59190cd1bba34ec40984212229204e920805d033e37fc15b80930ea221643f0874d10d21fd440985a11b99204e6c688131b15377609c924100ba067c03a83531bfe0adc049874d10d21fd433b86dd0dbe2c8c866867f0b92001437786eb0dc2447c88a8ddb1bba2d7c89b8d519be2) (ReplayFast.packedGroup 6 0x574127826904da09ac0e68cf9199e35e48d780470136021a184d2190dba36c422a86550b62090c6db425584a6338412a8075199608dc1294255839a094c06c82371b31094e06c801100ea001436f86dd0dc2372412a82531baa1c746c3864b1b82059c22982ed1b4e180c5a58c65061208ec1198dbb2356318c17286ed8d2a463a325c71d1b0e375437886df0cfe19dc37686dd0dc20efc2d085c918b62d241198d69048e180c1258dc514ce109415242558022192c129c01101b207346e440d9888203620b3c6df0dba45aa06cce1102ce036403a87552432094c384819d04a91c2636f86dd1bfe37c46d590cd0e11095602e80930ea6211c40d874f10d61dac90c816701b201d409a82550f111d563aa8ce100ea059c11b8ccb867e368a3c4d22719951d5600881670c9701d436f8dbd1bba3752322c0930eaa2074424870b0c890cfe36f8ddc82cf0014370835f01b2004403a805d067e192c90c91af1636116422d819f1c0237c40b38dac8c97036419f91af08b612ce11b8d90867f004436e8dc108b612cc6c3833f0c95036600880750cfe19dc1df80d90f121c746f68c5f8b92317a3c4c19f01b233cc90c878899ff0c1c6654cf38022036403a83bf0cee19fc2e48cdd18be08dc6d14cdd877e19dc33f85c90dbe36f46c38cdd1ba9036606c91ae99c308dc6c640d9833e0362384cdf30c06318206cc0110e12486406c871d0f13094c3c44ccb80ea1f7636f86e1169903660cf80050dc20d7c06c41378972342a06cc4590022017436e813708b21c2490c801100ba1b746d58da7055e0362384c3bf00ea19fc33b87090b921f740ce8dff18bf1b7c36e8c6918c218cc62e47dd80221c243ee8788964736f466b8dd48fbb1c645918dec8f1301743e44709833e0014370835f08b20044899801100ba1b740e080d8826f47f406cc0d901250046384819f000a1b841af8789026e004490c804f00ea001459491af0eae1f745c347579bea37fc064911f0ead1f7636f86e10fb92e1e36f8db91b5636c438580c902092ca649f878b19ae25be6fa84531be11e2e3c58e1f08a6383249fcdb108a636b23c5c45508b638123c4c0050dc20d7c09b8011243201d402e80050f1646bc12980930e9e21ac3f6893f00ba004490c81370f1646bc1298093009e01d400286df0dc21e243eec307169e23ec38580a70192387a3c5c1370022486403a805d000a1f7412980930e9e21ac3f6878b127f36ac6fa8dff223e0c146f9478b80ba024c3a7886b0fda1dac09b80750dbe1b843c48307169e050c385800f1c3e1084204878a8f131d3c43587ed026e004490c807500ba00146d8911f0f1236ba3eec05d08b211547078df51b620e4c15a863b812634143a74137833e384402e813700222ca431d80930e9e21ac3f6921900ea1b7c36e896f127e1f72594c1370022486403a805d0dbe1b744b7825301261d3c43587ed127e36ac6ff83051be62a8e0349236927f04dc0089219009e01d409a80050dbe1b8449f80c5014e23ec4b9870b244d24fe3a988471036004490c80750dbe1b8449f870b169e14fc183854b1a8d25be8d78137800a1b841af8136860b0e4c551424d8dbe1b845a78b470a622cea09bc19f049a004490c813704a601d402e86df0dba024c3a7886b0fda0c143eecdab0da737c46798dfe860b004490c813704a601740498753108e206c3a7886b0ed6093403a8d7304ab486402e86df0da61b74370870b169e319429f83070a96151c8b983051a8e36cc08e8d08849b00440028255033a066c1268d0e84ab004490c813704a609523c4c393081109561f08137002201d402e800501261d4442c87e104aa37fc12686df0dba343c25c8c23079218cc614425580ba024c3a7886b0ed61d34434873707c201d46a1845f21fa0042126c04f045200b408941378022486403a805d08b2116c0cf81371be236b470082b502cf024c3a7886b0ed61e543f68254826f017409b809302ce093415a8dd8849b004490c81671b5104de22c813682cf116404d8011243201740b381370126427c6a682b51a8d059e22f8011243201d402e86ef0dd606d42b081370126152c36f86dd0dc22d1c6298c4d049a0d2c6d541378dba0366705875110b21f843a7886b0ed6428c70981371be5035e00286e106b60dbc8a18d4a8023384400880d71bea032403a80050dbe1b7406c91af1bfe059c6f88051219a1d5e6f980a70dbe1b740338b2912c9059e6ff8d8d0dbe19fc33b83bf02cd036600880d71bea363403a86df0cfe19dc22984551be2172406c8dfe81af035c384d241045f10ec8d741678b92036206bc01100ea001436f8789235e035c6cc8da30e1603244b7810592e6029a06bc19d00ba00443c491af0e32024c03a86df0dc2035c1df8167170e1b7436f90cd077e08bc08291728b3f03241c8422f80a201d400286df0e1625cc05381350de21bbc06480c1018a204c3ee8d5482cf067402e80930e9e21ac3f687950ed601d411782550c69035e38c801100ea1b7c33f86770b920bcc06b80d98b42317206bc74f10d61e543b5819d00ea017436f86d30dba1b8470f822f01920c1c0f48b4b169e05040a1824f16921c243ab80d101b2035c134861f0b3e425467f816722be33523c4c01100ea1b7c37087890e32317c67084531b32387c3858b4f060e36c413282331af1))) (q (ReplayFast.packedGroup 6 0x14236464b8342347468a84bb8c063422203c2f10215073610c86e10dba027c36f800502b600b413385ff07c202dc21d81a5039a32c402f8d808697356c8a88cd4839b17fc05b81cd05ea017c3e442f59b7216846c141cd877e19dc33f85c90bfe02dc12a805f039909566dc8d831a121c2c1788b08849f02dc21d80111a7e0af4127921922c606943e4424f802234fc1df86df0cfe19dc2e48d270b4244540088d3f1a4e16841df86770cfe172415e80b7087606943858997039b024c3a6875110d221643fa87e11ae9035e00880050de21bbc36f86e1039a094c06b8d311bea019489c815b004203741a98011239a34c48df843b08b2116c6f98df107260bd206bc6dd01ae1942126c06300d210e206bc24d039a094c00880050dbe1b8404f843b08b2069412780d71a72383c10c815b00c2345c06684b918522cec1a58254849f00440d2845b0876028c04f81cd04a6001436f86e1049e34d402f82b50432056c0498d13019a1d4442c8761021612ec1788d9081af00440d284590876027c12681cd04a6001436f86e101ae08bc69b805f056a08640ad8d15019a12e46148b3b04ab0d248ce40d781ae48640d2843b0146027c0e68253000a1b7c37082550432056c01680cd0456165c85180750fc60ad44238d090ec618e212ac0d7243200440d2843b039a094c69482b501b1035e00881a508b210ec04f81cd04a6001436f86e101ae36541178d370572017c12a40d7834a10ec04f80050dbe1b7437080d702b600b41338407056a0ae46c14407839a0c2612980d881af00440d2843b039a094c36e8d270572035a126c1cd04a6004400286f10dde1b7c370824d1a6237d4032913902b6008406e83530022473469891bf0e5a10ec22c845b1be60c246f843d380ca44e40ad802101ba0d4e1e980a6849b1b740e68253049a1942129c011000a02cc05580b71aaa333c8a88d38849b00440d2845b08b210ec051809f049a0ad402f81cd000a1b7c37080930ea221643b082530976101c69c821902b60d4c68b44bb8022001436f86e11a6a11b60ad802d0451101e00880050dbe1b8406c8d370432056c68a8353819a18e2129c24d00be0ad40d2843b01261d3c435871b08b6116404f81cd080e0d4c1298e0e880f017c008872d000a1b7c3708d351b2238040ad81e9080e033406e8013006e33d21a9c011034a116421d809f000a1b7c37080d91a6e365412ac21902b6345406682f1156d09360e68011000a1bc437786df0dc2095412692191b6234a422080652272056c06e8353155e0f4e06080c5031d0d4e0088d290432342436f86e100ca00140ad80dd19d200dc396845908b608bc1278309880e0bd61f084b905e7015c1e282eda2921cda082c011000a1b7c36e86e11a6236ac0328104849b46bc12a809f08b2116c126824f045e069415c825284ab02ac05b881284a7018421d801101261d4442c87e101b234e41e9821922ee345a127c011000a1b7c36e86e11a6a04146d6424d8022001436f86dd0dc2349c0828d82845f004400286df0dba1b8469b8daf020b45c40ad40d98dba035e705807580c245f48514011800a1b7c36e8075002202a405a80b701b2035c6608dc900c6109417a81051bda1c743258d871b82114c1768da70c06015411d822f1779041622a8b9c81af036400880b301ad036600880b500ea03640828b2300ba01d4008808d020a03641268dff016e0014129804f0eae25bc05a80ab049e447c6f983050fde21643f080b319b60e4c6a68055078a04742568df8849b0414183800500ea004405a80ab016e036412780a904a61b8436f88fb155e004403a86df0dc20154595846d0499094e0828075002202d405580b701b2093c1298cc71bfe36342128df30c06095408280d91bfe01d400880b5015602dc1278cc7084a37cc30186df0dba015411d8bbd07ee37f212acd8d1bfe1b7c33f86770dba17246f885a118b5094e082807519ae094c082830701b2368c03a8011016a02ac05b80d9049e1b7c370805504762cac1fb8e2684a71b8436f8075020a0c1c06c867f0cee17245a480d90dbe01d436e86e116962d3c3198da304462a6a082c075002202d405580b701b2093c0828cc11b7a37546d3806322ba1c2c6c38cdd1b82004405a80750dbe015411d822f178104160028075002202ac05b80d9016612ec6728105009e48646a38b870e162ca465886df023a30a42568db2820b0044055911901b212ec002807501521b7c129825505e60144385810484ab1b7c33f8677077e16842e4911484a701d400880b5015602dc06c824f0cfe19dc2298c5e849f37246fa8e1f19ae204a06cc1cd01b108be1fb8dd08283453c3ef40d9802202dc05580b51b9237d44098307002201d437786df0dd61b8402a8b2b049a13a42ad40118022490411780118022094c06c91ad23520366129801100ea017436f86dd033e095490c8b1b01261d3c43587ed0282093c06c83090da50366127814101b2067c02e82530022095490c8b1b01261d3c43587ed0e9a21a43a080750e1237d46ff83051be610941a98cc68e1333fc1274309860e1f72127c14104aa486403a8db9067e36aa0a0c0d9033e0174129801104aa486458d80930e9e21ac3ca876b0dba0c240a08df508aa19542d882431bf9050606c807500ba1b7c370830711f6050c0a0800d01a2) (q (ReplayFast.packedGroup 6 0x19aa378c8530cd51bbe426866a8c47210c31140138e52004a369c72300251b4638f80128d9f1c6c00946cd8e2e004a365c0d522a51b2635491028c971a3436846358d1a42b230cc067219d185e34690ae8b2b1a3c2ca46138dba184a115c04f045508b6027822c84cf019c133425f80ce097a130c06704c11856033909286471b8419146118d1a1b22255c6910955140e36f85028bff1b7430b45058dbe1412283c6df0a0d140636f850087ab01441ea4113809a044a043c063010d142636e861489771b7430c44b78dba1842259c68d0d9511b634686ce883f1a3436643258dc20c92190c6e106410556032815482a701940a9415980ca05621edc6df0a110f5e02883d687b301441ec43d3873a42d21dfc04f16dd0e363158706870b15f4019434b8e2a1c1a19fc7ad030f212c3cf4185830e1c140c243098e260cbc84542f5833a0bd48fb81ba85eb0674178920e84cb01441ed4263a3ea1dba129c81d0f95093e1c686f9070908be7f582f11e4508a63e687f2843321a43b441cd819e042a0b3c2a702b703041694137840a4242082c1eb0429024e3a9809281b313a42b240d78192114c053401193760d0c4e540059c22004406c8d310dbe1b84032800502b6008401680d70452363206bc0d70f8e036606b80d9020a48641178137034a1b7436f90cd00d2101400880050dc2073431a81671a6a45cc05a815b00be00bc20f843b08a2024c702874d067e1c2c4348c470fea14b423241cd8dba1b7c03480050dc208640e6815b04a600bc066841f08761144127809300be016c6848cbd22a21d0a127c74d0ea221a442c87f50ec20d3c31c8d16839b00440e64219802208640e6cd2b22c634fc05a844d01261d3443487f5039a0e5c69741cd802234fc2268d2b016a11441a78d38826f11648d7410581ae1b7436f80d9219a101408284b302cd041606b80d9026e1b7436f8069000a1b84082821902b600bc20f81cd08a2345c6cc8e1f05e21c2c25c8ae6826f004400284591a5e00bc88488ce81b3036409b9219049e1b7c3708065000a056c12ac02d228d04de0d280d7026e0954662816684ab036438c80d7020a095422391c504d2018436f86e100ca00140ad80cd22720574129821901261d343a8886910b21d043b08263046e456c0378cb9051a468a131cd0b080e361a12ac34b04c904de06c80d700221cb409b9219049e0864129864b0bfe093c36f86e100ca00140ad80cd04320efc68180110e5a095403080930ea221643b086390976347212acdaf1a2a017c0e0c4b91b9904de0d280d90e32035c08280650432094c36f86e1000a056c06683bf1a060954049875110b21d840e080d901ae1c6408282190dbe1b84032800502b6033412983bf1a0608dc09b42558cee0efc33f85c900c2385468a91890972251209bcdc522b2342c09b80612339094e00280b3016a45bc66041c18c72341a06cc0d9235d041600888ce81b3035c00286df0dc2027c051845b01b2056c01681051b8208dc1148d90820b035c37086dd013e1b7c00280d902b600b4133822f01ba069422a80a3020a08ac2cb85b1038108be8fe8b1b1b4d07063848e1d04863722082c0d708aa357c68d843b01ae07040d284550611036600881a508aa094c22d843b1a5634dc69c8d35055e036206bc0110e5a001436f86dd0dc2035c1178d31239a37fc032815b237e00bc082805f056e180c6f990cd083e37c421d845104a637d41f081a322410416082822f81ae001436f86dd045e098c90c82551546093a131c22f0022001436f86dd0dc20bd41318069219a107c69a802f02b5098e06b822f000a0954131434b8dbe1b84032800502b6033410c80110e5a018422486031b063424178810b0ec6211c3a98093016602ac6a39151197909960d286df0dc20194002815b019a08646dc826500be49043b188470ea60d2c04942f5845e1b7c36e8aa301ae08bc00282f504aa0f4a1a5c0b301560d2a1e9c6770cfe0efc2e48011000a34e469f8d27049e032438585a100ce265405342f581ae069438c822f000a095405b83bf1a06004469f8d271a6e168403a42558de21bbc36f86e107a5093e0088c54845f093c11780a301ae486436980110e5a001469c8d3f223e46d2117c011049e069404f80d70e5a001436f86dd0dc21c6412a878b05ea08640ad802d019a099c49f8603045e433488f8e04845f08bc12984531c010bd669c84531a69095633b80d70cfe0efc2e4824f0022001412a911f1c3e34e46cc85a104321c2c68b84b9187d095600881a501ae1c6404f872d000a1b7c36e86e104c608640ad802d019a099c11780b3015609541a586031aa6454466642558cee19fc1df85c905ea0952131c0110e5a34fc69384b72369093e051809f01ae001436f86e1049e069438e92190bfe11b4131471d849e069406b8719016e10ec04f80050dbe1b7437082630432056c01680cd04ce08bc20290cd22e63644689805f05e21c92117c43b00221cb4117805f01261d4442c876104ca180c6ca84071a29099668e84071b4508be21d809f045e360c684806105e2024c393912684c702dc21d809f00221cb436f86dd0dc234d469f90cd236a34dc132921f04c601846928cad04d2024c01c918100e51c261f080b70876027c03a822f19ee017c01b9120849f035c12781cd01461b4e36f86e1013e) (ReplayFast.packedGroup 6 0x42b684f82faa14f0bec359909f8e66219a849c027002e040a776c06900ce187c3108eed11cd422e23b8438a0f30b648775039804e005c34881029e4700d402b92110f993bb646788e49d3b24ac268897a9cbb235426888e09c4f07540c54e23812a0b3a693cd270e2d387e6ad84989c3b3a740b48e5c9c33057c0b08e389c2b1ea438d827b05d51cd636a861f0c661cd2709c61f049621b48cc830a9c2307e40fd868a9c1f07ac11546cd83ca1b325a7c395169d383622483930b420f2a705c0d51b99381603084470f2538061218ff09bff0ae40d2917a9bfb06bc18e81529bf31a743864df5818a06ac0534df386fa0b326f8c45b07b137b61428de183da097a6eece8300763b426edc3670fa21f4c3d4885f20f137662ec8bd49bab188485e4dd18ba617345e74dc9a11e1ac26e2c56b0b1537068ee907c802708a400942fd818e02fc71f42f785ee197417e4dbd806a01c26ddc4f9081136e60f4806f23d2481a6dbc19b01aa04f26d9c6270c2536c60258593042936be02580329b5b026c3284dab85920cbc317807d054936a60d680e3022535be22b8d6e9b4f06548b3810e9b4706bc18e835a8c0f181c19b82470641368686f87d29b3b14ac8e94d9989d6192a6cac1df0a42157a6c8c2231fcd36362b485869b0f11ec261849a9b0713ac292855e9af31c443834d7589ba352a6b9c2ff083d35be1ce83d49ad3184433c85949abf0b5c3be82e49ab71d8438e4d55836a157a6a9c2d7068635368ea83649a97146c24384aa9a93187467a430f867a0c3a6a3c51d010a05340c64d4589a21aca6a1c2d706860bea304c7190eaa182269fc7bf21be472a69cc25b064d34a62638d29093534de2b984b69a6b1474698c4190a0134be28f814d0a0534ae2ba80329a531d8443286b29a4f201424d4d258d2a1aca690c85d0d6533a628a8ce89a3b134424c4d1b890e140268bc32b0e0d33862878ce09a2b2d041b341d983b2072c0534d1381fa12aa687c0f102e1342e3bd82809a13131c3594d07898e33ca682c25b0c25340e37486570d65340643682d923320c4267fd1dd0d5d33e612d832099ef0b641884cf580c2017c6724cf3a3ba1aca674c05d00b606e40b74ce58ad61822670c47d09f5337618e91c299b7018422487928493018c1244cd78032083a66ac52b21b60cc405380630315333e1ca83f1218d33362d287530de124fe0dd893f00dd332e0238214998f067c0d281a31dd9044625c87e9218a0442662c75d0e8133063478214997b15dc25b4cb9855e0d8c8e78253069932c6292818e8ac713a42aec5630dee1572656c06f127e06f2203c1a1080d205615981e91029233e31288ce82af054c0ab80eb0a0116ee06482ce870b15fc1c245b98b7216ec34543a187420e7c345422f845e40e262fc36f170d316e1c1837b0e0d315622983d4977b03141ba82ca973b435410a4b8781920b4a5b7c0c515452d3e1f983d4969711043c94b49809a06c40534b2b8b2617ca594c3790e0d2c8e39684669637189c2ff4ab790e6015a551c37505a52a6e293870694cf0d5405349cb8ca619444cbc5770bfd265606d811292df06f44a2c071127f461c3c048cf8ae617fa43ec75b0e8921e62bb85c4881b10342304877843204fa43ac74500e121ce39c918700e121c616c830a90df165c2f6486b8a4e12aa434c0310429218622990c690b31dfc0dd885785ca1ea442ac7d106c9214e1f990c690a3043489782268da7043486186d2853b0a7414d8706909b4664436484b8b2e17c2424c3730e0d211e1ca90c6908703d4086875d0eb120f63c9913e8c871ca43214837872a0992419c023041d20c6181835685471bbc3d3429f85461c0c14f482f872a0fcc1de48298c4e1c1a413d0bb0b1520862c983bc8e8f03540c987410e8e086438f813d03760c0c1b08356903f0e541de481d8f36094240dc6290549205603791e904a1204e374878906cd0e6e1cd83990d15203e17c88078f661e9a3ffc69b236d1fce15d91968fdf0144860434f817a0d3a03ac44500e91fb602f920c8fd711048ba430580c20c122a0c44f0a8104e615c81388fd3111c8bb47e180b6484a3dcc6d50f711f7634690b2839b06540e640d780a2035a3edc19502191f6621f8e128f9b016c89a47cb8db646823e4c6db23751f1e023820e8f8b1b5488647b78d1a429a305c6d70c15182636b86088c0f1b5c30346058dae181209ec05d027901ce02d807280ef016c03b425180be094209fc05d027d050e02e814280df016c037440b80c2102a204c061081101c602d8070881f0184207430b8db60c2a27dc6d909f50c4636d8310861f1b6c187430d8db60c32386c6d50e191ec643088508f472184418479f90c21eda3cec861104d1c6e438871a8f2b21c43ce477590e21dd2368c8590da11d6e42c875a8f2721a468046cd90d21b323c5c8690fd51e263ed87d88f0b1f6c3e2477d8fb61ec23bdc7db0f451dbe3ed87928ed71f6c3be47699042207a3b1c82110291d8641088068eaf20843bd4755909620f23a9c84b10651d4642587e88e9f212c41446ef90fa1bba3a6c87d106d1d0e43e882e8e5b1f343ff4729903a2122393c84710351c8e423880e8e3f211c3c2462390d6188a367c86b0d9d1ba643c86e88e3b21dc374471b90de1ba238cc8750dd11c5e43986e88cd7215c335470990aa))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec38e88b11d36018c033802900ca144409d82db0db63d5c72d8eeb04e61ba43c2830d05e2451c7a6484d83be0e3a38ec8c700da0dc413d88b10e3a24c4125861f05b6018c0338517109a226c73a816103be3df244dc61f0a2e1b6c38d885d0d3634244a0471d918e01b413d88b10db601a4033871d124a25ec28b88cf12ea1884374877d11a91c7638e889b112e24aa44dc06d04f61c7445886db0a2e226c34d8ea90e36217435987130982134c48a81df08de159244dc71d112f01a403388cf00c600ac00b86271cc11c76463806d04f6148c285870105b61a6c36d806900ce229c492851d12ba11f409d871d12f6233c2ff89750ace188484a471d85b6187c47247098e121d8424c427b9a3e2602036c8c700c60194036827b0e3a0cc446c471d918e01b438e827b1d321b6c451850d11361ba43be88971152235610491c6912f3a64451850d0db6226c38d885d0d361acc26a83b3112d226e03480670c3e188445588cf115109ee7d4827a912314ac21c427b86e21c7434d86db00c6019c44d851309a21acc42e87a90e36471c13d82711ce91c762a186db00c6019477688910662248472e88d50a261c743b081d30316061428f80ed21f92486198806300ca236629481d3031501b673c806d11aa3a6446e852d11b101b673c8515118e1b6c1b88f3d00da188438d885d128641f4265892092873cf41b888c71cf2145436d806d0c421c6c42e86e90f0a0b6c74c8943061a04ec83e84cb1275250e74c8969069214b44ac43478ca612ea036c69b0a2a1b6c034806300b2019c0328ea50e36217435984cb00da252c467894280db0b6c28a824b1c263d5c7888e75201e0d1c1a2806d088e382a752c06900ce187c4c688cf076e24aa73cc8c706e239e274ec6310e1939e628a84d11cf21d84249815d0db6018c013801701e2040c24d865b0d6638dc70a885c9cf31b6c432871d20fa3bb23e3c85d0f52472a1b8c0051e7a0bfc4d2837112021f1c4634e61887211bc1de4e1985ce35163be88670d651f1e7308029228e0df41b7837f065e018c03388ed0d361f1c70c862d054e07fc8e38e790d1e1c1c3be88b10a52149443389311a8a260273cc15d20722a6c8494e1986de0df43e3832f00c6019c014898d199639e415347c780c601940c288b11956386418387c69cf31a6c30d8629133a39a6102856b0bb64242730c32f00c6019c152829f0c5a42ca72cc5871ca71d3c3d64e4785ae0b9a1b8c3711201347e198806300ca44224b0c0ed03190dc679e8fa906e200a41348017041e347c014914704d2019c7cc8961046e3e9a4b0c06500ce3d14014914706de37cc4b04d1f8052451c134809500ce08cc11e82cf1fa5239e1a487b891c3176c4c6437184d2025416783708f8f018c0328e471c310dc63e387050dee02741b8835f07150dc61348063002e00a41b888e1060e39841078d1e91c309a400b80291cd11f1e79e82690f8e0df44708e79049639644738e529cf300a48a3806700ca3d2c11b8f5491c33ea40ef88e09cc309bc1358e7891cf01a400b80670052084c467899c91c30dc41be8029228e09a40318017041e398447088e7060e080468f48e18db6238477685150402262685c91c691cf09a400b8029041e019c1008efc8f8f0bfc4d28fa90f8e262447388b1195604ec8498e9b9d3225a24b0cefd12c22242473ce9b049608044734e9b80d2019c04f86271cd7272c28448e791ce42bc34d8e991d3a1acc72bc85d0f52471a4c4c269002e00a472b89891cd339641078e529caf09a404a806300ce019472b8e8f1e8a09d41678f549cb3018c032826f04d63962730c269002e00a4107914700c6019c44882011ca63bf41838d1f9cd609b47d647c79f5222c4134801700521f1c107837906d63cf47d48e611cd232ac70c83071a3d39a613480170052083c1bc836b228e424c74c8f9f11b9398613480170052083c09d8d1f8402394a472c24b10991f1e3898fa9000a23943e388b11956092c313899c99b315ac2c34cab80ce3a6c655816102c63a92655ce9b00c6019c719815f1cc1258603180671cd205847b448e580d2005c033802900ca1c1c33986712072330428385ff195623944b089649957005c0148cc100ce22ac4b0c20104963582472c06300ca04ec6558cd902d2347a3e3d0931d3200a413487c7228e2584014914704d20254315862711ca0b3c8864961a1263a6401482690f8e1c4c16d8960931309a4711496184d202543158627059e0e2c19b910d115225844c485111c25443603382031ca642bc1258fa7046e3e62857d0af1155442629281db03153ea604f809d003e01940e98cd49f3f019c1008e531dfa0c1c7cf82371f593bf67d48efd05e23e62881c47d093543f624d847d11b93a6603480650a363a62867c49b218b0b9c7a3c77d1011394e031806700ca394c7a2826d1e8d3a6624385069d1f005c014820e9c8f3a641788e8f1dce05a47234f3d813a009c08945a98b521a2a74cc06300ca3cf474c81691ca9213636d884d06213cfe66082a69d37018c03380651cae3cfc0b48e9a92e725cc1a488dca1830a9485ac09505a542ce00b8029042942be09d8964a14f1b6c38d4ea9933a187c4634e138db6384a70ec98d0c3a267270cc06300ca386470e4e658d36429a70cce191d52058c7324f418f7a1ed270ece1d1e81) (ReplayFast.packedGroup 6 0x28c04b804d08ee15540944e5d92b60f741bc80a3012e12a472e8ced1d4d39760268f9892b70de4028895b09523b341f08ece92b70f74027895b1cba3fb41f290531042447272ec3e112b7014472e9044894f00141ee90af06f2014438086f70a4610b428e84271fa6129c766904520863d7427c812312b6152c7c144a7802a0de4253852b085a00841f081031d9d222634c86b286f3222421683789f3f03547cf488980a2008c4448fcf20d63f248344fcf87c63e4c027802307c2400486782331f9d3b6e11b902a86f30de40268edb07c644f48a09143846e3c6a8a0d0711db544f6027804d20e23c3a76dc051009e013489e8ffd1db63c2a89ec37900a2013489e913f846e3c5a89ec37900a208dc76d902ca2731ac488082e69dc33fbc11b901e9cb7396c7f44edb895e25321bcc379111200141ee8097215e352c5c3842f124a0b3a444c05111123b6c1f38ed891130f8c1f08ee086f3222489e913906f23aa289ec6ff0df21c0c00283dd0146025c23b855f18b62e1a444c889227200141ee80a3012e11dc89c83dd009a42bc2178559026144e6028913907c60f848285139a08e0f9c822488991120dfc754507189722532444c3dd215e001438381210abe22247544f9387c641c2444c3dd1a960dbc89c844b009e01341f083e31f26400479c9065016612e44448da6a2730f746a5805120d20bfc87e507187c20f9483851379ca6163289ac2bf046e3d5a899c32b02a544be1bc8b86a24f463c7235121812e0b3a881c50f220539761ee8051009e0f841f490491fd2208472e4d459a8a472a454c025002a22a288fcf8507c23e0a88ec2331f75446642e87a91c8d445e178905c9f93433c1198fc8a0d701440278ffd07ce3fea7e4cfc907ce3f1a834d06907ce0fa48365069a0d20fac83551158a1e443e42e8803094144361ee8d4a9f3f05847cf51098ae2165287ec0970be618b416750cf8b26332a864c4771dc5171e3d482ea8b87171c33c85c2a15f009400a86910d1e0ef2849d09307d60f8c8245093a08e0f9482b4821804a00544104e999cf23a6281cc021002a05f40814d518b2635427cfc05b006a01c43a287410f4a1e4c110810a9e8705a47cf4e5f9cbe3d0c0b18e669cbf05a40af8e5ea01f106425b4297852e0b2a6d3c2f10572369a806c3930811382e0cd8e0a9fa70284010815512ea441a7d6c85d1f531ea41724fa7840a471a3e3c7c70d693e8610486210b193e7e038887d90fa03d27ccc1b502513bae1968eea9efb18b43834f6988f6126242bc2d710ad3d5e028804f1eab3e8411e8fde9e8b0a8c1724f3f9ca60b92788c5e704293bf61b08ea89ddb0d943c488829b3b0ccc6ce4eeb8a3e05340c44ea9812e0b4a752c51f0e0d3a6e765823b1d753a660278fdb047a3e7273cc23704663eaa73ac051009e39862b885c49cbb08cc7dc4e5b80a2384e11b90189aa3005401182149a97028c04b84769a131bfc79f4ccd8e7a1f8c1f08d50933f43dc1b349978d0a1a240fe499386560c8a4c6c51f031d261e22d83d4897715dc25d4981a20a451a4bac32d212d25ce27c814292cb068c8e7495d812e02541cb804900652566159822692a3039c089494b8666062c65880dd220d250e34c869b15c5250620285049023013c1158029014d05be408816e92631b841948706924b1c4c86449218ad6161232dc65b0cba433a48ac5250ac123960d5839091b31a5435748d58cca162a461c6f70dea104c21c43b5866618bc04282a4874f0e9c1da80328507188410182c30505208e1a183668c9f137c6a544e180d2019c4cb422f845e2404036837109c2193a3b7c82d0ede0912270c7110db60cbc034806711da264c16d82230d4a230c4c688230ad218a446c85091156107c31885ed09c233344a8847b1261208e4c689931c3a235441182051b1923564c9899d0ade1a9411187430b4a18cc4d548c380c6019c31682a5054e0afc0ff91d9238d193e014914706e2027c0348067118617ac467864f11da264c4ce822311933f547f586031fe5230e1178029228e0dc447689931183088c7f8422f845e172c1b889930baa175c4d2891b09da185a117c90106e23cf404e88c10d520d7c0149147013e01a403389a511da26ac11785db0692263480688cf133a194430190409183172c480806d065e0dc4031806711562694476869b0bbe176c48d898d0c5a0a9c0ff91c707661df4498895110ce342245bc6a911571c4425948a78e2e437c17242738e22139420f406d92020dc447682730e2601b445384eb083e236446185f5013e027435488c10caa0d7c464863306924102453c3710e26347c04e8067114e2394455824b06be22dc1a4900c914f0dc438988a7027613ac20f88d911aa092c4a58535133d235603380651ead22a631583bc914f0dc438988d5114e092c45488e59146236604f806900ce19e43548346915301a403289650a3222a246ac71312e6146403480651153141c33d88a2914f0274033835f2019228e275841e80db01b44d2489b8d4a15bc84a427380da2694034806504e61474282427384e624ec4a0852f12b11c76159879284e709cc38e895d0a6a261a38ec52d12d109ee014914684e70dc474c82730a3a1c44259841f07fe00ac00b83bd013e025403480630c56422a139c06900ca19ec1ed406d91da3cf41b888c700da)) (q (ReplayFast.packedGroup 6 0xde405980ed00a2013c026812902560c5c25f8ffb1e623d944058db7060601bc1b0836f05ea4172037c037009a0144798804f1ff602cc050809704663f1c16582931bda09a4743901500de452c3a3905c9017065406780b30eda08643d28233080e073416b8858897f1304442837901660f741f488a50a86137c2758899113a22cc0cc844108f61a640de86af0f061dfc42e885b0f4a1e4c401880b093212fc28781cd114208844194317910a0de405983dd014200840aa831707d220cc59588a50a860664220883c90670144002804f1b1e20cc7ff4b2b814200840aa82b91d2a01440028def20c220ce28e86c71d250c5e01080a102a60c0c028804f1ff60c5c15c82b320ba37f480a431780a2013c7fd80b3006e005401182331f8e083c1348293050a3a1c6dc901482ff1d441bc8051009e05740b4817f1ff63a1c4199185062d20ce028804f052f3b6c7fd417f86f205a4028800507ba013c02683e707d205fc6888f211e1639347998f35086a1b1c749913e82ff00840ae80a106f20fa414b815502d205fc3a88051000a0f7404b804f002a20cc8358d8f1fd239cc7ff86c70a3a021c749843716563a9c6d34b2b80a2013c002851d1b1e1b1c7498b2b054120ce1bc80a102ba00841f4829702aa0f9c0b48051000a0f744198e7d1d16332474486c70a3a3a4c73d48bf8a3a10e2419c0a1004205541bc80ed012e013400a80870c5e20cc094851d000a0f748578eaa906710a445f80a10042054c1818051195a11044194cad80c208dc81448bf80a2008415682b9056640946fe900a9067025c00a808704d2065406780b300a245143929183046e369c10f8ea7240e402a14bc15f00a200140278d331cbe3d447ae8435086e3aac11b8f5882ff1d4437c87050ac21d441bc803702fe01ac0b488bf195a152c02780511ff639b411b8833052240aa0bfc751111a05fc1bc80ed00a20a5c0c28e5f1d0e22962a588a4852f1c1437f86f90e0600147488da716520a5a736c051009e3fec18bc2331f8d05fe028804f02fe0c5c7398e6d1cf708dc73d4e6d809e014473987050dfe1c0c002809716520b2c11982911cd922361bc80ed009a04a218bc37902d205fc45f8703006e02840288021195a152c757815306560c5c4468e8520293abe02780511ff6025c1998331046e0b2c8154cad832a02cc04b8cad114a09a419882cb1066369a45fc37900a201347908f311c9a152c45f417f8142025c010801502fe44cc04348bf8e060144026802302d22294196833304be22fc7898e8584da09bc742475183320f7405180970ea211da756c7a5019e073410f86d09d0b1c1437f8051000a20cc7598fae852f025c14b4da7a26a014475f47519d0a10c41bc845f01da01346d38cb11d5a04ac26084eb113a22cc34c85df0d5e218c3a883ec9b4f0de405980370f02461c75780711b4d3afe7ab8eb784663eba419c01510653ace04b8b290595369e38286ff0e060144002804f1cfa39cc11b8da71cf53abe050809700a2013c010815d02d2397c7398153046e0ca41958eae9d0b150c1bc80b30142025c0288021037a070c0ae816906c210c472f81531d5a0cac18a8e8506c63abe1658e7a9d5b02840ae802100a20de42188e5f02aa14640b480ed085e01340288cc9000a1c1c2a9812a9d3f05a474f4ea7812e005414680869d47017c0f486ce9d3f02b40384e9781ea1d6c3b6496f82d225ba748c01500460a741074e5d807602b47a14da796522e1a4adc27500e524de2aa8d4a894f218c35a4379894e0de4092895b0896129c1ee90af06f2028404b804f000a397474f85231d22068c25c8e9707ca3b8c761842f084210c42aa85531dbe390c757870700c202ac49b82371b4e3a8c7658ed5062a2ca41688d9d02ad3a5e1bc84a71d2e3a7a750c2371c693a5e1ee90af0a461b1c74b83dd0be6164c750804f046e08f47584ea1809e3aec1198eb29d2f0014749d0fd1d553a46291800507ba42bc0268e97085e154c3838e91225e3a4a748c04d009e08dc7484e9f9cba00144ad844b094e0f748578379009e01341f28e9f1a963a5c76081a31d4238fc21a84371d5608dc7644ea1800a0f748578d4b0d8e3a9c76490fd1d423aae7548b2986fe2ca2750c04f1d82013474b80a1004214ac28e812702aa3ab449b8ea09d4f013c11b8ec09d3f028c04b90c89cbb0f844ad472b8e5611924adc4a706f201444ad8e5d1db201441f48edd0d8e013c75f83dd0be6164c1198eb69d2b0dbc7544e5d894e04941bc4cb9849641d2398c7310d69256e253837907ba4434092854f00a20014857842f0aa61c1c2aa8eab00a2013474a80b30346013c75f8543014210842188ed71c7601842238035126e3a7c4ad815702ba25ba4adc0510166013474a804f1d7e025c181832906560c541688ed31d8e0bc465c493781663e7a253c3dd215e0de4051809700a20134253895b085e39742108431126e3b3479090431cfa068c2238ea708ed3b3e3be82ea9d4f0144055804f1fd2013479080050aaa154c7c1870720723e7c7ae493792b60f7472e84a7000a0de40518097009a0f947538ecf1e5212e449b84769d9f3a9c1f2895b07ba3974253800506f2013c02688211a9624dc25c8f0704663bfa49bc421085e42bc26085530e0e40e42758505123a254c49b91150d693a9e4ad83dd06f2) (q (ReplayFast.packedGroup 6 0x35e244dc2d71135399e67b90f1238d398e2b786330c15397e19e8b429cb717242e085e5218d23663b0886511b1394623784e70ab534a607886991a51393e88c907c9c9b20243be8e469c97345483e4e4993fe03c460c4def834e029a6f6c71b10ba30ea6ecc33d0f95374636a871b10ba23626e2d0e105d536e606e8102976f133c26884c3176d369e4fd8d878c3a27ca6c1c61d18e135461a487c923f61c326a7c61d1811182636b861d0c11352e33482e69a031b6c68046098ad618226a3c6d50d2a33ca69bd1dd0d6934261808de2929714944a547ff8db61ffa10fc5cd043d1d1e0568746999b1bec6844973816e3332460c5d51181256e05981bc8223068c088434f88860d3a03ac0b700e9109e3148426807b00f44ad419f833e25ca699c1d51b0534462e68dd89a170cb46a347ed856a1fb23f5c0bb0fd50c1622283048a8306942a047e1806a1f82595c51f165524f628d893c90eb012c43a4cf580763a7a44bc523112d32b630e8dc484e70bfc1394bd18a26361a3e6c0ab0f991ede38787b6979b189469b4b2b829a1412551c14d136b140c34490ca92df017402f8cf687170afc1c5495984120a0249fc1db122924f60a68832926f18ac4c5861b00b6017c31786271336231467a82091a162102491c5d1040618846c648b3805a006410a48a98ae618942ca48a5932a04ca450c1e912b12276023810291331484255488da1960a1486948879f2641a2442cbd11ba22f3243ac2850b2621660f682129067121c28148218d160e6c2bd803290170d7c1ae832921951b362d78986851f07cc130428b8b26012c10985f305160a3c360842d0e0d18e67aa82371d6d18662d8822c8aa7189c2be8417096d153e10082051369109e12d82a086f344141154299808a021a10fc6970ad204da10ec21d1246132c48e421d89a2131c49e406f843a1864037804d009e0f8c78783dd000a0f8479c821f2285087630c821d00de0a641bc83dd0146025c23b83e1009a049c77c43798532013430c8005043a01bc1bc83dd009e00dc1f083e5215e154c2138d4b1e1a3cec3638e930a9d109e1ee90af000a1c0437b851d1fa610b429383dd009e01347868f3b1c9e3bbc213882100b63a7c0688f370d9a3c022a9c43507ba028c04b847707ba42bc1f0804d000a013c78684371d56153e11b8f18862b14ac0c742998c320874037837907ba202c14c90af0a9e154c002842f0e0d0a662aa829903320134050819f034a3b9c77a83150c710a661f28555009a0f7402788331de23bec14c82371de520ce1f283dd1066013402784311ca2392414c82371c9520ce05980370a8625ba405c3dd00de1864026804f07c20f9479d8f0d09be20841198f008e931d2435a47518a1e11f424c474990ba0886287847d04411d1e01d896e8d9b1d041c986cc8d9f22a421c463986d60d6a30cd07100dd12fe23b83178a9e0c5a1bdc3130c310d360ca80b91b990c5e2a9870685eb02b449f4299800a028c04b86c7170e43f423b85f3059e153c34789248443200c24c421d843a02d4055806f07c2088480e84311ced088610e80b3015601bc1f183dd0146025c11084770862398c2aa8e808443014403783e1043a02ac73f80b3223e377c002809705a60b3c1c1837b053210d4383421d80de0f941f0804f043a3fb482982331aa23eea10ec00507ba087410f8d511d31087e21790af0146025c5c38477059e10b4492421d80de0f9410e8421209d087603783e506f2013c7f88237204208cc7df804d1e52033c0289093006e0f740308445072608743af89371f0e07340ca8ead044245ea10ec04d1e52013c7f880970d9e3a8c10f821d20261c94142819503420b2c7c38375207d0a5e026812e82ff068c31c406f82fe0bd40bf8379009a014479080cf07ba01bc14b8937208a02dc0d18441062e025c5514317809a0144790804f1fd240dc15c82f1110e1c9214bc379009a05fc076812e82ff01bc028817f062e0a5c81683eb205e01440278fdf046635447d74297862e01bc028804f069a0a5c1f58407846e3ffa14bc051009e0a5a1a6c17f1aa2369a18bc12700dd0a5e11b8ffc82ff0df4754406f86f201440378f8302fe3e0414b9121053201446a78005086a3aaa14bc051006e399c055829710ea0a5c028804d1dee033c0278f79006e0f743ad823301ea08ec7b7849310423e4214bc0511cce013477b80cf009e3de405080970042057472f815306060c5c7c481a105720bc420387650466094c7b7834d06c20b2c1348285052e3dfa18bc0210142054c181809700a20dbc6fe8f7f24760a5e02780511ef207a415980ab240e1e6c3a487cc82ff01bc0278051046e3de2037c051009e01343a8817f00de0a5c0ca913f1e150a5e028804f052e0de4059803707ba0144027804d07d2152c0de87830eb6369c25f82371e160c5c7ff44bf80a201348178f17062f2084067849301e90bd6028804f1cb501be446806f06f203b404b82f506de367416542f587ba0de40bf82f507d21d4403784bf07ce1d1c0678efd062d12fe028800507ba013c8358d8f097e3ffa3a3c051000a01346888f331e6a12fe363852b1d250c5e059803700a206548fc81bb05e21e0c11990610eb63f0c07a849310410bd60bf875106f20144027804d208a3fec79880cf1d520d841b7911723f101be15f817f0ea2) (ReplayFast.packedGroup 6 0xdcc5d38baf0d26356a5d7c58f17912e9e032801f23a92e965d38bb7174a2eba6adc38101da0edc8f191eb235a46f460c85131ab547ae1db86b310ba200c73b8bf50a5a2fa273bc5131ced478e1c080ed076e3204359885d10062ffc24e86691c313b261dd83ab1d9146de6d481309d930cb47648131009a36a48ea4ec986aa265409843818c560eec196838108ba47848cd8ec906e60c8434382df041e1652764c52b065a46da22ec1fb04c10e06196852b238247841dd83af0756466c8f1838106e606240c7814500f610a421891eb0cfa1aac2d685b3064211747648260a3d7163c1db8bc9979217c28f1c32d0a5647848dbc3b7075e13bc8f14bc9a36e47340108491179146de0168491236d47a68e183209d93008c0534bc98d1e46dc8bb90bf009e014432885c8974f2e9c7648bc8a3cf14345fb51e383a606246d4812c974f2f9460084cd174d478638a919a985f0194014915897932f242628c2e975f2fac2648baea3bb1a548a651db8a6214bc61251d9835606228eac323064a019c8e151d380ca019c19251cd865a470c019814922b1245e03789169f1715242a38f8a9f1b3e342a59064a3870b7c1708032a3830194031818ca37f074409551bd8db21b5c6314d0390ce340a8ddc0c308ed2b7634c869b15b946de34786e105be15d434551b5993a187c54851af98c2187c53551ad9936187c54751ab8bc211b28d4c61f1429445607e9114894719ec25186109ddb3bb438651a784020b928d1c61f14ed46862e285c1233f116c863519b8d1e18ac4ba51979de60d0c77651938a6a30b280ac6d50db231924b0c06908ae405405342818e2e1c6486f818705d20a040358960a31b03b40da8188a31713b431a518984023ff28c0c6d9220145fe3e88368a2c306e48b0817297e7144c2868bf2a2ef1b8401982df104145d613a82eaa2e7322c2ec8bd89e731a5479c517198c214b42978c42a2df322c3108a88a2db1a64679516b98764246848885d0cce3ea28b4c65d1e7d021e0208086a2cf29a42968a5aa2c72a343108c8ea2c31ddc3b590df0dd2198c1734d8d9ca63632413c209104d3cc62978f30a2bf29b48008af0a2bb08246af515b8a6a14bc617515984c2432a8abcdc11609455657a850d15d5454e11b8feca2a313545d9514d8d2e1a6461f4b4183722d028a5c6870641450e3ce858aa283423c357513f81da391a89ec5d9212141ae1e985c29c9741ac65645458a8a392a891c1b9104518163198605224637e289acc0d1eb2294a899d0df1ff92b2e565850d1599449e524850d14953de62868f788e5f1cbc35851218686215a88fc61d1b922482805c2bf2015445e2418beaa17742ec490511583a6063a84dd10d18ca2a3464f8c7f0db2188410484d1213541de3be9076a21b143c2898c4c92eb1b844ba510188fa387a690c2d7109e348287fc5351855235646a909498a7143c2898c529863131c61850fd83723aba869c4d115e93d661048f58a19f19b433885bea19305541ae8324a18b43142504f9981e2145c7cc8cac9d6f131423d8eb69387144c4e150af85ae1a943774d2b8b2a0eec6955093866e43fa838cef717f541ae72982eaa0d30cb428e8411029a2a8c2818689064610a4130818b202a008c4724e4d9c9a2f42827c47b20873adc72350399ffa1eb43a78caca05708247aacf5520f940a61048fad85ae3eb43594fcf8dc23f3a812c6b310ba20946564fcf865a05347e7501580f607440c5500b836a0da2800c2091ffb0b5c1724aa38a3e0cb45514ecf9d9e1ba27fdc3291af13f4e26384d1185518162b786330c093f3e28186730e0d357e6af86e89f9313447e3c0f11d7d3f0e72982e89f3320ac416877d0ec23e641744f9f89a23afe32d8ebe9d5f0d0c7574f998cd2127a7c9c4ef1fdd3e4672391010d5d3e2634b85d5224d3e0e3d982f89f03123c0a885029eff131c4ef46618f5e1df43b086e90cc2127a6a5c0f11a96127a6adcd5b09413de616b848321293d960d381ab06493d7618081289eb31b5c2b5861d1eaf42ec2c34f5585ae3eb27a1c6091315345e3708d169e77472c17382d7153d3ce634c8c42984731342658c229e6f171c3594f358f3a32b2799c0a506b93cc62988c209e330cbc6bc4e4b8686392a789c9a712fa14c44a64f0f805a099a76cc0a51db13c3609a8cf69e17134468e86b49e0311ec3d84efd866e0be2771c471014d00960128ee29df71a3438787069df3485c3594ef789962f9a672c61d19c93bd60768d9c9de71a841a1870c9de3071c0534eef81da04d40c64ee7828a062a771c0a31951347642e88031a393aae36b856f0d2e213c7554edf88f6309276ed0f110e13b6e36d90788ddb1bb48e541fb83f607b42ca4ed984ce00c46544ed789062fa276ac4d109a62f12766c4c709a62ed2764c4d3178d3b1e879870c9d8306b407181549d7f443c3594eb79e8e126a759c0c708ed3abe3d58e469d5b1b546f64eab90ba1ac2753c1b902e53a8e6ad849e9d3f1aa42df4e9993f603c46094e958f4e0b92749c63317a93a463198c789d1718cc6074e898a5e14c45f14ba5899613545d245c78b8e2172743c0f10372391c6d083689b0302f46c04e858c3a39a209bc5db026d2d061b48b410d6134a623d8d289cfb007410a4e7b8cda1c1a73bc4d1094139ce45281309cdb0b241544d798d1a)))) (q (q (ReplayFast.packedGroup 6 0x8245bb856b161a19a45fccf3f19592dde5658aed184640a2586cf4515dd2bce5658ac9239a29542658cf2959348442658c2315b61b5c8ae42a384120b5c15147b195e609cc28686d909e22a2c5648b0d0412297c24187b095932a2c332856b15923102586c50d0db213c45458717226647e2579c28104e624f46334acb8d321a6c56d49b58a1a2b2c2a28b7691ab348450c4719850209cc46a901517f226d484d861d0e321d3c90c921f14dd26d65fc8a53182e176c7ac48d58502009460d851309a223545469163240523565798c1a850309cc0128c9104e632041398a8f136a0a0416a851304e62a2c64f8ec8850326d41398a8b05022c3446a852f18c523562b5827315162c342898c9f04121c643a7852f15e20b5c35088d4961b144c64f82090dd21df47fe8b148503144c5458c9f15e62c34104828095e70cb40a690cb048e144c579522da0022c52915c6891a5d2a2e310861d151526d61398c188503147c0a682d7065a0a0412389b4a44f400416b86a10f4e1bbc23c8d2ea44b0094638522184e6324290fc2091959486e3a58460a43313442899180a4231884901c2090cb946ce3c58740894f1d3c2534cd999b21ad289ac2d70a1e46ca812c6211b81348634d8d20959346f43d8856b0a5a318a3d8c7170f6244d244dca471592226c5f14e4ba04a125c7254a7394e6141a847c6210c3a293266cd08f19b147e657291358a5a2bc2780cf47093d18167808a7684e709cc0128c7104e6181463d4f4585ae3d12629cc53180518161398605226a29da8fbcc4f0a1e2ffa89ac56b0dae3c0657d8c4f185a3a4610482d709060a8e35382a31ff9319635382d7054530a6040831494e7147c0a6832d082a47dc8e14605829a0cb490d86049157008c90c80a68c0b05341968d2f0d1230bc30290e28ef73a446414605829a0cb4697868921960a3c1238323066e147c24686850cf609cc30e80a5038e480c0c5850500d6101467288410ef6256453d860514e5226e286915c84e70094139921f242109ce8fc827323f222ac90f91e104e61c44346889b0c3625d244dc89b0daa1c5c86f852f15da4004534489b8daa187438b852f21be15ac44d86d517ea3c045774af38c12101459548aba3f200944558af304e714a41394af3a02a45bc5798c650a5a310a579cbf915e51ec616b86a70f612fe6289850d17f12bce2b58717242630a45798bf91e030b5c3538f00915747e40128d2f08f219ec243814d0a3e32744558513183522ae36b868d0e2224c430d832d0e2e201417f81d3083e22ac0c484c10b9603b424d9134a43f47e4196814d243734bc34490db8646432c8ac802306aa053486d8391243310445955217826a0622139c2730cf648228b7d16f0c3e187454051f9a3f2476c8fc921598d2484e2968c46a4233cc4649520f84120a02565c513159548362899126a1e743cc7fe520981fa139425552038ca2396a8ffc50d18ad478e10291e2a3fb144c60451f9865a0534697868923f246da8fdc513149d42ee36b90baa3f30534196851f038e062c2148504a3ef03ec040818ca3eb147c0a6832d236e071c28291eb8856062a8f0c51323c12fc6289850d17e1478e7fe8e5319b1473636c86d714d145c616b90d58412421679f8cd8a0d3088c2d24ee3822e046c0c4446988d23b8a764c209114d2f261048a6a975f012c10748db8d664214386445d8cfa117244dcadb2312295230bc4ed05fe185a22ec2ff1155009601290d508b921b626784c317691b3e8c48a408c0f4624535445d8d9e181c5e490690c0e3b241d783b7202a0eec5d7886d00ca226c1d581450c5645c422e86872386165446d81ff1abd1176315845d065a0d74190489b8a1a14bc60d847d2302133c563889b17ad45c61db851317e941a68b88ec8979300943548e750ae20cb431583bb179216540a2835d20d1181e3678606a36f0d741914607804a466c36186c10a56179c3158381239a178476483b7065a0eec30383ab1e26470a303c60710db46d429791ae8c0f478c3038a910e9b14bc5354607859a181c5d091b717bd181e36b851310da1d34303852f18b9478e8f08a4f18361b5c436874d0c0e303a8f0c50d17e9473676483b7004a466c3618c130d82179c1668a8917362f648dbc2c3099e407a764c0251d924356388919a9d93320c8db8ec9175f2f24050835d175d3b2601291b71d9231ec36b91a30e3621fc2f08e91175e0cdc6fc8c789d9343543678ec8979314ac31583af07760e045e451b7829a464e62791931905438e1ae90e2993f1b5436b8c9e9a0f0b5c87747358d32341a303c7350c6615bc30350d5876e2ffa80ac6d720291976681877d05ca198c32e8cf297930cb45e4862b0b2a0eac86a91cca17f304c30f8a4ea117300c26a8bb0a0d3487410782df06413b262878c4e9ab71cc424e4cd585ae1a6c17c4bc98d0e15d48ac4bb78a26143c6284baf865a0c8c19282df04c12e9e1618364804b0094367d06916550e060318069012a027c8454025876e0ebc277919b175e47841c0802506e62eda012c3bb075e0eac295862b076e0cb45d3845d06420c9416f82e1238605ec85f8097004a11dc3674bb783a62edc0268130976f074c5db8065013a027c66a4bb787760eac315832d08ba470c8db90ca975f0edc1d78ba509de0eec1d5919b065a47841c081d31d92) (q (ReplayFast.packedGroup 6 0x173c64b43a5885e156a1a5c3a506962a248158b0a874b1b8401285250f621c4c19684730cea1c1c16a868903b60d2c3a7856b0dae0e9442e8943109e197476b8bf48cbb11f476f44738f6211cc2b586d70696226c32e8a6b08fa348450a465d88e6197444d438b866e0e2a3d8c34b0f6224ac16a916f245624a4413850f11a924ae495834b12b2187436b865d14d6143c504465d8c3a082432e8f550a1e2bba4acd22b0f6124ae1a587b105aa293c30e82090bb6421246aca4d20562b4a3d8c7b122de0d2c4a190151136256446a892b18c12566535892b8a1e33ca46ad0150412392c679489b9286293c1048fad15a91ec68b7834b004a1494196814d0646432c3d88337048e01ac44d88d51256349442e89b50f2a2564544492b9522327462382090d32392a46acd4724062a4244dcb7d1836293c1048695113522ae36a86d7182d10ae1a18364874b250c359434b874a10ac1a5474f865a05348f5850686972a2c16a8c9f054648ac140856b19350a061a582810a1e1c5c84a90df0e9e48b454942a3993e294460a8ad7054630742b592268697309c23d834a854746f45f58a51182a2b5c5fb8483054510ae2158025065a14943708efb0c36304c455901518c2143c880442b804a0cb429286e11df6186c16a88d5085624ac535820917f124ae287918091ab22ac5278bf50ad61b5c5f48e9115a922ae012842b865a14943708efb0d120534283842b1c4d20ee8b88ad8900b082454747b1804a14941968e2689e708243508d5f20020b5c3be84f30cd50e963028c9b19420e94633853518890e9660c80250a4a0cb40a690cb048e0e940e58d2f1656062423c840501da339441d880509391d3e34f86a115c91c662928fce8c0b162c01244e78d52139a2c5c70f1a6511ae235856489cf1c3c27385e50c2111ce196814d21b50e961968c2f004a05348ac90dd11550a8e2b582a286972bc4632915e81b311bc06c428188fa445a139c47308d6029a09bcc2b099a09ca012c137004a4892139c3ad1785009609b8273004a0a04646834b099630ca1a5c02504e604dc1408c8d14fe2c04170c2011ea90a061408137004a0b8449e91fe85030094170916f127a0a0409b834b099613541d68bb286971b5c1a5852d1b822b7a170c137004a47f4170434b8dae299430f8dc115d50b86012813705020b8436b916f22ae37042988ade85c33f4c77b4281804a488409bc27306961a2416a82df05c204dc1408c7d14ea2be410482e50efa219c2c585290d3625ec4bc8f550d6213042ec84ab074a2f122c5c13706960a0453a862115f22ff463f86d522ba48ac88642818e321814140856b0c3a04dc2c58a0d14c628b452b458b8b162bea38cc34b065a0534140868912d91816139813719010a06140813714be1c6209bc34b0d121d3c29481370982344a09bc74f026e0d2c3d8860511aa1434494caed205629a246ac34b026e1d3c3d8860505aa00948b788279a061df41728209239a2b2a302c52905aa1a24196814d0a0e18140768f391c311d3e09b834b0d120a043a784d1211e24ac5698c171252293436a915d0a162fcc0a68a728e9f0a0409b8f390e9e297c8b390150c424574587896115d91d3e2898ad3205229322e6c2091f8632b21d2c101074a00ca09bc96b0c3a0d2c3448d2f0e9e173451d856b0c3a1b5c09b8a61090623522e6ca5514de132c2e6474f8ad6187436b88270a1a1d3a52fd22b069525b628f8b0c92d709cc2b5861d0dae0d2c4b58a1714be1a9c9158f7914d925ae13982810ad6187436b834b05c20b7c10491430e2e14345bb896d12d60ee41d4803296ef0d2c34482810a520cb40a68b0d8a0e03f4302c529085206321a5c34b0c0a31ea579d1690b0d12263428489234128b624186d71a4213341d68a3c8c0b15ac36b8a2d127a0d2c3024a2d869628b453a82090c420a0463f86950bb645aa564c61d0dae2b22516c28106962b747424719948e187436b8a7b18a62b2209bc695026d0d2e38c87b1145a132c1a5850d0db2296c310915d15c11c661a5852f0e3128ee26a84cb1476250238cc7b1145a1354265834b0a1a1b6438c8af314770eb451d4af38c3a2b261048f350e2d25862868960945b28b41a587b1004a2b22565cdc114252b2628686d92422296c8b7916c945b0d2c3d8861d0a1a28b430e9202945b1b64504d16d1b822822253c4a70b0d25863108d4686971ec4012834b127a45bc56586950b9a39a461145cd8d2a28b4534902915d90d2e1a587b10e3217344b086d5148e2fcc534902515d9291e30e8a2c8b9b1ec438c832d029a0c8c8ac90cb00461734523853114b5291e012916f145b1a5473445cd851e091c1aa83371a5e1a1433d86950b9a144c609802522de39a24dac85d107215124b0c4cb09a22f8a4a0c4cb09a2291a44dcddb231a3cda2e6c2090c42147c0a686950daa0cb490787170e36199c3ce887f0a62161c38685050b9a18c44b085c9187915164a08ce486971ec4565834b127a226c5348a2d1416295430e84cb0a8a2bca44dcb770e9f15ac57787358c42162a1a5cacb0daa1ec41a5874f14d2292452a861d0a261cd23a7c6d50c422b2428989b50996226a1a5c273065a1b840a6851f1a5e0c8c8db8673035614140c5842b0695162e10482d705ca1eb43a7858a95971c643d8893d235e2bcc3728a6b1596) (ReplayFast.packedGroup 6 0x11141e35095806a015a5f2c52117c942462909090861b0b6c186509189be15923c0d14f0f0128ee018802f1475423e199862912f13e3638785649f173e2c7c6508b8ae217842ca508783e6451a820c457073a0992815d11b0ca539e63128e78a053113c323502588320f6a579d0250cb22bca812d0910d613f3e0788fc38a2e3afa7d6c43d08c5085e02582169f3f03b444c48d988f6131c46c849a9ef31b743138d789eb32d441a48af4840f081c8e34f458a221c6a79fc04b16293ce62638cf91a49201e35088069def13e47a64ef18b42166c8244edf834e054a76bc62f05993b562db8b4e984f00dc068815f016604fc61380569d8f0994018822a9d23068c2578b0e9d1311141c983c4998b03440c9813e92b715240cc895a839b33d466281cc9d0b183c3284e798ae6184a73acddb0fa120ce28d88329cdb3d1c5e84e698d323512728c5771305392e78d84b92059389e2898f9e9c2b411c2ce8fee844b08942d24e0ba082168481b4d138a52344a6edc7bd1a8d370628e85029b2b03c47234d4785b20c326a1c2db05f134ce09a87c892f73bcc4bd90d69a2b1b6c16c86ee9a0b12e41794d0385b60ce417c4cf990ba200c7b44ce5865633e266bc98304b6452a4c1c6291a0924ce10e89330986260a2dec5bd045532b62918e50991b14a4904493f8e2624fa490c61d1241109e1958426807b02bc01e44f38a3e13ca60ac62d18292d8e36a8b6285170ff414549738e2636523edc195161d0bce4b983e121861f6c007800305e531fe02e8e0a98fb31f413cc6e304f238548bf4c7d8e361c5c3e890df22ea0da2632c2c9014d318e07891ca98a743848e54c5189be22625fecd150d612eae76a8bab09aa2ff2620c0791cd930be25c9046984f453c39c4c238662076c6584c1d890e122c8834c178a5203f48e04c158aea082c2ca4bf983f6099a565cacb17452fde1198fe697e700cc0a491d497df0d0c3974beb83aa2f9626f855e97c706ac8db4be1867a3b1c8e34bdb849609fa5b6cd5506cd0a8e15184c709a62db25b5c2d916d52f2e07e864e96c71b6c36b8b62978b09ac4384bc18e163eda5dcc06500ce432a5d8c6f9031d2ebe883818a962b01a458a4b7786860cf45014b6b867a0c32279c14b09e5290e2b985950096290a593c1ef175d2c660168cd6962b0e5c0194b0f819e0432586c60304a12bc68ad8c270a6231423d5c7ab05c913de3de884f09ee0c32576d035046e400a575c6a11a852b5e25c8e0a95972da419c8b1495930cf41b34abf860204ba55dd03d0e164162403cffd100e350a53fc695215a3492504ca0914fd2a5619e8a94955b00dc02b4a3f947e39e47ce4a9384020b0c13e4a7984020912528c201238d28e651e84d11471290e2b985ff243a1652267ca4314f2133c5284a3f847a28fa545d027046e3fe246dc69511b529fe5938349157529167448a4494e73fbc1198fbc94db0c0482b4a69a04208dc7f84a61831e06340e3910694bf298452f908a8367071c0d94a65810a2242530cbe1183a133c6424a5f89a613445e54a5583aa1572522cbe50a6a2fba51fce791fb528ee171839a945b2c641a48aac94130d0c19e8aa6936b2b6459c907516fd25ee3cf888092f3149477d496d81be0384345496b83a23bc24b0c24304763f6a4a5d1c7067a3b7249ece57187524a68798ef29137088c86b483b96260ce45b347b18c521cd62ff84590ca51c6603c818a8cbb07640538079129513ce247850288471ac461d914c874b0ce442b417782ee05ec099434b869615cc314825b0bfe01a419980850a560eec1da8417054e082c1698097018a00cc0a4818a8697096c2b986290bfe184c22c834b0cfa01a419980850776105c15391c30ca6164c73a434b86660c848cd837707690a061a584c112520d2c1408423075a0e94279865d147e133452d465d8d2a1ec488f44f3a10e29121d2c34b050245bc21183ad074a3ce48b9882717b6133462143a5875a15ac1d28695104e1cd42ec8ac4874b1b5c1d6893d074a2c4a211c281069645bc21184f315121b5c2b58a4f0cba1a5453591351429197650c8a6f0d3644d2279c4c1004a075441d442385020d2c8b784c1004a075441d8423182640548b78c610a1e45745854423898200940ea883b0cba13cc2698423177d13ce2b586d70e321a545fa8209227a13ca41dc0250a4a0cb40a6818b12c225b238cc5db10751976012860583aa158e237856289e72afc2798bb08847143c56442a396d613345ba4281a2de0d2c3028a8f1936327c140893d18ce3284588856b09e50a062608025065a1b8414082a30dea1bcc4b6855912d50a8e14080250a4a0cb4370889b05461a2433a865d08461c1a151c02523ea1c62140cc9b0ad6327c1518c6705020b5c58a853515c925b60128525065a05344b691b70d12197403490e292db00940e5855c9137130444d802492d70094292832d029a062c4b0c4251655256689b82e4874b0b5c34d856b041243547a285d91772120c5e0434b804a0d2c1d284df125124ae8158b129253009446ac5250e26076c2af489b8a4a156a413c20922d51ec62ec8a408cbb053428343a5869619741d280250a4a0c043d888271b5203f40964827865a43d23d8c1d500490e96012870f065a14943708efb0cba0e923a7c09906b90e9629283a48cbb0d2c26f802488e7))) (q (ReplayFast.packedGroup 6 0x8f471a82d31c6e08f471a837d06de07dc7164ced8e4e1f8a2fcc4b907910dfe2008cec83ef17e472180b31c7206440528099194e32948889147210e08b471b8e2f03ee07d471985b70b6a16c411e868b1c76391471a844d1fae1c8465a83dd07c238fc5c3912f06fe0b3c84684769fef0a1416745f98bf209040f58e2e9a0b0adc72282ab1c6a3fdc68250818362044a428d0871c65002e0d082f1001245ec8ce9129001a089a004c009001621427fbc5b10482390a7fac4b91c5134160648e3f1fea08cc7188d051c763fdc1154d05818a38b40648e3f015234127fbc031013609927fac43d087e3f9671e90411c753d4e25c8f529fb338fc1fb82431c853f5e02f82b522f5167e15682b31c6a167c7194daf873636ba7d2c1f303d60cac31782a69f370dbc71b4f53822638a27a8c37d1c6d3d3e05e84669e9744447174f3d9c66368c7154d3f9c5238dc5bbc11b1c5a064c6d48e2a8b5b34fc6a345a98b5a16a25afc3f30d9901e61998079031d2c7e5d38da1234d2b2e121823d1fa12ad655a8b5f06722c22550cb05172a0ce45ae4a37946e2acc1a48b1e946f0d0c19e8a9e94372ad41a1833d154128165658a0514360d2451b4acb96ee286419c8a28941328245654b1da0fa2c12558cab106922c72530c32b14c13c260c08f089a1b34343ec4f2381563c8a784c04102053ba602481029a131a346844e9b816e0f9c8c04e5b8d1e1a3472d9171098e08146394e5b8d1e1a3434884c30996463a72ac45b04c92ece2638bb288c71d2c2314cc78d1a0c046f44cab808a45aa59cc3970779003e00783c4952b2a547df82331fe12a5611d82411f3929a6275861094c30c9c0d78320934b073c2af499992c229a24bbca0d04122bd24a3c33d06862a7222ece9b08ba08dc761493b81d2054a481c9031f4924261a18a9491f72b6459c833916fd238674b813e918f006c01883bc803f007c47083af1236177c00f48b188f6131c24d46c981e2458a30bd07d21ce41d225dc06300ca14a4871401f803e2692117c06900ca141200fc22f013e00ac00f826488bb08ec1218eba803f027c015822f218e172c30b809d09761b2403186f50df2027c00f8095002e019c01482d304f60a94107845c8977242435488fb013a02540348063004e005c033802900ca172c276861108da24ec37a86f70df212ec28282d3054a083c463894714c2078465588b0928f018c013801700ca040c090818a9213172c48484ed12771aa404f806900ce184437a89ca921308bc2e58909013e00ac37c84ed0fb92426354809f0056019c014806521961a1c8a38e5a91f708bc04f802b134a431c273826491bb18a427048cd8c5e4262405d0eb09f519568a385c0897701a403384ba845f08bc4d2445d812a0b4c481422f803e027404f809504f608bc00b802906ba117419282cb041e240a22ec2430476007c04e809f012a09ec1178069005201942e5845d07b6141434290810a320d1c32a880b216a3f942cc8fde901726644a3853112ed1176117801f013a027c04a827b04760d74034806700ca11747a58fd91fae13e447d89090672237222ec22f003e027404f809504f608ec79e806506ba331c034806300b211747a98f511caa3ba47a7844707ca02ac25c82b522fa3a2222ecf3d045e02741ae823b003e027c04a827b00d223347fb8f091fea13e425c893a845f172c22e8371116e08ba22ec09d0b96019c032890108ba202a481c23b048609047cd48f38c560ebc1c048cd860e23cc466834312050d1e04f806900ce0d1a908c1610379267625483bc9203019c03287e8864b019c032832b06491fa6194832482831fa40a0819e918f018c033829f118e267412589009a5718ac6954c559ade315421c51e38c3a478a907c48d0a0145068a08920a4130cac14390cb035e029a901c6e722b3176c8ac51ff83a603f46ce51fd865647f412b91e8a3fb00cc0a891d4a3f3104428051f580ce01a446751eb8a2a1c6a8bfc68f22fd475e3478691105e36fa8e6ce1b07c238227d4cfa90cce16228dec0b7016a371a8c7c2051815463634d918f1ff94606206805690d3012c43483bc94e308141008a70a2ff0a4c10851758cce0b928b9c68f0d1a17ca8b8c68f0d2208145fd42ed85da3a228afc62122bd44b68968584a2db461c67a474783321d1a85dc61d217545ae3478691103d11d62ed8c3486a71bf437f835283bb1bf4379847503ba1592188c2d904960c428b4c5770c25459e102893ca0d31a948344a79a3ae29e23a1c2d70d4a088c8d385a50e861e9a8b1c51721dd457e1048af2a2bb095c1935159840a2bca8abc62d0b292cae20c8b2aa13f0d2434d85d51a86427c61d4d438446350a7d2cfa5046e08cc7da4fa59f4a08f47f14b99816a0aac0494b21806200a4011801b065a47a2413c6950c42209a185c34905b60c2a55acb9916420d2455a514d832e02ec177513d8d4a088c681513b88a60f6287cd075067243e289bc5170e3544ce38784dd0c21397e5c18e5f188d21e632888790ca5445e8999116a26b08141008a0ea26717542ed8c86a22f32442e88c96a21b1774648427b84f6029a880c3e31f95035606a810ca1eb42dc66550f381aa04fa871c33103154386708825ea1bb06bc18e8156a1b713c40aa42178b26085a86ac2af22752d265a48130a15b0fbc8f6509b8726) (q (ReplayFast.packedGroup 6 0x38d472186190b75050e063845506fd05061ca8b5e8223390c22a8ca7194a0324073c3fd012238dc0648b87165218bc16740cd846638ba048c52308ed023e0cc8e04811b0fdc721801f00a2043c234400b819246c2004c0911c76112c00482551c6100260468e2900120bc40058e388013024471d81431c8a16840468e29034612e404780cd022200248ce400b801638b411b8e35012238ec0a08e2b011a38a404780cd1c6e0dbc6d18e3300be02cc0d181c0801708dc71a80911c76050c72285a1011a38a400580b7022238fc17880e71c71002e0488e3b028639142d082371c6a023471484b9011e002c3b28e388287023471481a3012238ec25c808f019a050c6e681411c5600bc016805f00c238cc71e84590c1e099c0a88ca88283024471d808d1c52023c02e81411c6a02d42258ad682830504722808d1c5201740488e3b011e0084013810f028608a405380c91c7e10fc56b4229828239140468e29033601740488e3b011e10ec22c845505de38f471f87e5072612e41f083c48283024471d82551c6216840468e29019a0084013810f045202a405b80b50222029c71f8e3505e2114471c8e371c7a0dbc4188140845309547188ea1011a38a412a8e31060a38dc1788e39021e08a2189d0a31c790c1604883051c7504460488e3b011a38a40668021004e043c05480b7014e38fc22881111c790c16226808d1c5201740cd80cd011e1c92048c08d1c52024412a8e311c6e0bc471c810f046e38d4114c36f06b9042e2208e3e812302440468e290876068c2298e3f016e033404784571c7a01843924091805e431c1148e31012238d41218ed51c850246016810f0122042a114c23b07e6390a085c08d1c52023c066802f0042009c0878ca7194a029c06b80a9018a38fc716819502161c94861805d00021cf4715805701d203ac1ee83e90fde390a048cb0d0b7a3912046c0270042043c04880a7011a38e412a8e31046e38d471b81b786de1d3a0cfc3930c75039e62f8e368123026c0468e3904aa38c411b8e351f360b4a046c0e31c560174072808f019a00b419b819d011a050c0db916501ce10ec22d845905de38ec71e822909f2067c1c983070122103a073c08d04aa38c407380e5194e329418285a909e90c16329808c836f00bc07280e7011a038c715819d00ba023c0a18093004e0084087843b014e329c6528441089638fc71d80c90b72261c7ec8e3482870084013810f015202dc05384551c7d02360718e2b033a0cdc12a8e3101ca023c0668021004e00b40878e45028602a405b80a71c7e114c2288e3b1c7a168438584f9062612b4720808d108a1fc48148305012317d40488e32811b02dc71f84511c7a13e404691650e4e04fc29f81b7023a38b2189ce0d19da15020a1ce450626038c715805d011e067412a8e310892473c394802f028616842cd8e3b1c860fcc1eb41438e16023c81485f50285112622684491fc90c4e72280e3005e0084013810f02860c4c2fa85971c8a38ac0ce805d011e473c394870b0c8d050e0718e2b033a0cdc12a8e3101ca00b40488e3303d20c1c0a187ed04d208cc58c8e2e8627110c2268e3f1c7611a4430414380ba023c0668799230645948a28143089a11242788e3b219a38f2048c26713260982047c02d228e0084013810f1c620aec722808f014e36b471882b31c660aec722860f1c7a17d415c8e3906260c747158303055a38d4013808f004237d47168091019a00bc27c819f0eda1dc43908229081e001c1c98e3b233e0f743c643139c620ab471a810f004e023c15c8e390042029c1598e33005a097c1648356811f38c415c8e39021e0d7c15d8e4508b238f422d8e3b072600841598e33055a38d415c8e390122023c066802f0032009c18191c3063a0c4c71584f9033e1db43b88229081e17d44468e2f03ca00e4368459f8576391408784550b3d42760cc909c961b110c22684491c7e38ec71e806901ad0e6e05b8ca7194a0e6c02b83dd07c20fa471d8e430b6e0f5a429ce3300be1cdc3c98e370fe738e40d08e29032e046c716478d8166015a0fbc1f7034a066471c8e2d0ecb3e6c8f741f7889a0adc02f87650f1a16840fb478d80be0adc22680b705de1f943c9873707c234323b2c0b705de1f943c9873707c2165c68646cd856e2c320fbc22d1c61043e0fb8e31021e13d611d8e4283631cb43f5410f821e38ec0528139872a214a087c10f1c7e07dc7188191087e04e471481b1035a06a471c8e2b1c5a0ae402e854b01761e4c3fa84f4897f015c00383c6827312e40878e3f027238b40d5c43f01760bca09cc10f1c7e10fc0fb8e31034e06ac7158e39016e12e409c4309861211da087c1f71c62043c71c8e3718be3a82087d0eb1c8607dc7188191014a026415c810f1c5206b40d48e2b1c5a017405987651c6a1e34366877f097d1b360c88e050f2638f4227844b1c8a38ec1fb839d0d991e361b08b868ecb07dc2ddc2371c6112fe0e185430a9211dc2008e40821f07dc71882f10322029404c8ca7194a1d940878237046638d425784b91c6e38bc2dd912f1c8238ec14a83f5097d1d960fb8e3105e20ae40c880a50eca430c129878d046608dc7178e351c6e16ec5c390a1050a0d847168e3306a202cc02f81e911421fcc2cb86531c8943ae0fb823b1c6142d6708826683ef02648a381eb1c5e) (ReplayFast.packedGroup 6 0x42408385350f521ef47348d47238e04fc01f8e9684ab1304689422995f6320c33d8c2d052a147c6978229166609541a482db0d2619ec257850305f604d46ed87b484ab0d241564229990619ec57d82951a5e08a41a48b5484530a5428f867b0a02320c61684c71a4a216c3d98afb045234bc177825511b618c417e821b19a90bf61d7906a85df147c5fd8b511eb23f4c156cd2510ba1ef428181351a8d0a56616822919060a5412a8c2d15f6320c33c82ad0c5a16540ff8a45098e3d52156cc2d19060ab46418afb05de3494179c85d0f524622177c6a9075e2e92148d0b92311095633d8c8315f630b429a82911a5e147c2e58c3b10ba1ef412a8b5485230a4464185cb187621743d48afb2312298a148cc830cf630b41488d2f0a6a313a14ac53518950a4664185cb1876216c3d98c2d04522bec349867b16aa0b6c1a4826314fe12e429a82911896147c28181350ffd0a4619985b30d5219b433b85e30c5a13bc82f904706b20dcc84b42298d2608a442e85db0d61098e25782fa84532bec64186d502ba1a4c3de829117fe08a416d8349052a131c23d8d2514fe236c427885b0212041c29a856b0ada1ecc17c82bb06161f241288263027d0a5657d8c8304520a445ff87bd0d5219b433b867b14ae0bbc60f851f04a908a61488bff0d5219b433b82950452295c60f82ef8a1e11f4177880301da127a177cd9d0c5e42640e9871484530a546418229055b14d4531422988f6131c57d8c830daa19f419982ef045214d41568c4c85df14d45a3429595f6320c36a867b052a131c23d8d2f03ee2d4c156c56b1a410a566978b3c85231ea48008afa8513092c18542558f9204d4281425386862e9a114ce5104b618c4190833711b5089e07b8d9c83ef19ec69a41f58c52096c2ff41e9806615fc12e81b788322c6a09cc6270c5e0092088cbb723ce3002087c62f14c9042e05c825481cf1bdc5d840d781762d2a066c8851a222f72051c7350c9900e6031832d007102060608287059d00e60408bf28057104c006c6271979002601c8e31001238a4006802b222238bc6828850807300e471b408d86021b1c0954039805600341568e35057206dc71c400d8056003401c844105f900e600680390056032c2238e3d089638ec04683d28073003401580c9021500360068e31001238a401580a9045a4444717823d048238d472180c9018a16dc71f8e2d1c763fd4179400d801a0024714802b0152026c11b823b1c6a390c71b80c9018a0dbc71f8e2d032a028c3c9917b0e6e45e401c800700061c9411187d9027238ea051c05f00ba3cf201cc02b0152026c02b83e707c239046678e3a801b0024714802b0152026c71c81a1014638d40648e3f007238c4178823b0466390c0068e2e8073028c71a8e39222238bc01c802b045a002471480c91c7e06840548241228e421c72181f51c6616d47eb87210735028e11e8237014638bc0f58e30814708dc8a38e30812307ac6d7400d81221e4c8bd87250e6e44a4001800d00ae089c1f08597169e38ea048c05f10ea38ca03ac4cb09a22dd2004c009021e044a015c02b0b7600ac11e8f4a805738d41bf8e43005601d471885b7045901d603a8e371c6a00ac028810f05a6029c1b8836f120101d60488e3303d20acc71b80751c7e02dc71a802b0876115c22d8e3d1c8a028c5bb81a31c51028e02f91cf0f3608a2048c23305dd01d671a810f06fe390c0158453014638c403a83f708ee024476b82cd194e08cc71782911c6e3bec18040a38b6e204203ac37f1c8600ac22983f7194a329c18482ce80570dfc7218ca7194a028c07380a31c7600ac0878e3f01ae38f40888e3300ce0e445578e3104a6013471480cd00ea0ae40fb40cd832a068406641119c7600ac71f80d71c7a0b4c1448e310566044469f80748513028c087827b809e09ea06bce3f01ae0b4a129c10f1d520e4206bc0a3021e01a45578e311c7600ac06b8e45014e013471481111d0a38ca088c43f016e38dc1b78e390fe60bc47eb91291141035e21f83e1016e00ac15d82331c5e38dc1be836f1c5a38e40cb8ff71c66214c7eb9179097d028e71d80d705a60b3c21d802b06fe094c7188f511c5a02cc0518e3f0222391422c82891c7a45e40308dff03ef3e6c71c4111846638bc14281f71c65028e7a88e2d016610ec0518009021e0444228859f1c8a38f40cc806122f645e47a98e0c8513044422c83131c7d094e16787050e0207068439111054d035e167843b0012043c13480d70e060b4c14482951c6638bc02f81e7046638c471b90a106de38b40c78e390166065c15a91cf228e1e6c7d287ed0381035e1698ca7194a2ca471b40cd860a38e2015c2d3059e0dfc721802b019a0fcc71d40cd86fe112471880d71c7e09a42cb85a1087e39141298e33050a0332129c0b700be0acc0f48f9b1c72069432691cf0bea2072015c37f089238c42cb8e430bda00ac71d85a11c8a08cc71782850ca6193422c88ce80570dfc2cb84491c62035c71f810f1ade00ac129845b1c89094e71e843d00c202dc1b082bb1f3638e438581a5239e094c11183508057014401580a681af165c721810f022239142d08e3b08a6035c1fb802b80560f52224c59704590dfe11d82411e9638c2182c3751c590bbe71a8ff71c5d0956158917a84530b3c13486cc8383054c71541118222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5e4c782af052e139c4d0429789260134010801521520a5a157c4ed13410a5e081812a843b0c0405e40f3989a02f605e890d12a603cc14b897d123a16e442e87a9009a087409480ed1c8e234210ec1b512fa24742dc88670f1208740278369057e23447aa81ff147d0a5e48b80a1012e01342718297026203f40f040f381e6013448b84e902620a5c0da80ed121a235c757895481e7245c274805101e612bc61740f380a2013479084ad1e4d02f648b83dd121a013447780ed01e624cc4be8513025e04a426081b512a639143598ef910ca219c3b487890a9a0d9c22080bd034a0abc02b873711161e4a4a9c9a7134124ce07684e9052d23be2498917134e23bc4998e2712fa013474b4933921a269c48b88ef09260f74026802112a604c409789d7036a3c240ae81d512fa24cc2898de51d0231f43f04e979d2e04c2477c4c111de3afc28984e912f923be4a984e912fa2f44404877d1c8e23ba74bc1d513ad3a167428fb8934f269c48b4d918d52107a4d3ce970bca2434050835d009e23a44d3898f0686364274bc9170f6e3c4a742c5a11f8139d6290855a9cd30dcc3428d349c5b38b4796471983ae1c62732c25d2195395e345831f21c1391634c869b11ad390e343867d0d061a244c085c49c8317cc2e24e3fa1c217fa71ecfab0d8e3eca330c66105ce198c3348ea28aeb15d40f5859494af250452b84c71495180e301901a9bdf01946f74e399c7238ee2ed85df179d38e68868bdc9c6f0ef43a5c62b221111963a584649c6b2a441618ba09c670cac1904e3185862a3a3a5c74b00e538be1a48b249c5b12e4257905e9c5702ec84e4e29891e12340194e0da03212c478a4e0583ea11644c14e01808608525b4c6d50db62da26ffd07f190231142618c189beb31c46edcc350a62324a6ecc6290afe0964309481b8656096c40d4dbb8a2e03c476749d38ef631ea49dc4af01a90c6e0d7831b127526f604c80a508ed004600889bd13a516262b482050b1136b687f8c749b47395c3574a9b8d222a6a6c6c329064128f626984d11479061607b81849b03416c7788ff08887110c6c04d73830a26344984105809604126a2c05f055645ea393c7271941350e12d8e789a7f12b42578f2a9a7719f434385c085330a6421c4d31840a3e9c2e88d8c9a37106400643a1874217222c4c5d10b1132b609a8cac9a2322a41d785f08cd719ac1b34d0f9e8e440a4cfc99f227934166278f41227933fe72390f1189d33b634d9138965f24245974cc58d2e175435845e38bc64422656ce7506cd32a62b79068994f0c040964ca586720b6c17387a70efa1ea43d988670fa24742635c063053d317e017801d0205275e00a802113ad314e4a1913882db04ec078816c989b1ab418049bb937603c454b482f8096164c4174011937a00424ebc103025d26f662689d7069226f2627c3390619313619e83391391310616c88a1840a2282613c51701e241e2600cc1b0a26320a0b6cc5302d92fce59b80f113a12fae59a8d95139d2f6e64e861d19252ede581861d16152ec65c98ba78c3a2e6a5ccc267053d2dfe0ff8dd896ef057c5644aa193e630247e38c90946f28dc5504b7581ca42025b9caf118d503fe07c80ff006502b60c980ac8b4b1a742d248318c8e20c25afc193184d17e622585f896a710549074b4f8c3e2f6a5a5c5db22cd2d1e02f8b98961b0cc462042818b020a0256bc5171a1d2abe11b8e0094ff111480647f18a421fc23b8c7110ee1112636e844894cb14648fc4a4580c634ea4cec6dd211d2656055909483bb13a40ee498782be33124b9c70f1959256628d8d1a873705d41cd4931835a449227bc6db09ed0a2e0f6828a92030cb45f948a18c3a4212446c4df12e522262928bea910b148c06c48758a864832429c5171f9121461e991ed087102b6056921081ab066c06a436d86da0ddc38348458c1e4342322c1a50c89210e29084dd0e1e156a418c811004920763cf82f8902318bc4ba47ff8d4a350a3f9c6a91cc2444488447f189ba12aa3f7c951132a12aa3ecc4df1a251e6e29290e48f3303b490b47718d5235ca3b6c62f1a2d1d963478f7c8e771ca432047358bca462a0b6c0f10a2e05b2393cc970c66326a2d2c56f0c661692392cb7f01e2275a380c653096d1a8e024899c8d272c6444e466ba1ee0be2323c62712e918ee34d91de8bb3081485e45d38f4641a22c3c621041220943d491750b0d16f62b386591d3a184a2ddc1b70d0a40922dcc4cb111116d62b486a30cd516ce16c89588b53121c69841598a0205621d0c3a1218d167e38989308acb0ce41a48b728a83256c39d878c8a7f111c6dd44f5831601040c44473808e010c0c64457812a02740f044498c523c621eac0dd02a90e6e06e81a702a90dfe5788c84819b03341bf85d90ba6321a1bfc47319210dce313900e86e300c412f4351840a0bf4175431389a233fa184c309047a08cc7ba43099ed608dc7b343058c52096c19582a685fb394c2c442ef808e04ba156c5210ac9095662791db18d108a6198832902a502460278090827f09f419f82e4820f30b464185350cf6041c6978c4e820f08a457d8c830d2619ec0838b3d027e095414ace571a4904fe249815d1a260d2416d84c11cca35140d1803f019e210a083cb550452124c57d8c8302ba19ec16d83491a2613046928e6510ba) (ReplayFast.packedGroup 6 0x21965c98b17181118163028fc71ed518167e3860510ca3f947ec86d71e8e1b9c2ed83ad18123ac483e8d1d08f611d27a3c69b075a3f947588f471fe922c637a86f905411816458860510c93fde4cd8d4913153fd62ed8c089e6304c479890809fcb176c6384fd98bb6322a7b3c4e91fb122c67b38865075e22c27ecc713239122c64588f6b05ae1b9c37285db1ee922c67b585db181227cc0788d950f5e1d844588c349fa73da44f04fc995f6134456a4fc7875e2192727d0bf2346187c07884d11c9e28527d2c1df02653e7e57a851513893e6e57d8f8396263df62988ae29eeb302436489f29ed7176c5814f67875a21927acc0ed1c9d3d4e7a989dd0a2a2ffa7a9c5130a2e27b27a8cc09098e30d247dcb3711f60cf45164f318266036c0984e4385ae2a926d6cd9515f534ee0d7835c98631a2433e89811a752de67988dac95f3471c7fe8a9e956b2de42688c309437286c55a4ad38cea390a568cfd320e12b3657b84d115a126fe57c851315a50f6e1ed8acd0a2a26fa322c44f0c892c065808a0f0c3a284a580c61f0c422c02432c86510913d2e3568ba4892b12547274f478a2633ca555c6ad15553cfe0768c5090cb177c43286ad076e2aaa79ec62f15353cd62888c569e5b322c5818a8116b238645c94f1b87d20f948224e3b8d2a1c32432c5df175a38ec43285cb0bbe15c48ab81ff158a3c667668f5490cb21942ef8bac90cb3c642ef88649e33177c56282e114813c560128c7b17162bec53b8e1916a93c4e5ec861f1481349e28b8d269e231e9c3d990d693873d5456c43db8a2e270a0a7cc65029e0f6a784c4cd09a62f9a70cc24b0c2d2c5e16b869b20fa3f3c7aa8e1910ce27cc0ff80ed162d125624a8d2094c7439c144476586661d9243ac875224e143c5314f0597e60baa023c07d0871010e0218047031d39862b88e611df30e548d04c958a4a1c4c86c4c038c5a24925f6c6d50dae32725c0cc950c3e2a1a424c5df0baa2f521b5c36b10912cce62d856096632cc42658b3296f3300c2658bec80eb01d45c084c716f13b5e3438ed69de3007c2e58933875624ca76bcb270b292f1604d80a503c10a5669288670f1221743de833d052a2f149004d2781e2349a109c5190e0d0076018801d04253b3e2ed8ece9dab0cc488a4dad9b5a312a767c5d519110ab626f81df05592636198898c9d77140437e868a9d633ac42ed90709d63176c7e94ea98bb62a12751c395233d3a862938ea109560ea407f4ea1877224b22bcc57b0d0a15e407f84aa9d3b0a8470082a49d2f01242554d298a2e34a274ad1c71b424802725c0ed1b3a45ba647c6d50dae323a66bc32b19ad2ce6087804b16712aae71c8ac5155621743d48bcf1aab0b5c10282e4976735544094ba997662ea2597c333158f0214295818a861b0d248cc8ac706192c5e3c48dee958f04d4419484d8e262132555c6b118761a6c5634917922e2f3a484c649014d15964848aab1212159458b4909965e0ce44848ac691df23bc65e44fb88f23e7a0b7c16f09f539160a289a0902b3a0c01a80ab102938a67fe8e4703fe03b46f74e279e6a1efa6f7cd9d201600823b4c3330ed1059e0b382a087431a1434483a09b5f06bc8ec4d2b8d32477a676ce530b11005600a8dee98cb005471440ff802a03fa01cc0150071313600a912a985f00546d74b15802a3cfa005c0150015299e00a920893af00548fe4353802a0d4a4d3c01523d1268600a8c6492030054480496b802a25aa4c7c015162925f600a8a6684e70054139465d802a1972234c01508d1255600a91c292a700548ea494d802a45da499c0151a55208600a8820874f00541d348e5802a23921c8c0150721092600a824883b300540ec40a7802a029a019c015006524b600a907a923b18745ec49178c422902486c76d0c8e0a02477c3d30b91055e0ab850491d30d9412382bf0769235e3178f1891a308142b482d7215e3a52456c4eb03aa3e32445c2470c2521962638bb48ed318bc04282a68a9b250c8ef44db84b6452c0fa43858daa2f7a0f4cd3516561a1428e8419036e43742824151802a40940a881e8861300541c242af8a3a20a214bc6290e0d06160a48184843b0b5c0769138838b411c7f785a120b1005600a8916837f03c47264015802a3c4a05ec6290c2502260e28089037d005600a80a18e26077c4424097a266137433d8898811b10fc1e2405181e20d42027c5a11f5d005600a8916809b0b5c67640238ad20d4200ac015075a24b2010c33301410056010801503aa3c4a00ac097057e23a405e890d009e013400a802300a208742f285e7011a0854076898f05ae391c18486a504461e9c1b18f828143021431782a880a30144050840308de3c4a079c3330c5a25e2050c0bd09da0c0204bc94d11d202f404b8051009e0134169830109da028427380f3131e088c78284b11fbd03ce027801500463f84119823b1f663c4481a40a180a201344be84c31c9501be25c8f1a804303cc24988e90142025c0268021002a0a5c4d084ed020604ac0f0854300de0abc07888ac855f124c00a80210206025c169804f0046088c22e85e7047a0854758406f802a0084081809705a601bc02782af04463aea157c2af009e01341118f051fc2033c01b84db101a1c8c3ae873d021a138e0448056855f0144027804d04463c147ef84b11fc1)) (q (ReplayFast.packedGroup 6 0x1ecc512869b0c0a1ac4433878910b61ecc841885d0f760b5c89c80ed076e14940ea832d1dd6062480a81350c7646bc8da90bf19c20d0c7798aeb08563ce429b80ef00c20d9c158834c946728cc34d860505e61ac25c4cb89043a265c34d86050d6221743d4885b0f6628948c48a32971308744cb8b430d361814358885d0f5200948c48a75136e214c1db8a4c96f7019c03190c0932f265c10e869b0c0a0b5c5a18b53876e3a6489c4b43843a2d0c6454b418d362d025a1c69b0c0a2d063588ac390ba295e3d48d549457199424f49978d36181430b86b110ba219c3d487891c51185e10e8b9a8c0f019c03182a68bfb239c2fd830a89f715bc3199068892f00d417a42fb97f62fc42878c4a843b13ec17d869b0c0a1ac442e87a9043a0edc1d784cd1b2a134c4ed421d8d36087430286b110ba1ea472380ed09f60bec43387890dae1ab41db8e290bfa2b0c266849709a63c4c8ef45fd876e462452b44cd97d213345d644fb89f60bec4cb869b043a1814358885d0f5217f43038fcf231226e2303c6050d361ac442e87a9201917f634d86b110ba200c2fe8fcf07760eac3a8869b0d6221743d48e4710b61ecc4f48cd5066e0ce41928bf28bfb1a6c358885b0f6621743d48a2b183513ee30b81d5132e087430284fb0bfa143c34d86b110ba1ea443387891c52181c34d86b110ba1ea472380ed10ce1e24714885b0f663bac65c8a2b868633522fec69b0c0a1ac442e87a91c8e03b443387891c521b5c67985fd0c3e3bac52e8a6b0a6a46d227dc6ad0c2e1a6c10e86050d6221743d48e4701da219c3c48e2903aa148c4cb84fb0d361ac442e87a9231228aa30bc617132e0bec34d821d0c0a2d0475886d719e6187c72789b896831a6c358885d0f52391c42d87b30d5a0c0466a833706722fcc19583af09de0eac1dd8953134e36a48438f2705e23fba580d1ef0251185e4cb869b043a181435888670f1221743d48e29004a3ac42fec69b0c0a1ac442e87bd0dae33cc30f90bf1686289c23d86170bfa3482515c3411439265e1db82fa86831a6c358885d0f52216c3d98a2a85f718141a082fb0d361ac442e87a90d5a3bf47238ad101da219456189971b2a3dfa4cbc69b0d62217436b8d4f1e2921967848ba885f70d0417d86050d5a2c0443286e71541219636b860516020b5c7ba42fb8682181458082fb10ca45ba17dc2fb0d36087430286b110ba1ea472380ed160207541a088670f121b5c6798e291812143c7968eeb18ad13ee19681891b523d721a0c34109f630d41d68b8889f7181477e43418d361814358885d0f521b5c17d834109f645bc31d8b4106820bec5e58c3518ae14d464944fb86820bec10e8a2f09be1a6c30286b110b61ecc42e87a90dae0b5c8c68e4709f607fc076889916a633cc70e85fd0772265c30b8b5896a71a6c358885d0f522d0672380ed0c9e3cd44f94a2f81fa2dea1a0c2fb09be1a6c30286b110ba1ea436b856b09f50bee30286d7068245bc51782fb145e0d040128f2c945f18147b543418c0a0874580869b0d62219c3c4885d0f521b5c8c68e2905f6360c6c3823d16810bee6388f9113e504261a0810905f528ae19c8cd489f7391c27d8d2085470a8c8a88c2a854713345e1853117a5087610e860505460edc302869b223e2e4a151c69b0d6221743d489d51b2a2df210ec605145e28ac53381d50d36087415186af10ba1ef46538b7b16a6386434d86d71dd6477c2878b84994f1a6c35780ed223128ae533821d0546329c1708a2a94cf299c37c8888994f0ccc5338b7c843b1a6c356821d15852e262668aaa96f707546ce4ac38a4a07542748ca71b52062437c8884957f1a6c10e4a678a4a075407e84df031236a40954a2f958601d434d86050d5a1abc42e87a916f613bc5338abf231228ba55fc52b0d5a0ccc0428f59031a36a455f4a678c0a2b0c5be8b8310ef11ec533475990ee1d625bdc3af15862dec302869b00ea1abc42e882512422e225bdcac300ea181434d86d716022dec5d88312958740a41d68ac2a0530edc3028f6b17253bf634d911e932f24b4344899704ae086c77e8e32944b181466a918914493e7e36b8d371ed63e7a80dc97f19d222ba66ac69b1ffa1cbc1188cd4a01f0b0c52e500da312293a805cd9d1feb47bc0104fe5880217ca133c267054d3f6611b9016931f263c0874f918a2a34da580c69b228128363028b010e363e7c8af8a0c9e17144c4bb4e198c3e28d265ccb671c322a425a9ca3517420a245924a07959e457c50342258ade18dc1124997925a095c4cb4b4394ba32e45a1490d8a562432157c6df055d1c6619787188f371c4c3cd42ad8e260ab2456c5251159136e19584da94d314745a94a678a263c2a131c69f04c50c4e289831294871c3c53444438562110a51cc06314cd1fce2f087f28b5314742d440d78332035a4c4c6db1311275e3128a42899f28e42674325864a275a4d3d1d3134d289619c8a249ed71ad442e8a4b904a248251ec69b1f2128e651c8a3d09aa292a1d0c67b07413ac67a98f6b20fe3ac27b5c0251ea53d1e57d851315a93c56604913713e53ac678a851316fa2b546098a4f1c322cda63acc0d0a2631d24d7c9af0a22287a68ecacf0a262bd2506c9ad0a2a28325fdcbf117f51e7650391371359196638b91df0f3a196434c869b0b0a2b7a58bc5db16b1) (q (ReplayFast.packedGroup 6 0xca42cf8a9b0ce634d44d8421f987621743de88e7061618c41238db282cb1b5461d885d0b061c6c3de87a90532153c28b821f1c8e457c07681650f92193e50e864f135d087e8af821f14210a6638985230c4e1b74194859f153619c414c89b08a9f16048af854e8b07189c3108523187621743d4885b0d2a28546c885830d22167c513454f935a153c8c64bf384b62fca721c2d91c85098e3d982629d4b21744338d158f521ef43c4821c8b07472c8e380ed0b06345423c8c509d333394849842694f7457c53d492b92562a424d8d15f136108963528224829f00640a74bd38d222f4a579c57d15e52ece36a8bb296671c4c5994e3f8dba38fa0b7c51102dd395e8e28e568c8b0af432242798dce09e20a7c09d029d3a4e36f8eba9473030451c4e4f8bd6393a2a6c54d1a6d3916269865a80ff18a42138305161a018c03f8e4512fa38143438309029234e256cc69b15b1281e3488a069c8b096c26d87e919ae11647224a618c52096c4c18a611212028a503c6dd0c52281a745c5db1501394e7298fa09c9f08b454a4827941e427c511458d840a1632267c6ad104e133a718c22d1205238675688e10e35310e1988b7694df08047d548e18db229ba3e3c6d50dae310a294c5291da906763e391c719ee21c401f80d1033a23823a4cad51f921d245774e1d949e0c4c53b4def949e1d44535465b81e2196c88786ae9bc303c47808d949b23293c6ca89b89b0f3ef411e901e88cb02c423245659cbe15941e08a1a96d73edc7f38231202d04ce099812f0352044a14cc41906e61c045b584550531360e1ff84ee9ab71c1c0c781d50e29084e38982129a9f46a45854d2189a61d42685c5cb115218125fbcbf71f6d336611d8fe089ff2e1c27f810e979747ec53b492d95ba2f2c4a084d118110e0629383ad070224b2477c57711dd29fe7188b9e8827104c05340138726004c53f46979a6e1a5c8ef4cd584063d5a65cc5f307e617225e5cbcb18e1313e64d861d19212926238897686e30c241b88032899b3b3426644a7894e145c28789e8936326c428b851114912cf63108a1492832f2c310894096632d643108a26959b313c2dd907493672cc426384d116791a5e34b869b159926c64d8850f13652d462898b50994f2d542898b3696af47848fb4ab1946a18845c9494796ae251c55845bb848e04d42dd4c8b910637e262cc3ab0065312e19e834315492fee3188e6897e70c841ae8bf1864206bc8654add95ba2a3a244c4ab0cf612225e9c52710512f2e3108a76978706a43f74baf8aee37842ff4ba9978a3aca5c7d21519052e2660d8e8b18252dde36f8ea48a9b18ec2a64b738afa0dc61b88af296af2d5c5c7833915f92dae04d8652903b1a84386881d11010e761ce83cd0e0128b6516833d06862a5a414c6dd1051084e36f821296a741941f0905e968716c43094b15a4163162579c41716352bc637b838321c52b763108c9086ff2bc41bf8b730a5a312256dc6270145233e20b88ce9583189c1c083088c07180c4644ab38d360c4a54ccf2520760bc47f64a4d8a5610c44de8bae949700bc1de4a339f8a08cc7fc4a25a10e186473c46998d322f62506c7111b21281e29089248b3b281c2cd859d2095281e7f485991fe526de7f483e11fd9028e0518612932f265c11982371f65265e7f0823d1f4525de02483bc835712e40d54603846e4024301902291b33cc41c44009806e00d400441c38166070a43bcf1b20a60f84824425584aa464a3acc5e1116d1a667498bde84ab476c90982548cb311ec623461788f644b2253cbf50a22277224ec56f0c6612b42d1434d80420ed408781ed00ce012c1cb8b1512023c3a10ecb6b16ee472a103c21d040e2c2a188c633160d0a562698fce840f0c4410e84a7069a0c44103821d0c0a185c56a894315c61814358885d1006143c10381d5043a131c23d8ab9162628545778295154a3bac076849c8c2f075428580851b3a0ccc0c580ed12861ac442e87a915aa143c30b8adb2396053454c4617898e11ec6ad434d843a0c441a684a7938e2b546948ae2869b081c188821d1286075436b860523be46a46ce80ed15aa2c4c46c8ae286230edc188433b95b2145c4e44311843a2c0c901821d0c0a1b5c5db8658840f0d3410e8207076e3d1a103c34d0dce08743028699040e21dc68e8a071e162bca103c699069a1b9c10e86d70c0a1ad442e8a0d004a0c441038d1d140e15ac78584a6840f0574103861686231b9c278850d22aa25dc66c420789261ef43d48a4b141e2a7c79d8311040e092c068887101ea0cec3ac4699869a1b9c10e86050d3221dc8ac8d1c90ef0eb456046998dce3e7c4cb88770d6a219c3c4885d0f521b9c07e86991bde447c0ff91551a162be24cbc6b510ba20944908d1c8d331a6407e8def15be07fc57948778d6a217430bc82512422aca1a6c34d043a181457d8ad510ee2b8a1a6c3b7043a1b5c3028617069a2bd430e8add23bd0d36265834d0c3a2b7a30bc21d0dae18145db8d368a9b434c567434d8dae15321a0c9430d6108761a68b891686087434d86050d6221743d483b70c2e0d044cb8c12868318141a082d70d3644e407683b703aa2d847758c130a1e31821a6cb43043a1a6c30282d7069a2d4a4cbcd9513f514de4db80f114990d3610e899717122d0c34d860514661ac442e885b0f52) (ReplayFast.packedGroup 6 0x53c0368a55028b01b400682cd0d5a160427485f30bb60c041089021047a3efa065c2590ed101de31390b11962105c4bb406d8bb601b203ac0850666189c2958ff50ed200846ce818b04b22e1c06e82d312ba2242036c14f0a5600340ae86ad0b020c0403682690666021403a849301fa0eb40c68da90be63ca47418ed11bba033c43e807680eb053c036800d019606bc03a86b08197053c03686ad001a0c0410385810202415c0658419021e0fec2774101810a09a42f983ff07ba3c8c74040cb8d6a21743d48d550e9101b6356800d0602160410880cb00da0eb42f982051f7d032e2c08211001a1ab418082070d6a21743d489b101960eb42f98deb1f7e29c438d850d0b522f22065c00d0d6a21743d489b1040e053c08081651656032c0ce41018d6a21743d489b1020205120d7c69b1f9101d6433878910ba1ea403a8e291f9106766798dd10db6457c51440cb801a053c1038b2b02ca1b9c37280cb0f3a28b41898946828b1ad442e915f11c1041e09381251b3904068af8874801b176c006403986be0e22006c14f007247fc0a781d30019010e2178005192900360068713007222240a7400d829e0cc401c8043097605140068281075211a203dc3cf0739010e0808c28801b00e40a784bb06621ab42c081b30c4e2dcc021885d0f521ef40d7831500f607f42bb83ad085200342ff8909233e18544d781070cf63902083c5770c4e17fc1238691092605744358e3f0982041c5c7852f0a62067459d41fd829e0cc429581af031230a418a80390d2206cc021885d0f7a209431384bb0d5a1aac21481fd1c7e1c040528c1c83fb04d42c08567061216140a58b31167a1f245c741b38086217441289210b0e29d452d85310a6d06be01c80fd029d051601c814f097614ac19880fd075a14a449581891b5e01ec0d7814505020524560824e835f053c198852b007203f40c48cdd12560eb40a2828102922b0456d4145829e0cc4295803901fa36bc1af406d96823f2201cc14f03a600e2021cc3b0d6a1ac434d8896807300e4317814f010a14ac87180430cfe19c40a28cdd06da0ed2021c14f0072021429590e300ca367431783310d5a16040a281af19ba44c41da8dab0ed207041bb836f06be0db4021821503de29840d9806d1bd232e42f54145829e00e43cd86ad0b0241fc0a241b3a34a002c4f5810e828b3674042826906c205740a285f307ba0ffc0028185036618bc2958b29076a00840f68cca83671f8474041858fc233420a2c1851f0e40fc0a28e82830b04947ca90671d1a05160cb8496807300e43cd814481970f6c53d8ab3019505162c0916f029e00945b1894322be3872065d15f14a501b633b8e7a8073053c0e9806d0b02084431386dd029e14ac35680cb0ce215dc01c836b1c9d032e31380cb09c20d1a065c14f06621e6c03685810422189c36e852b125605143a68941099e06cc127807b08e20c540c284390196104c1d1860f12ba25544d381fd06de0db430c8de8836747746e4858c828b0cc42958355028a087c77181b28e9b053c3cd806d16561d32209c5531b66097401943718422240a127c9090825087e6b68355049d01b60a781d300da1e6c0a7852b0662087c2bf857723ba1ac442e892b06e203dc0c4814b117e26b2495c0fb1851087e10f879b117f2ad45a589b2843f24ac0368b730b021e6c0a7821f06e6192446a84190c4e01ec4c68a49117d24ae3cd91dd0d622174412892b12821632495c79b23ba1ac442e87bd029e14ac10f8419036e091c282813522be33dc513403986621a1c5dc857f0afa00e4480804906291d36495915f0e9a29da209c627082612da46ac62708320dcc4d789090e01087e35a885d22be21d410f90a711a926be2958419028e14124d6c80322be37ba46aca1f144214bc514479b829e1ab42c0879b03b63674389893f11aa11bc2f98005119a04946f4479b829e16044d684c10f3611bc55584d322be293a4d6c6b510ba26b40a786ad135d26c66aa8b3c935f1c4c198852b1052160410880a10be608146be49ad8b0e250c88f8a88843f16045988b3d043e2a424bec0311cf91e668e587991a8d11a62348900899f1ab42678a5e912f2bf42658ae68f8b188466a479d97f61f120a7c5db029d109e1d48487077205420a7cb41029d020e195825b084e0c145798063010625544d38f331471053e589814f0f3a457c1038a1503d22bbc29a8ae28f3b2d041a0879d138e2a947528b128f3b053c55c464f860a3a6404189548b07020c1de446984ba269a0b2c6950d360f6a0a7c5db02c9011e2bb86270a3a0ec420c8a69001a06dc12c8033029e2424234804682cb05945a08b128a9f1b743178523112e249433a8671053114de8af8a8c894f2c2c29b8a3c87b7457c50c4165948e059461d885d0f52355458541e9883207a426d429984b633947028dab12f905960b28ac31875059614c816515de14bc57d4299883225640b28c3b10ba1ea46aa83db138e2b547e4865a82cb30ec42e86d50e2605941978a07211a34d414c84a70e350a660b28a07187621743d485810532153c0508aaa8a9f1ea43738e451aaa2b5214ccd55138d059636a8c3b10ba160c38d87a902ca15dc14c854f0a22145c3ce821f1c8e457c076864e8f3b30ec42e86d522be1e742d48a0a8a9f271c10f89d085331c4c29186270dba)))) (q (q (ReplayFast.packedGroup 6 0x89c04ac069012a027c68f810f075e11da453d1f5044e0eec8fa8333114e367456380dd0b261da412c8c58914f1b74295862d0d1e316c2c98020844f074c11348a3914603b48e587a70f5246643e888e910e1228e2958085066636740c681b51959213619e8085109a1f443d487bd23963bbc6a3484d959248040da82bf158e008409a8b7e814718a4672825b0d0e028a3f9c77d1aa91fa63b08a2a86ab1a3c1aa4771816620f2367c4e1121118fe31f8b528d3334fc716453f806a02ac29f91b300e118fe1f383e320b9183e588800d1605075e0eb80a68b9b08446be84fd840a080454143858e1e228a0d9c6a9235505460968bdd070a13340d989db14ce05421c2c3850b9604b45ee8aab0c0a22a40ff8f5515890e165ef812d17ba2aac1c28b710366276c0968bdd187621743d484fd165a1bb407681d31b3a294452044fd825a2f741c28b7118762174401868f0366276c0968bdd0a5618ac2cf8bc7076e2eb47a58e770ea203b45df81d31dd50e160968bdd18762174433878910b61ecc3d48d5315890abe374907723bd06ce0d982af070a2eb428b80f11a0e2b12174cedd23950abe0d9812d17ba1b9c5d680f1099a3afa0d9c1b3076e2f3a14cc57307760cac12d88cf12aa0a645f941b382ba04b40a78bdc82a306cc5e3412d97be2384096815116e213ac17f87710bda192a0a8c4eb158a05445da421d8a46157a0a8c2d702a1055e35485ec82a3148c5ef858b13b61c3c10e812d179e1a3448d8157165a1db452089171766145c2888bad177e121c6ba83a91d2e03b40a885cd17b1055e181858b0e1e2f7c29a855b134a2efc2108156843b04b45e78bdf0d1a2b141a1834916e22cb4388890d043a2f640968bcf17be2b141a18b7109fa290410482d70d42276c1578bc705d222345d642e98ad60e1407882e90f4e1bbc23d8bb4855f04b45e78ac509fa2904104891705ae0e1428a88a6843b04b427e891717be2b141a18b7106922cb419487110d1a0e1410e89db17a63de429182af175a2f1c5df847d10da349a27ecbdf158a0d0c5b882d706922cb437083290e221a840968bcf070a35543d384fd04b62f642b58f3d071a1bbc5d6847d177d13f610e89db17be2b141a18b71025a2f3c1028349165a1b841948711070a13f448e8dbb1e7a2eb227ecbdf158a0d24596834316e20cdc3f481351b1a1a1c0968bcf1aaa1e9c874844903ea101427e8bbf19c2149c5d6421d97be2b141a18b71025a2f3c3888349165a1a34486412d976a2f7c31f860f165a1a645b8835917be2b141a482db043a40f413187a70f9e391c56480ed036a04b46d485311eb62f1c0af858b13b51a665ef8ac50c1e2cb410e8711079e2ed45ea86990ffe1ed43d48e470a6203b47d28bc68d332f7c31fc4eb0d31183e31f82bf0d9e2dc437089030c1e0cac1618a408c1f2ed45ef85310c1e2f1a367c21d17be0ca442688e08d3314c45e3463f958a18fc1948bb50e2208745ef8531178e13ac0ef88d8879f1aa41e7463f97be1a845b8834322423bb41b281ff0c621f443d486cf0c5a350c84586988a770804890421d976a1fcc5ea8bdf158a1a8416b891905fe2dc4111889b068619ac3da87330f3e2c7c3d487bd11061f4c5208df90a620d94318863f0c7a1a6429d82c51a8620f410e8b2c8fe717843a587f30c5a21ec4a0c5710bc21aa44a047f38d5217842b887f3072a250688891a092072f7c38788e1978e14c45da4843844646241618a788fff0d243ff47038586080419fcb4f067e2942340c74f05a50276243809d04a9122e1cf8b928703122c099409d813a073c139884284f70b0c535409d813e027404a806900ce1a1434086910702139c58d865104f60e821c0c0170052115c60b8703070122fe3c4877d0f0a087244bc32b04b64322444c20d041600ca004c00900ad101e4448243080d2226817823b1fbd21f62c3902c90eb2a2c121823b1fb921ae030844522f51f66102820114610a9e37c86f5059a47cc1c882a68f3b17848ab479b972627cc0dc8c708f330034103474d86fe00342c6c58d16f230e23a4c6051bd91c7669c868703e91c0602582148d5733b47d3467f8656096c1dd8af312aa2fca307c68f092d176e14282108b5f16bc6f840af815e3512225c05f0e39003e3ae91490972112c007817e8b1b2de458a4587895e12b478b4585949e0b0c5be4537a01e2e0a294cbe31325133e00c8a4a8977175c2ee8c86892f18ac8444471908e411a209c51f0a050f6e2258fe8879f1784259439f85862a02113c3ab044e0e7203cc0ed00f10e7660a8033041a24ca1c6c6df0a3a235a1c4c41913ad0d7e82083d7073e14021aac6dd0c4a32521a3c57301450c5670c8b9a862715dc30a8b42861314ac1c6429793ea03c4606424f9902144c60c421f9716144c5be41fd8662074c49541b3976a14c45ef41af921217020cec06700c60a920b2c2571641051636e82968203019c63540778f521ef43cc406d80ee1304036800d029e1ab408080fd0fb2122c1808132820301b4080846f099a01da080c14f00da01dc2608a5480ef00340a7806d00ee1ab40ea83010ac6059203bc14f028a0214199806d001a081c31386dd0d5a16040ea8a2f09d2041c08080770bb637a418b41658d5a16042f985db20ad0516006814500da1ab42c0816508de17cc2ed8a6c82cb) (q (ReplayFast.packedGroup 6 0x65608a8f0680fb00f43908994808b01f47f58061017e3ddc0608fdb003a3fb401e80451faa035e1558e2a808b01140608a3f051a434442c859313ad01f60608fdb003a3fb4220803d1e9e02fc7bb801d1fda00f4054800101823f6c15882ab1fe63f5403e8845147d030e00e8fed088200f4054840d007a2652057c9951ce100063fc87f50e42035c0008056807b00747f6809b07ba00f47f783df108e3fa201ec03d0136333a01ec9b7003b02a46c48d8b0192030c0638fdb1ce23ddc02d8035032a3fcc01e823d00ae3e741ee8199044e2abc77080af1fd2007414591871faa10841558feb088a4512057c1951fe603247ed80c31ce200f455780350152015c1ee85ae807b031c7bb80c31ce203247ed80a90e721c848c3803d0332093475e90ad006a3fa41ed83e5009202bc7f88fd50416164c0398858844f0fac1f18ff102823fa201ec739230e06547f980c31ce203247ed82271e4600f4134826d1f3a21147ea422781923fac1138fe902a20fdc4cc4227844e3fbc39b914904b312b47444227818e3ddc0618e71049a3af411383f502a109368b68738844f3fa439b800f02323c1a10fc31d1fa9082e01e8f9c832b03247ed82b1018639c401a805b018e3ddc05490ad1fd211341058fef07c61e3439b8793032a3c1c06380991149082e8568fe9089a03247ed82b1018639c402d80c71eee02a41fd821f228a461c51f801d806a2abc2c9820b003a01ce1348072843f031c7bb8193032a3d346d48f0684171a8c67a8ebc83ef15d48a3414b887e02dc23087f922f21c8425f411199fa33ec3834095812a04440a540959ea602541348111004a329a088c09504d23d4c5ab8473022207dc6534111812a09a47a98b5708e63d1c0888ca7043e093456687bf21be40020fbc57302220254373820114a21eb40c38b57036e091c13f82c3043d052e0fb8111012a1c0c10f411196ae09647a9809504d211cc08886ad044e1bd4133841902962ebc4a1820b075e3bc45d286af10ba1ea47a391890129082e5ab825904ce346c3188111001a34741058c7484cf0444302800d012a09341d78267137e2eac17042679ea62d5c04a826908e604446538c011e8e298c61d4227822200347a98b570dbe0cc4126868f0611082e7a98b57012a09a423986b70692044471d820b10fe089c3de828884b33d4c5ab809504d211cc6538c010222025412c8c790baa30ec42e87a914a109666008513049f14c45f4422f8ede248a088c111049e3d4c5ab86df0d1e0cc4388830882230444126422798de144c60341119ea62d5c28583310dbe04446bc824e822302545ab82691ea611cc3138ca703ee02541258f5316ae09a423982090a16044473387ad026a1d542a24111812a08248e39001022107de609851318f5044654b8513153902565e58f5304ce142c04a8559022219cc69a41118832043c595822f022211540a586df044e06dc12c81f705f60b8c61742fb8c5e2c3446a42278d0e19e42bf860d185e1da2088c41906e61a14113409584ce3d4c5e580950b76044400682fa8ab316ec1338559001a093a2acc2671ea62f2c04a85bb0ab2347430286168d6f2d4459a46178b76099c7a98bcb012a15640e98abf1b3916ee5e58267071a2d5a0c6c18d048e3c322c8c25b15451566605851318e513fe19c88a284cf099c5e5414b8296123c812447396560092133cb571ea6142c117826701960ccc0a68ac71fea14a44be847312a90e762e085c508b61942133cf530666142c10f8ca704ce144c4268c8284cf0ccc4268c1a849b30242898c7084171a841a4870d10fe1ef418585bb0f9107f60ff8d0a83e715cc0db82591a6a0eec63241d584220b347da41498dca1b9c30b41478d521842009c0610025032e34780cb01d7001446640cb81d636741998ac701ba02540658769076a08340a340cb81d636741998ac701ba01940ea80eb1b3a0ccc56380dd00ca025401080cb07760eac01982570415032e010833301d62b1c6ce80dd02921bac06580950d1e053427f90b4829303ac6ce8333158e03740658065012a0eec0a481fd12661adc1d5803304ae07cc66e820714120c045fb42278a561402105d1f3220d07f60758d9d06662b1c06e806503ab0eac4444149877603ac6ce8333158e037404a8769076a051e1058b87131d03ae0a480eb01ee032e1d583bb23ea2224065803281d70eac199852b0292051c3478829012a03ac38a4147829247d4295868f066620a436e80850c5a156446181d881d70ccc2958085031a05248fa86dd0d1e20a42b9814701c603ac074868b0d761ae20a4c095010a14ac199862d03aa09341d581fd031a3fd444481491e1e47bc1da41fd8c5a07541d5852b049a03dc0a341d5812a07f41d581d504ce3054113839c84cf14ac47942278756089c042852b066618b434780f7031a038c0a480eb01d2099c002859106121a2c44886b98d7204ba113c3ab044e22460ea852b11e6025404283330c5a04840c68ff51112164c0a48b8717f20ed2113c3ab044e075429588f3010a0ccc1ce83b701ee0634071812f075e13ba113c09503fb164c7fa4147812a22247fa4095812a164c1134095812a229c295868f010a0ccc316876900420edc0e98d9d158e03740fe83af075600140198c9511ae2ca412b8147220e293476c8890828f051c2778e72844f) (ReplayFast.packedGroup 6 0x1c47f68003086239c40038fe900923fbc4ca87370e7a1d7439180010926040c06d80dd1e0e3d3425880d4800300f47f780010a8612b426b4071800e3fa401e8fef07be021c3fc872100e23fac21480ae810f001c7f4803d1fde0f7c21f80010a8602dc2304071807a3fbc1ef917904b1001e00390ad1fd9001e0038e71007a3fbc1f389950e7e1cb405580010a8611042304007807a3fbc001801d010e10c42148fed1fd610f405b83e700e21fe43fb8721078632d402b8f9d000e4614146840b13320504301407188623fb401e8fef0002150c05b83e7022901061f98ff102a6258201ec00100e200f405680490952207c291862b10a100f625480c300060104038839507e23ba4885803d1c6d030e000801d0006148c043862f00e236246c59185051a0a6c14e8fdb1faa0c5c2ab8fed1eee030c1f484a9105e3fc2038c01d0002000c2a18d8b1fd202b40388fed136e10fc05b814b08c2165c3fc872102d6265465a8e711f3a021c21b85230b260a6c77d85ee80e302b47f480010aaa3ddc254811909d63c1c25c8070815b13a40004003800639c421880031ce206047bb817b1e9a064c0ae80010a863fb405d81bd0f0e1cb40568fe9087e26dc23340ad800639c40c08f7702f63d340c980010a8605747f680bb037a1e1c39680ad022b10a41058460815b000c738818102f63fb40c183e907ce3fc47f784a9105e2b1c0984003800214940ae806b022a3ddc0568fed00060f7448a89b70dea2142056c0ad1e9a05f408a8f77000236246c581751fde10bc18b417582ba42b47f483e3132a1cf438f895a815b04547bb8035015600040ae8543128a02b208ac15d000205d40e581db1e9a06540cd81150aaa3fbc49d875f229e43cc27c84211fd50456055805b1fda04547f881b1035610fc21e8fe91fd60fcc1e941b181561d046de41ab83361d7410c87930d9636dc1a2830306ae3f9a08ac03507d204364ca80ab10e5037e25c8fe881af10c47384001800210847f580df00020fbc7f483fb1fde0f7421880d71ce1000e05d8035156d00060d58fef1fda037c000815d000604347bb400380060652086c3dd12b606c43c34003800205747f6844103563fbc2a380df07ba068c25781c30eba089c0868f7700061502000cfed088206ac7f7854701be00047bb81151e0e089c0e1c3dd0385089e25781a30eba206449d853d1e9a13c41cd41c3816e11042a3922880033fb40d58fef0a8e037c1ee87eb033202ec3fc87fb00021c8438f8995196a070c73882c11f3a46147ed41ab81be06ac1f88fe88357048c7bb81191e0e06ac7f6416b8e422654738899902a747c454a412d9f5a3faa074c2d71e22391a06fc0df1fd203a47f780e1895a0382074c0df1fd204b42108feb072610c4738842f085a03a408c8f0709de05ac0248d891b1612e45da83e51fe21b04383810302ba05f429f8f4c825b03a406f89b7025a13ba038c4311ce210847f5815307ca3fc4222839300e2212c1e54071815600d402487df230e01c40ae81611b723d320b5c0e9099e036c78380df1fd236246c5816b1fde13bc113896d0b1e3fc41f2812c844f1af47f883e509722ed20b5c4b101c30f8c5da40df809203a46c48d8b103e05ac774910b0ae225b43548ba51f2500f607080df072a36246c5803c82d703a4024881f019604c400e882f059e2662098c01d1f3a08f41678fda81d303b424980e91fda12a47f783ad044e3c1c1f380b7049a03f409889d9036a12bc26b880d0e461d7439e80d5132a32d46e2816a849b03a47f684a90a8e3fba113c4a91fde03a47f683e709523fbc0748fed075a089c7f4854701fa0f4c7f5895917763b0477b422789523fbc0748fed07be0eb40a841f9888207be2a38e9a834b0f8c0a9c2ed132903a625483a91fde10c41d684211fd639c44308fe907c6035e1c98445132a1cdc8a484ad078901f68568fe8808b0fa40a8403d8b560f5a00ec07d1ce203047ed81ef1eee00747f6803d01863f54022828d147d030e02f80d6808b01f473880c11fb607bc7bb8199003a3fb42a58441008a1a1c33e8689015236240fc825f1cae0c647a68fe700ba0d8c86a407d83de3ddc0cc801d1fda152c220803d015211843fd871f037a03a475e81ef1eee01f404c815d02c2030a074c01d1fda07bc7bb854b088200f4054803b02d2486c038407d808a1a246e0822702ba00747f68441008a0264074831b02a63f9c18f81a51faa01f473880c1017e3f6c7bb8b470a960d8c38f81c280fb0114113815d06363f9c074809902a60c7c7ea81a5003a3fb422080a900fa3f5a113c2271eee07be06281ee844f066400e8fed0a9602a40de801d1fda152c220803d01522c8c3c341ef9fb601145578a3f03de36c2105c43d1fd5030e1ea8f4c808b00747f6809b1b12362c022854b0a8e3ddc7f780c51fb6030c7f48aaf07f216bc1ec83a10b55030e0618feb0132026c00e8fed0a963ddc1248e7100b603147ed8441007a082c134827504da3e747ea884521a23fcc2fa82b108860d3c29986430ff9082e04c809b003a3fb42a58f77049239c4220803d0152118c3e640c3803a3fb42a58f77018a3f6c04c809b049239c4220803d0726030c3e687450e8245e43c58e890a5a1022061c01d1fda00f4054826904ea09b47ce8fd521a217d4205878b21f5011602280c31ce1))) (q (ReplayFast.packedGroup 6 0x81a03ec61d186900ee03e84c7182607e403e84c7115607bc30e803a83f301f426388ab03f207bc60381fd007501f60fc807d0f3230ca03ec20703f201f43e381f903de18143cc863b15bd01f630e807c83fb18747a841f9875e133209bc13720fd07de1008a5883df081c0f781f7111a13320fbc1ef0142081a0f7c095026f07bc3cc813683df135426583ad176904de1db813683cf08f47dc41cb858629da0e1ca0f001a285a0dec77b18ed055e6cc8157070906ee1d5897c804f00b40138ea1099d06c616b880f1c8d06b6199814483571a6c86f885f1ffa07f435841a98ad2355410285d11cb106962e882c3040608ba0cfc517033703c40cac20505d60d443f487ae831b20941028fa8830714943b24181876e00720becd0f1c8d022e595808a821b00d4086417b8c3207da0baca070a9d05ae2b8879c82d31b847fd402b8c9200aa0aac69d0939054e28b8de080f715f403d41098d4e04220a5c70f09d6157a0a3c51504ea09dc8b041418d3644841a181ff1a161cba098c8b302a904b609d880b061d04661958bf2822b15cc0db81ed042e0e2207ac9412211038e650833d173d037e2f0814681b7148c3b640d7a10e444415040d581e21982068c04b0b29030e34e8eec817716746c040b584663a12059c20504022a12058c7070cea0c82057c5170cb502b62bb888a81271ab4688408f8d1e1b841948713092d02363478c02811718ac36f868f019611cc64a82068103088c000407d90ca028456840718a560ccc042818d0ed1015e11b9022808304ec3e4403b8c0a34aa01bc3f32215007600e800f006e2a04100918d160500de00e800f040a00dc8c68a14806f003c8af801d801e0844745830100da0b342458a6e801f0b3453f821109fa0c047d5400799f216e2001d1a318f5000600183dd00023af401b800707de3fb405b80570e7e1cb4038812c8007000475e8037000e0e5485690c71fda10ec00181ef1fdd000e0038395218e467c88580031eee047400390ad1fda02dc7f9843b0b2e01c47f580611e0e007400786451fce266451f919519ba164c025837b1739007605b8ff300e23fac0308fd511920adc39d8964801f3fcc05b859700063ddc0388feb00c22dbc3228fe6800f00747f480711fd6000475e800f1fda26dc01b80b7000d003e00e80031eee003c0388feb1fd204747f781a501ad00767f4801d095a3fba00ec0031eee0474007cf071fd201c47f580011d7a00dc00e803b001e3a2201dc01d00023af401b8f07019e01c47f58fe9072611140018f7700c226dc1f183e51fde3fc40a18ff3034605fc369875f0ece078c1e187e508160f2c2fa88c90c6e373405a80ab1fb639c41438260803b037c783400f8fc61f94861873f09c62c3a001c00f1fda152c05d80711fd6111c0cc80610e5600ec00e80411d463fcc15880031fb5010600789b70e42003c7f680bb00022ab475e401d801e3fb42a580bb00e23fac3fc90aa8007003c0018e71003a36246c582bd056e3f9c7ea8287086e10d41b682d0807700ec7f4800f00060104738403b87ba003c0018e711fda152c05d80711fd60e4c03e8fef095a02348bc803a80fb0f7400780031ce23fb42a580bb07fe05ac01dc7f90229003e0cc80011d7a02b40078f0700761f6c3d2878300fa022c047407d801e3c1c01d80011d7a033c0388feb088e066403080b31b9900ee25c807c801f003c1ee80ad00e23fac223819900c2362405980931e9a01940d680af1fe200ec7f790ad01023fa427883931d8224c4058877110d6150c29691790796165c2f886c1106102c6032801d014e11547f982bd056e087c7f3403b8166007401d80a6810342b47f480931e9a06d404080711fd602cc223819900c2067a040c0e3035a0194000801d014e11547f982b1057a0adc7ed8fe71faa2e1c18e8dfd066202046b940af87ca01f2049c0b300023af405680711fd6111c0cc806109f2261c8b2821901261dfc047c1bb06c20b045c38fda801f02b40578f4d00ca003c0d680711fd6111c0cc80011d7a007401b80b300ae1cdc39e91490f16023c38f81bd014e11542298ff31fd20e4c744909b0a5a18dc207400f80023af478380370166015c39b800f00f902be0388feb00023af427c8b5e815b000475e816901ad021e0f386cc8007000475e8169000501c604380011d7a10a473880711fd210847f68003016205a47bb89b700121cdc08e800f1e0d021e2028fef1fd6000475e8037084207e47f6403b80023af401b845108a63fac7f483e3095a001e17680568007000475e8007019e3c1c0688002800f001c7f78fed00023af401d83e70219001e7f680b100023af401d8dbd021a1d141ee89b707d21d6c1ca8ff101ea124c003882f07ae431c2778f9d147e178410282c722360e342c6407187e20f4a01ec7db22da1d7a003c3950a863fb40008ebd006e02dc00390c7087600f47f883e9230100f67f68395000e0f4c7f590c700c2467c7f9843b2216165c05b80011d7a00dc2a1801d1b12362c417864521563f9c3fb9187147e01c401e8e7080e3000475e846519ea09a45de8f76807b10dc2918b3305a5001e7f680b700023af401b8543003a0f741f983f100ae3fc439b873f003e1d74396800708ce10ec05340079fde000475e855d1d2206a478340039b523d32000c0071fd200f47f783e3007a) (q (ReplayFast.packedGroup 6 0x3bea1d0c32d08d108261048dd4873715247c7439581a248721c6ca270c3e2d82046c523000a02321c3d1c71e090abe15786570cc646421c2c4d517fd0dee40384b511a1016602c877086c7016441e410b80b2042a1abc05922990d3e02c8dcc868b01648a2432980b21e4a190c059239d0c7602c86d08637164c7dd43198bd6094c2f643179c5e2e82187c78506150c26272820a86070f3c37a908a85f736540788eb685db00043638ffe85c309ec5c242d581e2314a141c06d18ad09f68c68aee84eb026c32e426f82ca2402136c0f10361094e276820a830f35bc5e64181865a25e20b8c17104de09d46d241719ac209b46b2416f82de08dc121900282df336481a413f89760542098c06711ca2d22096cb0318e230d454084cb05c1022e72182e480c339b4175405f8d42354202ec0ed00e1016e2bb81b680b326a4096816f00b221744758171198a26442bb805b10fe1f4477982530c62260c462405b91fe017c0b788eb025a43e402c885d0d361ac43da82391a05016602c81ff00b601740b8816f06c2020a02ec05903fe01743de812d12de232c34d86b11a1604fa02cc0610116016c3d4817102de0d8409680590cfe053c1764061811605c402d87a906960182045c7bd0f5225bc7fe88ca80c304b403682ec80bb1ef44b788ff00ba016e0b7812d00b60d84356818080bb05bc02d88670f121ea40b8805904b62bcc3278171065607a40b783b704b607fc17582e501da0b5469c8ce517e20cdc1b381b51b3a04c202dc7bd02e2016402d805d12de23d40308299124d0186036812c80bb016c3dd812d00ba0184670808b030e01b44af418782e207a43de812d027f01b413e408b80b6032c0b88059053204fa02dc08b0f2a05bc02d898b030e0a0c45d418793161e540b7805b0506018402e87bb19c222f43de877502e2016c4b78ad711722cac447408b8f761ef43ba812d00ba018402d808b0f2a05bc02d805f152505c6096816f06c2081a0b7c12d121e05c4096816f11d6250c83e86b10bbe05441d9892f098e253a0b7c90f02de061a176cffd11c509f64b788fc830f04b40b8c00d131505be42e87a90eea23ac0b79189118905be02e805b01960edc4578ad7125d05a614c864c827f1ef44b7877500ba016c4498ad7076e23d2045c8bb12de2b5c67088b9111e022c45e412d82d2243c09f812d118904fe10082c30636268c02e805b00be09f43d0875719d205bc0da8ad7027e237c469830917c905be0c387d5240904fe16b805b00be0b0c100813e825b0bec176805d00c2016c0968971116a05bc194893482df268c18e812d130a1c3c17688b505f625c402e806100b6255c241816f036a2f92096c31d12fe0c0c4d1831706360174030805b00be0c642888535068a0c84187812d0f8611e43ab817101da1fc4497432193461c3c3468321028a148448f434586320174030805b0653338440b876b15ad0c8619588f6862f268c387831b05f6018402f832110821e141948317068a14447a1434585f6268c346816900ba018402f890712be0c3c30488f90a161db218bc2fb12ce18b44d1870f064220fc3b188410f0a1a340b4805d00c2338449785211a2e0c5a194c9630a6a2522190cff71336268c030805f1cc6264418fc6a90bc2290a18ec31b02d20bec02e806100b60c744b88913037205bc2418956863b14bc18cc96705f726a40b4890f00ba017c18c831b19d21dcc8cc830f05f607a447f431b85da22ba18cc2fb0c52268c34682ed02d2017402d8319112a242c38785191a2e23c44b787c30eae2b5c2d4890486330bec0f488ff00ba017c18787c30eae268c176805d00b622bc4bf8ad7125e35d447580ed19fd0bee17d899a862f017402f88ff061e243a17dc31705f625bc47f431785f6018402f87c10eaa3524731899111fe262c4d1805d00be18b484581ff1ccd0c26387897e860705a448742fb82d2243c4d1851d000a0cac3178efb0606123c24682fa8607268c28e8005065618bc77d8f810a02105417dc9a305da0164030805f115e25fc4cd901b0a2a1de430487551316398c44482fa85db268c2c582ec85f705ac4c842ed92fe26a4298894e85a3037c245416982d2052c4d1416992fe05a44d182d1127214c44b842d18416139449b87110d1a017402d82d1102e1dac3c2896f05da14b448f8ad712ea227a176c52d11ed0b4602e806119c214b448f416993460b4449b851d02d10b46388868d05a223fc4b782d90f7e437c176892f0a3611248d388c485db017402d893712de310c3e188af0eae2b5a168c2d100ba017c4bf88af11fe266c28a8d010c3e0e3446242d18e221a34198893716ed0af626d8d3b0e390ade356801c8557019c034809f1cd50a7663c822315f50a6e91182a8851b00cc4aa915c85170814540416582ca0092143c5690ba21f1213fcc4f019646b213bccef19e21c1a105c2ff0415099e0f58e00844f089c0a842619ca640020fbc20503ed089e88588868417089c506820b04bf08b40404259898a0542105c20b1f3509364c18aa4845f0cbc1c382851b19089e506814b18f2283464c821f8a6230f210cc3e31f71085e61f8b09182227e45eb847b0a2e1314821414b83be148c0a5420b83be1c442af870511b1080e4fc80f1182107f607889c483f321dc0a841ef8b9e054209bc33d154900ee01d8137111a) (ReplayFast.packedGroup 6 0xf841f285f31c35003e00381510dfa1bfc379868d0d221bec8b98431002e003c7048de907c6388427785550a8604946ac87470221005e66983e51991003e00380098d1e1a3471c4007800e005c033802900c633347114007800e003c10d80090b9619c437d90870c32184c01d8059057e1a3c3468691188a183c60c8c9b040a1a9c16b847b0dae15ac12287910de10166346868f192200ee37d8671000e003c30c90870c26444400485cb0d1e0034050803b22de1da402c403b800e003c34889430df619c430c90870c2600ec00480a1012a1a3c0068c8f19e5003e0078009000e1a3c18c400f801e02a403886ff00121bcc00388d90d1a1a446c140a98012028400383f3000e03040c8800906de165c00780a907ba1a343488d8307fa355c70b8d9b1bee381c05b82b9087e0d5c19487e50e6e3432060c0090d1e02a406a80c1001a03244d0812c819319c433685c90cea19cc06440d58012001c1fc83d113420f12064c4591d2612a2060c68d190231142988ca081531a343488dfe80e31bf437980d880130024346868f0dfe1bec00e815b038101663478691088d00265c3800f07ba0b3413482d302b602a40ee807108d21a3c45980090d1a0c046ef40098012152c02c400988821a445ff800900b33c8c65740098332002402c87e1196e0acc65d40098d220574078889d19c6339c004844b0e6d01c6166815b04d20f7424e8f231965003e8f781d306ea0df41ee86fd0d1e19d437f86f30d221bec0078d6b22fe0844459822f113a330c1348edf04ee1f840b18d2c801f077c1be80070d1a1a440058d831bc5002e347868d0d22396c1028ad1186d001e1ee800f000e002c06480c103ba100c26080710d1e19c433686ff0d1a1bec6638497038201e62e2911680e31a4404a80c10192026c04c868f0d1a0b242538add09fa120c6598ca31ae235dc60c9117132a10fc2cb873722920f1c1e484851c3d002e005867100e212ec007868f0cda1a3488b85c5210e016c37e84a908de3d9a005c0710976001c00783dd0dfa01e400584b51ece12a203cc48304d2382433885f50cda19d453080790b2e17148889087228e35f46da81e301aa04346fd82b5060e094469e87971b5245e42fc8d18821b0dbc6f440d58d1e1a341028b5a80f31a3464b822d0ca6367c2d08e2480e312ec003800f00f20354038816081ab001c00786fd0d1a19cc086822d01aa433a086c007001e19c433685c508e501e625d8007001e1bf4347868d0ce6445c867807901ab115422c8f670a020dfa03cc00f0d1a1a3c88b80718ca2433a003c079000e028416940078d22250c347806d15a21acc42e880300e20354348868f00da2b444a186b310ba200c03887bd012a19cc0038751094230e456f8c2101e2277c69784131a662cfa06ac6910d1e01b406a40798d1e1a440078099013603240ee8403012a13044a1806d0d662174401807100f203565f38531181901e63478007094203b4078835313bd01c634880950d1e2ffc7b48c2a801f03548f9911b014e07740078691199e41fc684400f80e203548f9911b014e1a3c08681ff116611a4346868f001e03148f986fb057e1bf437f866f0de619cc5cf818516ca02c419b83650fa234d43d4889700f20baa0c2c68d1d2a3282086ccc7021a09046b5410d8d1a0c0206ac0a100e219cc69a84a880e301c401d860507e23882038c0d5021a0284038410d8d1e1a341e8841480e30354086868f0d1a1a4460c8161059e029c04a8c4f0ce219b433a86ff0ca2327c2e09111210e2fc45b282d91db61b2407689ff0d1a327c34880950d1e313c374878500e10586347868d082904361ee868f0d1a026404d80c501820b2425384fd1a8232cc4ca8739230e1a440868cf502ba058466f8d2301ba3ba206ac3dd223612ec06081dd199e1a4404a868d0d1e003c6278c1904d203546ff81848977446c8f980a6882b445c239400b814a026c33886fb0016105225ac6710cda19d4339841b1d2512a6347868d0e99129e34790b31342084224ec68d0602125c37d86ff02b607041198000892f47cc34683010d1e08446b587d9226a0d7405983431bad120e347868d0b9911ce346864d0e4e3892234c68f0bb5105662684b6878b1a3c1088d7b0466366a1d9c33d10250dee29283b282130d0c16b847b05ce1e9c3d787a904c61d843e8849b06ce145c1a187b50fa221fc86b810906ca3bcc15d80b90a720d8a162c3c30dd1097e2cb825e85570aac14c40d3844644844948415100e0dec07482c1058a18f406983c483031b840c0802487671b841d9446797823f020d5c09503561c5a232c51701a9118e45f8c8a88c30ccc426445190a603c457a8f8918d90e5631285730d5a024c2f8839488932fac4dd444795a20f6a21bc095029e2b4421b444580ce01a458d444385be39921eac06d07a910f649583a0870b134c1c2443b949e297469489b8886f1ab4550443588f630d220ac8d10dc606a2207c593147d000e00184d1217d0f3e1e78201094d1036057875113d1102e52784051371102636c8f44880b134c05743fb875e21221f7c0950c0a45bc2a643dfa16618bc30343db93e602bc60443d5812a15321e7c61f1b2246a21e5cf551a9d0f160d1834e802b0cac5e280150a510f0e1a182d70f121df43998d4c842f46246d092048407080c10b43b3865a))))) (q (q (q (ReplayFast.packedGroup 6 0x36606c8041911a0034020812c81b301043568e39000a1ab43078007001a01f461d885d0f7a14ac0e98331231a01340768189031e04d43e480d9192a10cc49f40d98daa0f541f78a71166214bc595805880fb2c14059918c80830034649815101d6010406c80db065e0f7c356800d0a5e016430789f302a21354692885b10ba1b548f5830d00fa14c459f8427186501f6298807c81d701040068c7081b700342ef844681b3001c0a8804102ba09a41b086ad0c5e14ac04281d323fe0e1471c85f3000a03645948107076a421c57640d99d063e1c01a819905e901060208079800e1c4c07540418e260cbc00680d90c0a010458282d70d3644e40768079052d010600380d90c0a1c4c197800d01b618bc056908d042601640818c3b009a21743d487bd008203b462884488207001c06c80db065e18bc10980590a2200346478bb70e91036e302800d138a27c416b8c3b10ba001c3de86950e260cbc31780ad0426273c02c88e706920c2c30084f681b3001c389832f0a46051206ac29b0065034e2b9862501a247d402c8389182a319469a403b8c4a05ec01d40c98476412205bc6d50589016612a80b70b160162060c2d706861eaa05bc0c90182319c5c28aef016e0b840a08c6881930a0c63340c198ce003462b83af18ae02dc5358c6702a208042ef827c816f032c02c40a9987621743de88e701520c2a058c32d03923b9a043c6211d9101660438c6700b22bba038c3430f521f445b6405998d21b5416b805913d21b245fa825509d61c3c29089690ab62694139405980b201c41708b8518d22bbc29d8a6a80b3021c12a80590e1e319a02cc255015a01c45c2808718ce02c463480b70c36315c5778b4d1c86317430e820506721a846308e95129615dc02c40b798d21b8c62b8aef040a034a058c25509d6037c6348aef13d22d347218c5d0d420ce4682822301d2057c335408780e22e14058808718d22bbc13d81408163021c038820723ea02c45fa8aef13d203c414c8ca5169902c60a783b718ad02b600380da815318c40564079a11a3142038c07100f2319c043c14f18ad01e60388c6715de27a403c8d0b076e0ebc0ff8f1917e901e616b83b705aa2fd2038c20b09d601c403c8c2515de06fc4f4407986122fd2038c309012a094c0a889e715d22ffc17d8c1e80cf019c0a78b9280cf053c6498087040e053c038807901620d0c0548823017217d434d86ad222e122c7288b1704720b0416d8066810f053c1a18079010e02a441181b5224618c446d8c710d5a38e4260846f0ab902c621580a98fa6217c83e87cf068611d416b8262810f053c4f9407980e20d0c103869b0d621ee4433878906ca0ac422785f51046066405c80630c8101c603c814f0686165c103869b0d5a445c24586b10f72427c111862910c6216c31e8b5917fa1d4c84187b304b60664085889b05ee16f43d2807080f3165c34d86ad222e2fba038c2dd02fe169a033c81d0cd6113c320819900c71ca41904059848e184c3188be10462207201dd08722d1005e0fe8ace80173024004c0f113e5001e02c80170016002401d80670df6001c37f868f04223a7400d82a511661a348de8243046e365c6cf85f307ba367c2cb8691105e10a46c78d93010a428c08187e500c6338a033c0590df6001c37f868f001600ec1088e9d00360a9445980170b2e002434686911b8e36148de823b1b9e17cc1ee91d70852370c04290a302061f9467580638e7e2ab202cc05903da012c6604059801600ee01d823d018100ee00380a91ac9005e00580070d1e1a342f5911700ce373a005c0070d1e1a3400585eb222e0efc6e78071000e1a3c37f86fb03d600ea005c00b00c6021c02c8017001201e2043c0090d1e1a341ee85f3239901e6347821100f216c4038407982a21a34347801d042219c433685bf07fe08f46bd86fd0d1a1a447b38dfe80c7005c00585b7047a018c6be4059800e1bfc37d80d6802f001c37f86fb00c602dc00380090b2e002c6e785b71b7e16c46e98dc7002e32fc0318d650ce21bec10084291b8612dc851828f0fbe36948c18086802f001c6e3806307c23c8c84381708017001c34786ff0df60164003824304823592004c0170012001c6e5824300150026004868d0d2211bc6ff40098012002a00bc00b0d1e1a3471c8017000e1bfc37d83f500f202c405bd087054102c61fa8079210e02dc22a86310982005c37d89cb0162109406440b180161bf434786ff0cde1bcc37d80d51d52236c06c833701610366347868d11b6281400681c30692288a06ac68d151d03260038171197e32cc1358cba816f0fd400585cb0d1e19c4336868d0b7e445a03cc00b0b961a3c338866d0d1a01e2054c2331b09002e0058007016e032420080a8819302dc8b98007015102de00580170d1e1a347f28d7c8017005c00580b707fa35f2060c2371ab902de005800707fa02a611e8dce8017002c00b868f0d1a054405480b70be6388205bc151000e0f8c11e8dbe815335c41f18d7a8017005c005868f0d1a0fdc2f9400b9afa38848f6846f001501c611e8d7c80cf08dc6cf4063800e1a3c37f86fb00b307ac843803b9d3a084200bc04b000e1a3c37f86fb04223304007c4310535001e003800f0dfa1bec6558850801f001c0a8868f0d1a003c00b8e0307d217cc7044017801e001c0a8868f0d1a) (ReplayFast.packedGroup 6 0x280a001c0db0006032c30280430027108c42e87a9011e181400984d10285000e0218605084621743d48025012a1814085871b00060f3c10c410b8f521b54110408f95aa181421188630ea62e246098ca9181d010e021821b011e08bc8da810b040e21743d4871b0443198c36b91a71519081e302834082171814085885d0d621a6c19d410b8dca46d450091371835023e103822f0086181461d885d0f521b5406d808f04423ab41c68a51076e1bb408580f113710886021822f0c0a30ec42e87a901b6089402c82210a2e08ec1db8a4e847729441db8b36844b1b9c3028c3b10ba143c2048224811f023c06d422f81b602341034225876e2772110c0db0dbe181461d885d0f5218ac10381c3137246244e340db844a0884036800d0c0a30ec42e8b0300da1ea41d680da845330ec42e87bd0f520172110c20700da003411081db0e262212112c06d192508860368df484370eb4026421980060f2a0f9c0ed03e5026604c827483cb18bc2c18438839b0afc14d4191866214ac0f2418d8a0201620bcc83300b1052657f8b91078632220a3c33719ca28da0a1cdad13d9048e0918c7d22c1048e37382791d4e1ddc3ab90df0fae0bac0a38368819f18bc2918140818f12944bb403da15a05442ee818d0fce1e3c01e8205000a117c2c081cd0292031c10c84c10aaa048c0a186c70d82047427283ed1d6a3f0477f84cf00aa1134067842d085e034c10d84b9069e31fc0c88f49045205e40f0421b85620aec1224219840a054401e90ad039a05242c08221043216041028151007a073485681490442082c35f8b8702a242b4105800504360f8c31c4221800a3ef435f820b170e265c10dc22d0252451c1cc801b013a0ef20e6c21b007905267b68f6f0d8e0f8c7b8403d840a05442ee8fbf04423f4401e81271ee500f610281510bba08847e880531f7e42b47e58151084210c47e68e6f072635fc092811f1d723c0c67a80cf007a07343a28e5d063a12f416b856d029108860a885dd040a42b4880421b8b0217ca109c58f015d06b60788a4e8293131423d81490e1101768e391cb03fe0172003c007035907f6003821283e7001c6ad41e5800e20a20eec0071861070e0038c94836f001c48641ab800e191a0c9c0071061063e003876c8313001c4084185800e167a048c007012105fe0038c2e82f7001c87a4171800e28ea0b1c00711990586003837882bf001c4b6415b800e25320a7c00712e9051600388208283001c492413d800e4412094c007130104360038e1081df001c85b40d3800e1c1a057c0070d1502a62968ae28083053c02040898112005c01f859320ad0226026803f03fe02247aa8ad48113005c01f8089040e164c00b81510152034a044c04d0d5a13bc1b080af007e07fc00b854303be250c6d18f3701da03bc0948da90b263e1c7b0819301121e0409e407790a2114c8dd404d876e005a01fc017076e013400b803f0a56032c68581510086025401283850d6a21745b1810b1006128407687bd16c6081c1988d37079646d41c681d3031201dc09a834919ee46a41388a12821742fc38d4043800e081c021893e809b013402c8017076e342c0a880a915aa043400b8d0b076e054402680590152042c42d908310ba1ea401f81410a5e2ffa0a0c695076e14ac685835516fa3bcc1a1863117fa2f340da84210852158489f80e6821b005c68583b702a2013402c80a91835042e61d8ad90d6102a626987311a41013600b89431a161ac400b8573076e06dc01f8b2b06e618c41238d0b10ba1ef402680a906aa2ffc06bc24f183502a647d87b91369013642e8803002e15cc1db81b7007e032c5958d3508f218540a884d3093202541aa835910ba1ea435682cd0602390c8d38a0516d500fe0a880171a1600fc1db804d12861ac442e84cd10061ea41db91f51a1602a44ee840d03e6042a054cd0b05ae1ea41db91f50c5602bc60d809301522cdc8d38299149d013656a8405138d00fe00b83b701ad004e8ee86af10c61d4c42e883917da02bc4fd89c713ee280416b918d009a15bc11286330b4a3aac01f80ef092a168c47381e508fe11f418e8d3700261e5c30f92070c15035e0a880d709a60434088cfcf138d043600b815101ae134c68586b510ba200c08680951ed2054426980af13c1043668584d30d6a21743d48207011a042e8c4840a81af2b5400380171a1605441d5862b0776042c36b869b0d6221743de87a9040e306c8c48a4f011a0cbc0028bff035614bc02c851d0bfa2cdc192836d06d6035c51f410b9826342c26980af13f5040e28e805881b301643a88bff0a5e03641008a5281b31d445ff852f1385005e036800d801a2e4c00682b7001a005c020c0671605005e581804101b2005c64940d9945e0a8a00bc0170786219a020c00d02a2010403389c5052a2b3a020c20701b22df45ca84d3002e21744018041146e040c46d404189a6005c42e8b950daa081c0208b2b00b2143c558871a820718c43a88e6900b1036606c82b681d7113c1b140d9840e18a419980d9146e3c2400b885d10ce1ea43de878915f20d940ff82bf0542091c4388a9f07862d7206ccf09002e21744338041159e0f0c6064041840e16441108058802f349458e400d8082003443280170d36003406c86b310ba1ea406dcc091b2a27ca00bc00d01b2271456780171f85)) (q (ReplayFast.packedGroup 6 0x6761d583bb120102c6006801c814f0134006c0a700f20032053c32d01260534317808503261c54578819d0a560214058814d0e32029c13581cc828b051482641cd829a08ec13a400d801a0282010c08f01c6228c075400d81960214199852b0c5e1b8415680210fa21ea4006402181960ab4042862f01d6073415c82c1057e332c01042c1a242019a15cc33304ae0a6c8498b20839b021419980cb0c5e402c6ce81b506d2073438042b788f6127a144ce2705110ad644682b5029607ca15ac00501da1c4c0ed85251846158421981c2828b13e47af401f876e0ad400f8c8d027e0ad435485cb0d0a128c37a90ad084216fc2e2908708aa272a00fc3ad215a172c15a813f0d5244cc002801f06122ea200fc3b90b960ad409f86a92266007c272802715a626f40898145094a04aa15ac3b705670eb471c42af845e0632156c205000504fe1db83ad027d0aae3a78f3308ed0a8e01f822f09550a8658385d1160505261418b068133054482940938292024c2968098852f18e40708996852b040c131827482a30f840a8405380a6054202ac05502a10a3e1f281508507175c0a842818bba054213fc3e702a109f61f5815084f70f040a842798992054213bc4f109210166281805884eb141402c42718a0e0162135c41100b1098e20c805884ab106c02c4253883a01620a6c14d00b109462468058848b123c02c423b8a3e0162117c51b00b108a628c8058844b1b7c02c42218a5611820fec6a521d9033624980cc818f0e6406340f58bc203d20eec68303b906168fa8298819b016c04a850f066207f402c405b80b608941d681510442137c1d4822f00b2121c5328959218e1084156822880b708841228627019a1384112818504ba016c11d4245844a0914127c3b70005091611280dd0a2201642438245105a1df41278e4700cd093e1128f3f044109162c0822501b60eb471c8920830b137c75040cd848a08941d68151040e142c08a80a10a6a0f0402c835f0b52061432680cc848b0edc11240cd8bd20334837423b80b208be28880dc84530d640ba863e844b022428b80dc8443037428a80d88437419c2588f2e811b0b6416b808c843316b45aa41238372048a001c0031921038e00180e2840f000c64b41f5800620120f9c0031c9107a60018adc83bf000c5b4418580061c9a0bac00314110526001915a8287000c627412d8006136208ac003188904460018ae48217000c5c640eb80062e7a06ec00313fd036e0018c9a81b3000c64040d580062e8a050c003194102660018c488127000c642408f80062d92046c003154d022e00189e28113000c60c407f80060234627407d80060a048cd8c9080db000c13f406780062c42026c003151d01062798058807f121c02c401781720ac4075400d83e60baa001c00d007e032c001400d8006005c01f800d00da1ab488b8c9304522d62001c003001a01b40208ecf00f90106001800d00da321c026804105e63312026c003002e00340368a9f226a2bfc2ea893c8083000c00b800d00da2a144138a7c8007000c00683fb084621743d4809303fe005c8e38e43234e289a00bc017075e0034020804d059a388c1638653007e0cb400181ab0aa60ddc1c1843c809b003411686ad0bd60dc4020c00304b600fc0ae800d0d5a445c2f5842310c61e44020807f076a07fc12d82690bea0afc149824501460dbc40a901280831ab4006911700da108c43385eb045a0c040a488c11605005e00b803f001a000c312834b072a0d1a01fc041075e003435685f1000601041db88a903fe05442ef803f0c520034211885d0f520aac1c34041807e010400186dd019e086c21b403f801a01b4356804d011200fc2ea80cd15fe27bc60280670142114201fc08b040202240268211001a01b435685eb003a27cc01f8c0907b635fc050892d1b75022e21d8089809a0eb401fc211007d01367e3800d009a08048c68423138e21743d483b705d603c456a404d800600340498a8713720edc0ff8cc5035a171a021ca8705862e5a01dc2c31571003601d806d009a00ec036800d00861ab4050801c809b010c09640478a460612021c03b00da000c02181e9008e05d42c64047800615dc46e804303ea105c195803b00da00345f983b112a9010e01d806d0006010c36e80cf1be9010e021803b00da000c00686dd0d5a011c0b187150666021401588dd0c520ec40ec83a30132367459782d301ba0352023c05900da019c582853515bd010e00188dd007601b4023800c8077000c01d83af02a2177c02683850d6a21744018625011e010c08a80d88087000c1d7803b02a2177c02683850d6a21743d48625011e07fc8fa8299011500ee0018625011e00ec2c981df0e26000c04689d70842148c2b0403b875e05442ef800300761ab41808043011226645c383e720a5022600186250b26023a021c3af02a2177c35683010111000e10d800280273f4c4ee400381b6010c00180130c5a023c0ff8605231a2b547e480cb0221023e2f1803e8027036c02183af007e07fc04a860504320aba001c043012a18140018b63011e004c5c086968027010c06d86050025023e001804301b6181404780138196004a047c6050846218c42d87530f66042c544808f142a1ffc548410b96c6477404a860502162d848ef91b5213e2c2a085c0950c3e1a5a047ca2909f6) (q (ReplayFast.packedGroup 6 0x42c00e884707a6051405290db191a03f40bb809d01cd042e00181090c6a414407090450b6e0004417911c8213442c82880e1208903be00186bd0b1e057a059cc8304f2311a049c093016603ae1db85ec81670edc05940dd85063262059c0030072011c06e8c830e1e148406b818f1c6a02cc0ea40dd8a1a324c140820901ba2a42049c003008e1aa404991332426320a049c0d90072000c2f080930166084471a82cd019e036c07091ed1f5d024e00185cb0bc2011c370832b0126320c28680dd8072075c64990bb1939024e001870f1e79011e001822f007e003406c82a31d2e03e404980470d520ea40ad4047808e024c19582251e7a000c02383b7045e024c1d685ed007e036474b800d0e1e03ac750803101b903ae01c82ab044d024e1db83ad0126035e1408c92812708bc01f80d7076e036415183ad01f20174210826301d6024c4e489f523c627f2075c0031f1a04840ab409381ae0edc06c82a301da024c01f80f900ba098c641851517b643ba071c03901260b9c1a887a9172a28dc42a40dd92aa095c7194047876e0eb402380d90842036e01c8211016638d416681c3019d0366272800281af000c01f8c8c81ab00e410880b31c6a0b346b340cf807208440598e35059a3eca066c00309ba1c3c29a8e750842011a064cbe90162306c2988bfe8163306c5f48ad50072000c5be853504520b5c1a1869f0e1e13ac038855f1ffa06d4119866a80fb161401cc00305fe00e2030c22d000100e60308ae3000601840a5803915f5018600180c9016201f40a5809500c2082c2608081187a00e48278bfe819301841164039816201f401c87af0ec22f44064403980c208b406680610072033c2988b12819f365406740b18162018401c822d138e033e04089f6819b018403e8c0f04be2b52058c0f1000601f40a580b117fd0186001803900fa1d6445b85cb00c2052c04a8bff13da066c6384061800602c445b85cb0eb2033403e8543012a01840ca8c3480c3393403082051605033603e80d6819314c460d40b1807202c4298803900fa306c0788a00816301f44f080f117d1029e29780a18476073201cc1d30071024e16c82d71551023e2988c788073000c3888331011e0e3c6b6814b032600e2047c0030e2200140b1408984222c640f583a680fb0c24001407b800608b409486851d3d01e635082d70686030411a866a80d3000c35485e11cc1019e0019111228e0c0c4634065987a2bdc2988b0880bf04dc55c405b896230f2026d03d01c2442c81b4041800203244cc8b8701310086326807b1ca900360328068800700341db8002803b0f4c0234003800602c400e8041009a00840ae817500be228c06a8531021501360068003145e0072020c0030162023a001c00305660032001c00d00b6000c050804100f242ec06d40418a6a045200ec01d004300344468093001a01f401083b7000601e406d80a1011e013403381f505110086020802100b501060068089008201e40a14089801a093c006807900fa077c38b80db0ad608148a1407d819e04e402d800d0142013403386d505220edc0f4407984c6011a02ec22f01dd011e01f82ae80830edc0064021a3fe0036044802101b2003402081f300ce393408a400d811e022402380dd0db600346134047811e1b6c0108095001a1ba43be878500ba00840238003011e025400681f51311011e006808f0042025406586db0dd21df40ac402180f20084044862b008e023c066807c80f3148c01087130112000c03c80dd014e023c023818f0c4e07d47cc80da814f01e402d807d822a11ec15a8f01239501e60018713056a01e4198807d03b6064402681f5011e036c125833f07160ba2046c6d508f61a7c3774021804207cc044805b001a1982010c02100830724020402182ea023401080eb163e0132045c223103901fe07882b680db14bc131405f9706044427f808a801b01b4001808903d2019c08a80a108f6187406d86dd0dc6186c0d5810304c604240a0800d011e0b6c02f8cbd0a12081c123830f0b69017e318805f026a09d2036c07f031a0454036808901b2019c0f98e4c80ff063406d861f022a0134036807f01ba003404780a101c61a7c0ec870d0bf6029a0ecc0eb10fe3454441418d822a0224084818d035714d4050418d8a4615cc8fa86e70c36098c1d785ff04b20eac1dd82471ed220048cc8295031a04d4122803304ba33dc047407d835601f20acca51009903be0ac8270818f149c46b862f0d52034c5bd86c30d82031c750810d01de22c48f991ef1ce5031e317852701a61b0436185e50bc2031c1c04099851e0262067c109001a1b840674109814203642988114801b042400681d784b618a408c86870bfe10a416f8701060900360848143001a016c07580a1016e019a084c3b701120284249800d01ba07cc075806721fa042408a41cd829a01620e1c27f1f61029e0f982e880831b8405381c30081029e07580a70142019c1a182d7163d02c6058813982720106049804080d301a413840b183921b840e180b083931bd4006862700f901060a6804100d20732020c1cd0082072411d832d03b210a40c541c98dc2070c196823b014a016434491b680831b84196823b01a60034012804104aa0732020c23b001a0094128832d0886072427a80410065072638a81c903ad0946128825304e1) (ReplayFast.packedGroup 6 0xb847ec853104a1026e01c813f0c9a095c09780ed03b2050433e8ce5009a07cc0ab85cb0126000409f8fd9028e008c12f40398072015e15d81ed1ce500e601c813f00ae0994026809300b7266451f815712f9015e01c804d013e026c05282c508a60f3411a80c5025e03dc07d80331bb20d3201cc093000204fc02d803900ad03160c88e72817707640564057806e1c2c02b4039812604fc0268039000200dc15d82c5018a0e44719867d028608cc0ab8467052602ea062c2bb018a39ca05dc2c505760e44719867d05be050415382ef042900e600080370072016e78f8e0b206e016c81e405f806e078405d86f7187a14d402c403984be088c01c404d827e060c049803700be17b40ec859303660aec16480ad076e0134125825104b229ca0d9c13f030617b42c98093147d060e0f9805e80ef117c03b413f83e2057c17a82c5040e007413f82428127024c843813f045a07240d9814104ce22c209fc2bb058a2912049c22d0392050437a86f9038102060c680b7160500de01b813f010100de01b8de71bca0bdc04781d903e605040e4822d05760b140ac82570bda0b241ec8183207a071412f8093040500de17b8037040e007201bc0b303e600dc0e4814103b202ca17bc08105eb07240f8815f02820ba60ec800281033264116808083cf000402b85a11c2504fe0af81f08007000c02fc05f003a01de01b822680bf023c89d805f076e04fc2f680e12091017e174805f17d1000e002808f039206cc0f881410dea1bdc37c827f003a01dc00180e103ce4062082c4ad0581000e0018210811f023c0d982f50209000e0018868820b3b840828d8685eb023c0f8815f058a081c00e824382a211c2047c243187a023c64c4021804237c2121c24320ae0bd430c82571dc10bd617a822d03890bd61219057045a0bd41478abb0103020458942f587b209940ab897d14e5090e12182f520b216642cd90471d8e000217ac5cb03c21bd4141822d00423852121c2c50486407a114c53504520bce0ec855e843b076410e42ed84c60af2030c12906862bea01bc151006e09fc82340318a4e2f0a014c03104fe00a2018d05d01c24192014c15120bd006e018802900360182174c25904f22ffa173c159147d0b860cb828d0d3230b2155c59302f5017e4368c2c807300e402f403b807200ea020c0390081031e01c82aa8007031c00141678072059a16ec0391601075e01c81d6808700e402141478072051a16dc0390ac90b661bd80028303060400140158072005216ac31f00050b4e01c831685a30bb400140df81be000a15ec039057903d607a8002859f00e45d442cd807238d2165ca4300050b2601c835c82d705ac00142a780720a9a04ec00300720272163c0390f350b1601c911a858300e429b42bb807247ca0d9c1b300050ae601c900a856f00e418a40838072020a08cc03902310ad601c8ba680eb00e403a42b380721c92157c03916f50ab601c8ab0851f00e4799428d8072251a144c0391789025e04b8002850b38f400140f381e6000a138c0391761004601c801084df00e422b426b807228da12fc0391435097601c88fa84af00e48154255a116000a129c99d0005094601c8e5e849f00e43a7424b807228b2122c4e7000509066468002846b25cc001422f8b16000a105cd690005081e01c8b8683eb1f7400141f38c96000a0f8c635000507b601c91ee83d700e419a41e989da000a0f1c4eb00050786852800283bf184400141db8d86000a0ecc70f0005075635f800283a71af400141cd8d76000a0e4c6a90005070e01c8b7c835700e448841a1807227520cbc03906b1064601c81e0831b00e45c9417780722e6a0bac039172d05962f0800282bf1794001415b80722ae20acc0390599055e2f3800282971b1c00141458966000a0a1c46d0005050620f8002827300e451a412980722e2a08ec0391579045601c8ba082231b04001410b8d8a000a084c4dd000503f601c8b2481cf00e434040bd80720b341088fb0815714d42968c828133164c4344073800600e41684065915a000a030c3a102c9015601c8b8280a70e84137404b8a46156a01ac2290ab500760258003003a1cd401a8da90006007402990530bce383c10884ed20a20bbc10a81ed03e2000479284af00aa1ec43264055987a415405e822316260c445704053800600e400e85cb0f6e00d46d48e0f000208e480e902b23e641541ae859b1532019201ac003003a1cd401a905300a6383c00080550472407202ac0030072007439a84ed006a014c707800108da19f482982cd20560a148f99055064e0d6c2cd8a1b2075014e001801d006a414c39a8fbb046a018201ac0350097012c88e80008097000c00e8735045900d6001801d0bce42cc4be88b30422012c146803303c607b40f59011007209a400e8f5f22a640748f9829306b639fc81d80ab006a1fb48898d62803b00e407e800101ce042c04d801d208a0f4c22d904d20aa0aec799903b0212454c02a8053203a336c8f282cb0e8201cc73f401d8006039c0ff801d09ca026418d8868821703f4073810b00d20f6482285930131042e00180e7003a13944344109803a06840cb8f25023a3e1207ed11101cf4474000800301ce0c0c11640e780063eec00e84e504824474829800100ce17b200ec03900060424354841f036641440709045004e)))) (q (q (ReplayFast.packedGroup 6 0x52c0da811b013200446f9801d005600f4039402b90fa161c037401d807a30d2008c001085a00540ed815f000a10bc0698165118e052c0138421023600ac2e581c9036a0ccc0c782cf02e23b7c1718275032e09dc057856700221a64064805516c600742878da713ca0ecc4e6401180220974028826a805700540af802b1d66073c2bb844504e5005600081270029011611d8006805b0eac07a40158392077c37c81d9005a01140f6828900ae0164328804d0029016640d825b1eca092200ac1c903be0764016800900ae011414481ed0df21bd415786eb0ca207742e080150af602fc15488b302fd01360e4804c80af015c0cb81c903be07b4016800910e9015e00081c903be01140f68121005a1bdc008800908ba03c406483ad0911013660a85710ca901160f6802d010a00040e381c903be046c09086f9237e00b437a82af054a421c022839d0ae207240ef86f90dea00b4154829b0e0101160e48577035d00b600d81c903be07640da804d000207240ef8121005a076437c86f7238209ba016c1c903be076404a804500b206d401680c900ae01541b487d10f52200c6a5402d808a00b420183d112d627840648057898614c402b405980060b3202bc1590392077c37a80cf02de022412a402da15a072401681c903be1bac37a9087228e01ec2bd91b9084217fa022c1c903be076437580451d661154229807b0b8501160e481df03b206d40ac804500fa0134436815902de077c3758acb16323a3c5938090809b29dc094821715f50116022827f04fa40ca022d031008a40d2021c86d093100e604e8c50806f16045db8037138e056c1028039154a0cf43e5813502760a5201cc58103ae2eda01bc15b04a62bec1108aa50a5e0bb201aca15176e020c5524017818224a48908199002d007623e851103c6076400e8b03192636542918070803b054c020819a8037036400e8d13007e1b64533801b02b604e4094850d05220edc156401b803a299c01a801b14ee2bec10091211905006e00e80d91a2600fc00d852d14b9006e00e8035006e0364689803f0a1a150c36c820105ae0e948908857010e0cdc5b389ab1926006c0ce403781b2007468980a9007d007601b8039003a0b0c7c18201042e44840dc8a00807300e40948115019a015201cc03915f62c4c0668ae28083172c0a481c9059500e601b82c30402448464183ad00720edc06b4039a3121eb43c882c3040244848398c9905aa098464940378002297406c8527152214c429a8a7705e604841514035858600d45338a76806b0364689803f0a5a0b02017c0010586000c53b81e3142a08bc4dc82c1045214d40da81211d5e0a8c0d640038a620b02000c00103d200dc01c80030bda00d42074003800600040f48039005e00dc0204039806e000406c81e90006072403480390086170c2e28577234a133c08940438006000401b81e900d203642678113014a333a01cc00103d2000c01c81130576036401b8099147d00e600080d9006e07a403484ce806f000406c81e900ce08b2017c3d707b200bc0528112806b0004002800305760b14103811312a20f6407281f903a6084a00cc17103c9002637c86f5210e44440b3400380120064001800101b2019c03480350002036401b82e70572043c1cb8976806f2ce410840358002081c0028a3f042226640888162805b170c43c86492371007602a85310229006600081e9000608b42958005000200640b18085019618bc0888a95008225f462a401982b2266451f800b8b2617b2001c00101b2000c004800b00ce01a2005c22d00060024002800b05ba103c4cc400b8002317c1eb804101de3ba2001c009000608b42f68869152900260f48000800700040f480010006002c0888009050208144348fbe8013025400084c10192002400e400b8392000c04a8001098205142e5800b0032032400ec01d186a3934581401d95ea413c6154019812a0654064400b801600040018095098203240788013138e1fcc404400383c600060008003003207cc0ab821100ae04fc1168a3e8033000c00c8001011e00740ab83f7042200b401084ad1f710086100828a803b015c09f822d1331000e02b80030002056409f801d004200d413d8042806b0004160402181c2407a00ec0010032056409f913b003a0b0480c401d803204fc89d904703b2050433d8037095e08a429a8f210aa236a402c4019800200640e481f102be05040ac82e88033007403b8037003207cc0ab8021005b0004108815903ee0b047d5402183b214d401a4019803a0ebc00c800102b208b4010826510f628fa010c45b051e08b400081590042055c4cc4021811e000401b821108ce151c53840198002084404781590a8e29c47dc81051f550006049804d0042000405282c5022628fc4cc81571165000601c8021012604fc04d805b0576095c089802f04ca00640008bf7016a097a00cc13f0042013402d82bb022600bc1328019005a254412b8da9012608540ab805e80b7026c01c804d012604fc02d82650ca600047ec81e704bd026e01c80211b520014026809306560c8c344867d01ca050c089813302ae0aec0bd8a3e807300846d4828f049e2dd40cb8131064d0086026813f01260084147865301ce0004770805b04ca079c61e82371c19008609f803901361934314802104ae024c00080370146) (q (ReplayFast.packedGroup 6 0x280419984ff16ce0af401b802d08b225aa01ec005012a06e474380f106ce05cc15f801900d6206a01cc11516260b5c0418075003228040dc87aa805b25f43178d9d010a24ac665805301ce0a6a00ec00518360b2c0e480011626311c64c8c9308f62342000c0051626000400e862d005a0764165820b0cee07fc07980b11ffa1ebc3b08c471402145c03f402d9626320c0168029188e06fc500402d819600760028b13000200b401e8095007207242b880df0dea1bac76b9109015e07fc23c8ffd0f5e1d8460d801d093100f616a802d00730ebc06e402d805a0b545898033822a32644218a90805b05641668b13000240d400ec3af016500060f4801d03c6320c31583ab005a0f5c06e800102b20b3478e902f02a240cc0639027045a0bc47f14001800a07a41d5862b005a0f5c028803900023054101822b04460b447618f7b04f60acc0dc89e480630d0c72380e90f4e1ea484187b30fa23bcc575836506ce002c22782b1034602e4118806320721902014c0051835006600c8c4b1075009e1408194803f053411d818a80370014064805502b606fc0d0400f93c227dc13d8406801b098c4eb40098192001629380050012063c00d4005801a001400881b5001e150c06c8015054602ac02a8c3d0a5e2b9c4cf8b44801b003c2a1800504a2036400a80ab054500161d680d9001200140ef81c9044e002400281df0392442c0078197003e003412882db04f241b2006c39b20cd0016293800f0a86065c0068f8b000a04ac4de87ee800b003c00681971f1610bc0048527000a034c0258171094a0edc12081eb004e10c4024804b0556081c14f8101021a00ca006c04b0b96149c007825104f200a4112803f001a0a8c0b882ab01fe04f44cb82bf054603b40078531076e011c32f80e28053003c2968250801f003c146852102120bcc1d6800f051a00a400a809680530044075400f832e003c1d6804f007a004424981090062442c02b8011021200a202bc01505462264210805900ae418c27c8f6280b3069c60e4057825a20343ae80e11e563a44769404f807a148408482f2807b30b4007c3ad001e065c01e80d90012149c0ef867b039212ac885801f009d00f601e802b015600fc151824101f2108402e403d832e1484084803d05e5013e8308057043500f6084801100621a642298836801f003c0cb80d900220eb4014d10b0051003e01e819701b2003c29a8c82801f00f40bc82a3026a03b4007403d8012424200cc2d302b5003e7c5821880130eb437c86f7009a00f437a801900360abc0078579009e002477c400f801e013400c8226809f1bd437c801b055e1bdc026803d003215e400485c4801f1bd437c801b055e081c0078068808730d401dc2051252002c16b8d55040a1e9c0609121089e1ecc0cc82b10172435c031823911421902005c0590086002c0ab8b030c662c2c0ad806f0c6208140178aa5006e28540ac82110076013c0d240379bb218a4195825b00ca335a017c2051a623a5401b802e801701bc021802b00b218cc2cb863100e6056c5858a2500160a5c0738159040e335c09b802880e721bc021406f8b2e010c03986310c66016403785ec80e70fcc021406f82ae061c585406785862852021c05900de01cc141806715aa2c0c10280230b121aac078882b105a2a944e387610efa06dc17281d90cd202540218afa80cf019c02c86330c6201da039c06700b218cc318807300ef2c2c73c86250ae622a412381fb01a207fc107894b049901ce03b85d100e501de02c8b0280e708d403780590daa02541438a15006e1762037c01b00b218cc58588ed0c623764034c0d91d41019e02c815a80cb039c74e405f85fa3ff202dc069109d0166111805b00b2016c03381ef00be15a416b86330d3a18c402a827b0b4e20d4399806505f1019e02d856905ae1a7436a806705f21ed442783ad038601a623d805480cf017c319863100cb0cdc0bb813919ae0b4a02dc05b00bf46243d387b30e1607f202dc2d70c6618c402d834311361ed43cf87a90fa63ff411e836480b706340bb81391cf2061412382d301fa21c47a081fc80b30b5c1a1869d05f2295c3da4001820e000202bc117000101460938000809b076c000404b83aa000201ec1cd000100e609280008057052c000401d823e000200cc10b000100560908000802300140008011002a076c0a5804b007200f400e8011002a06d40f6802b019200040af81650296072400c886d10d2231c8a38996803302545aa89ed18c603c40b687af02061d5c00c817304c601ac43488c7173100f6000801d002a057c0b281db0b9600f404a81ed051200ac0c7832b00b2040c06486d9009a27cc6d385d8809b03c40ca8b0318e221b40be402b802a02540b285cb005603244dc81ad032a2a02015c001002a0594008815f0296036c000809502ca057c0ed814b0b961b54010802b1baa01ca01ec001002a00440ed814b009500ae1088159005602f201cc001002200540ed803900ca064a01cc001002a076c00e8163002201940e381d1012a00040af81650296172c06d86d5004200e485e80808073057c0b281c90c3645bc18986cf11dd00ae13f8284803b000400a814b0a4e048404e84aa8023000400a815f03b60044002801b003a058c167401d800200440908038802300540af91ed000200540af816503b6) (ReplayFast.packedGroup 6 0x32c00f801d002a003c01180050016000401580030446070c2cb8025045a0614326802d2009009600282230d4a070c0d082d304d9008e0078114803f005c007818c802b056c007c023003a005400f800f1401008e00e80cb003d003e06580010b96003c4e34019800a302200ac005000200ac06480f1003a165c00f800300462c4c476800b003205a400a80bb15f50066589800b0032118c5524015800a03240dc886d1f2e00547724023800a032407886a50446365407481b10f4e26ac00c8299193a2fb42b78659215d007e00f80170002172c0078b02803f005c649401d803a007c0d080250002172c421801f003a271a00fc005004a080406480f105d61ea43e887ad0f22145c00085cb00460b0c8398b130daa048c9028afb036a007a011c005004a03240178023023900be00085cb0016056c3a1866502a500960128138805b096402a4025942a00042e58597001e00ca00ec01d1626008e00085cb0b2e00ca00ec023003a019c00580230186009400d919b1895009600e80171605008e0ad801d8016005c16b822312f6063400d801d00160b5c111897b0002172c01187430ade00640bb8625029d008e00582d7044625ec09c401d80160b5c111897b03fa1ed43d491890271005e00b8008803701340004017803603c400b89c7002e0004026815b162600bc0db8aa48037174401140178ad21744102805e801f002c111800e802717b4000400f86863bcc40e88810cce174a006c15f0001000e0ab8001800a000c00b8001001a070c01d8ad4801b003400280130006005c2c0800f15f608d4434400f8006005c00086d5007604a41658055039211ec4688174801b000400180170daa003401d8055003611ec468817500223bd4726400d9efa0002001c01304220564315800f00060b6416a81970032383c43a4003800a00940098211005a025400086d5000600d4297800c8007004c0ff800100064482007c00f005a009400981ff003a3ff2016c025002607fc00080610252072c42b400f800a004c34980c90422056416a83af2216383c00780f108b9009600280130422056400086d502b62b5450a82c3004a271c34980f10a2e3b2c0918afb075e0102012c013042218ac0ff815b000228541618e95154a060416c89d700da2bea00bc005002e00940648013037607fc016815b03420b5c7fe80f10a2e1e9c84187b300620b541d7812910da4312018c00502b606ac009820d182a00040ba822b0016088c3ff8df901fa0cdc195895302d236e4762402d800a005c0128c150192004c0ff8001005a06d40088015018208ac4e380f103da1172016c005002e00940648013037609a40ff8001005a271c0188afb03b2078c29182d50ac611ac0c781f515c62c1c0a4827b032e00648304031800a004c0ff80c901e20bac00ec7a90fa20072016c6d50d420b5c4948ffd2242201c0608199089e0ac43d390df017200c41a287170c4617dc377808d09020d3a012c01303fe0004581818d018206d4163801f83c6087200bc01303fe00040ae833301960214581818d09fe005c0608b590a5e06d400f4013804a004c140802d048a000401b81290a62015201bc013004a00b41408245000200ec7be8afa805b17442c08001054200ec0ba4025804a1d2c01281c9059637d2012c025000200b45818c8705ae002c045402d800a009400086d5115200b40e1815b02ea05dc16b86a103fa15bc02d87b4805b00dc0168012806f00044548025002601e416b81b5163e00c405b861b0b2a19e41658037232e08fc49440378002002c0de8a870372032c4fb4031800a142c04a81e305e5009600980250062001400086d502b60634454803702ea0b540b58095006900de1d7828280630014012801300021b542c0801902b6355414085d121be05d412280950e2e09c404182ac804b004c0008343004a160415081c905963df4030402580020d0c0098b03004a00b61d78148804b00140008343160622a456a801922120b540b5861b00c2009423285311381004e016801900260764056801302b20b2c0e48e30805b004c16581c9005a039c718402d859607241168a328027004c016815b00622c0c45480cb004a28547218019163d00c6002802d0026025400086d5217608245858075142900b6009815d005a00c401b80010a62010a01bc0050026025400086d5031a176415a8075055900c6002809500021b544548031006a05ac60a81750c9a08ac111800b200d00d615b8291027100c6002801302ba00b404a8001068602dc30d852f04aa165411286850cf2029c0b08197146500b6000806115f604a416b8017163e081453b8c7102d622a44e9829d1039004e002800100262ffc0308afb025227b416b80f1163e03a40188a77053a05ac638401380260076000801b003a14c44f0401d800214c48918ae280270014064809500021b543e887d30f52200c38d87a30c36007445482551a96004c4fb89fb02aa278200ecddb0c4235547d380348003000436c86db003a2fb45b3818500190076016801d022900b600086e316260b2c0e48c930352326200ec0050002035436d86d91626306c6418c9317da2d9c6aa87af0f521d5c3e88119007a1a240508a008003001460d8005003a02540008b1305ae04546418c931356355410280870f5e1ea46af8a910eae1f445ed8039007a))) (q (ReplayFast.packedGroup 3 0x4c0008011002e172c013820901da006401d801d142900666ce8a90802f00040158017000b142c1798004802f00042e580271c961762007c02900320004015801300220024007852505e5003e10286d50002172c00290bb1baa003c00b801d8dba007200dc01b0089008e00d8070800b001404a401f8036062200ec01b02c5005e0028c12802b0014607400f800a293a004c00500120324581800f04b230d2007c00513e603246ca87af0ec203c428b84350935002600085cb000e00240cf89c700762802003c18d0002001400d82050386172c0cf81a10a5606dc07e8c410b6605dc00382ac8017005c007818d003a) (q (ReplayFast.packedGroup 2 0x240ba801519322c1c11789f71b2a148c0114009800a00040b2800b001231e4002800102ca002c10f4009800a00040b2800780163262002c009000a1b5436c80d500362fb2002c0050012001c6498011073e003a008c01f04422d62007cc93000e00848908b02800b004c000802b002200140038009001e) (ReplayFast.packedGroup 1 0x20034003800b02ea000c643803b160d000e001800180160014000802b02ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37808 : (runProg 6 (evenMask 217) (s37808,get4 s37808 0) p37808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h47 h56 h64 h68 h76 h84 h87 h90 h91 h98 h102 h107 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z7623,(R u1 Z4 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1861,Z5772,Z1861,Z1861⟩,⟨Z2732,Z6632,Z2732,Z2732⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1101 u30 30),(R (R Z5300 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2959 121),(R Z6997 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,(R (R Z4412 u56 56) u120 120),Z484,Z484⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5495 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u111 111),Z6172,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3207 126),Z7210,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z689,(R (R Z4664 u56 56) u120 120),Z689,Z689⟩,⟨Z1651,(R Z5618 u107 107),Z1651,Z1651⟩,⟨Z2560,Z6400,Z2560,Z2560⟩,⟨Z3470,Z7437,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7695 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),Z5228,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z5790 u107 107),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u62 Z2790 62),Z6694,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1124,(R Z5426 u91 91),Z1124,Z1124⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u57 Z3031 57),Z7063,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4556 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1495,Z5516,Z1495,Z1495⟩,⟨(R u126 Z2386 126),Z6236,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3322,(R Z7250 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4722 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6444,Z2632,Z2632⟩,⟨Z3533,Z7494,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3809,(R Z7740 u28 28),(R u65 Z66 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R Z5255 u56 56) u120 120),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z5812 u107 107),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R Z2848 u56 56),Z6897,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4236,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1187 20),(R (R Z5445 u91 91) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2242,Z6060,Z2242,Z2242⟩,⟨Z3114,Z7102,Z3114,Z3114⟩⟩,⟨⟨Z623,(R Z4596 u107 107),Z623,Z623⟩,⟨Z1559,(R Z5555 u107 107),Z1559,Z1559⟩,⟨(R u47 Z2427 47),Z6294,(R u47 Z2427 47),(R u47 Z2427 47)⟩,⟨Z3372,Z7298,Z3372,Z3372⟩⟩,⟨⟨Z782,(R (R Z4957 u91 91) u107 107),Z782,Z782⟩,⟨Z1773,(R Z5686 u127 127),Z1773,Z1773⟩,⟨Z2661,Z6508,Z2661,Z2661⟩,⟨Z3594,(R Z7530 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7780,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u87 87),(R (R Z5284 u107 107) u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2052 u38 38),(R (R Z5832 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2943 57),Z6934,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5477 u91 91) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,Z6116,Z2282,Z2282⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7163,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨Z1606,(R (R Z5581 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2504 u111 111),Z6354,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3425,(R Z7360 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z808,(R (R (R Z5026 u56 56) u107 107) u120 120),Z808,Z808⟩,⟨(R u4 Z1825 4),(R Z5707 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R Z6552 u28 28),Z2694,Z2694⟩,⟨Z3645,Z7584,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7633 u28 28),(R u1 Z12 1)⟩,⟨(R u26 Z882 26),(R (R Z5213 u91 91) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1893 u38 38),(R (R Z5776 u56 56) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2744,Z6646,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z304 7),(R Z3939 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5307 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R Z5856 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7018,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨Z1464,(R (R Z5502 u91 91) u127 127),Z1464,Z1464⟩,⟨(R Z2347 u111 111),Z6188,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u47 Z3230 47),Z7218,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩,⟨⟨Z701,Z4680,Z701,Z701⟩,⟨Z1655,Z5632,Z1655,Z1655⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6410 u28 28),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3501,Z7454,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7712,(R u65 Z29 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5234 u127 127),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R (R Z5795 u107 107) u127 127),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u126 Z2807 126),Z6884,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,⟨Z1128,(R (R Z5430 u91 91) u127 127),Z1128,Z1128⟩,⟨(R u98 Z2177 98),Z6036,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z3046 121),Z7073,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4574,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u126 Z1530 126),(R Z5520 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3327,(R Z7255 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 (R u98 Z1743 98) 102),Z5666,(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨Z2640,(R Z6456 u28 28),Z2640,Z2640⟩,⟨Z3564,Z7503,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3824,(R Z7752 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1027,Z5269,Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,Z6904,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z370 71),(R Z4252 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R (R Z5464 u91 91) u107 107),Z1222,Z1222⟩,⟨Z2247,Z6074,Z2247,Z2247⟩,⟨Z3118,Z7123,Z3118,Z3118⟩⟩,⟨⟨Z631,(R Z4607 u107 107),Z631,Z631⟩,⟨Z1566,Z5561,Z1566,Z1566⟩,⟨(R u47 Z2461 47),Z6308,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3378,(R Z7310 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z787,(R (R Z4965 u91 91) u127 127),Z787,Z787⟩,⟨(R Z1790 u3 3),Z5691,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2665,Z6516,Z2665,Z2665⟩,⟨Z3610,Z7548,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,Z7823,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R u102 Z2057 102),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5481 u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u76 Z2286 76),Z6124,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7175,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4640 u56 56) u120 120),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5586 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6360,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3441,Z7399,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5033 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1837 4),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u120 120),(R Z6562 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3656,(R Z7590 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7647 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5217 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5782 u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2766,Z6660,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z316 7),(R Z4064 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1113,Z1113⟩,⟨(R Z2131 u107 107),(R (R Z5860 u56 56) u120 120),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7040,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4460 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1472 u30 30),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z6206,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3303 126),(R Z7228 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,(R (R Z4699 u56 56) u120 120),Z705,Z705⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨(R u98 Z2596 98),Z6424,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3512,Z7472,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,Z7723,(R u65 Z33 65)⟩,⟨(R u20 Z971 20),Z5241,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R Z5801 u107 107) u127 127),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z2825,Z6888,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4112 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5436 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7082,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4580 u56 56) u120 120),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 Z1542 126),(R Z5542 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u47 Z2407 47),Z6260,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3337,Z7273,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4927,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z5671 u127 127),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2646,Z6476,Z2646,Z2646⟩,⟨Z3570,Z7517,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R Z7759 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5821,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z6915,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4330 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5468 u91 91),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3123,(R Z7135 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z644,(R (R (R Z4612 u56 56) u107 107) u120 120),Z644,Z644⟩,⟨Z1578,Z5566,Z1578,Z1578⟩,⟨Z2495,Z6324,Z2495,Z2495⟩,⟨Z3385,Z7325,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4976 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,Z5696,Z1797,Z1797⟩,⟨(R u20 Z2670 20),Z6528,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3615,Z7562,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3875,Z7844,(R Z269 u38 38)⟩,⟨Z1083,Z5292,Z1083,Z1083⟩,⟨(R u102 Z2069 102),(R (R Z5840 u56 56) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4371,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1358,(R Z5486 u91 91),Z1358,Z1358⟩,⟨Z2295,(R Z6132 u28 28),Z2295,Z2295⟩,⟨(R u126 Z3199 126),Z7189,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4647 u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1638,(R (R Z5595 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3449,Z7407,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z847 65),Z5043,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1846 98),Z5762,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6576,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3666,(R Z7595 u28 28),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5221 u91 91) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R (R Z5786 u56 56) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2771,Z6676,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,(R (R Z5422 u91 91) u107 107),Z1118,Z1118⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u57 Z3021 57),Z7055,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4503 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1484,Z5511,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6226,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,Z7243,Z3318,Z3318⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4708 u127 127),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5646 u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2619,Z6432,Z2619,Z2619⟩,⟨Z3522,Z7489,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R Z7735 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z977 20),Z5248,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1974 102),(R (R Z5806 u107 107) u127 127),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2839,Z6892,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4199,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u47 Z2207 47),Z6052,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3103,Z7093,Z3103,Z3103⟩⟩,⟨⟨Z606,(R Z4591 u107 107),Z606,Z606⟩,⟨Z1554,(R Z5550 u127 127),Z1554,Z1554⟩,⟨(R u47 Z2418 47),Z6276,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3352,Z7283,Z3352,Z3352⟩⟩,⟨⟨Z774,(R (R Z4934 u56 56) u120 120),Z774,Z774⟩,⟨(R u102 (R u98 Z1756 98) 102),(R (R Z5679 u107 107) u127 127),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2651,Z6492,Z2651,Z2651⟩,⟨Z3579,(R Z7524 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7765 u28 28),Z194⟩,⟨Z1056,(R Z5279 u107 107),Z1056,Z1056⟩,⟨(R u71 Z2019 71),(R Z5827 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z6921,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4336 u91 91) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5472 u91 91) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2265 u12 12),Z6106,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7153,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z650,(R (R Z4620 u107 107) u127 127),Z650,Z650⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5574 u56 56) u120 120),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2500,Z6342,Z2500,Z2500⟩,⟨Z3412,Z7346,Z3412,Z3412⟩⟩,⟨⟨Z799,Z4995,Z799,Z799⟩,⟨(R Z1816 u107 107),(R (R Z5702 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2680,(R Z6536 u28 28),Z2680,Z2680⟩,⟨Z3619,Z7572,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1092,Z5296,Z1092,Z1092⟩,⟨Z2083,(R (R Z5844 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2955 121),Z6983,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4391,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1363 u28 28),(R Z5490 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2310 47),Z6152,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u126 Z3203 126),Z7197,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z681,Z4658,Z681,Z681⟩,⟨Z1643,Z5610,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z6384,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3455,Z7416,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z854 65),(R Z5050 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1852,(R Z5767 u127 127),Z1852,Z1852⟩,⟨Z2722,Z6588,Z2722,Z2722⟩,⟨Z3691,Z7603,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7628,(R u1 Z5 1)⟩,⟨(R u20 Z877 20),(R Z5208 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1869 u68 68),(R Z5773 u127 127),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2735,Z6634,Z2735,Z2735⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1102 u30 30),Z5301,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R Z6999 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4420 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1447,Z1447⟩,⟨(R Z2344 u111 111),Z6176,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3208 126),Z7213,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,Z4666,Z695,Z695⟩,⟨Z1652,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1652,Z1652⟩,⟨Z2567,Z6404,Z2567,Z2567⟩,⟨Z3471,(R Z7446 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7696 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),Z5229,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1953 102),(R Z5792 u107 107),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6700,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4092,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R Z5427 u91 91),Z1125,Z1125⟩,⟨(R u98 Z2164 98),Z5899,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z3032 57),Z7066,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4562,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1496,Z5517,Z1496,Z1496⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6238,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3323,(R Z7251 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z4723 u56 56) u120 120),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z5652 u127 127),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨Z2634,Z6448,Z2634,Z2634⟩,⟨Z3534,Z7497,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R Z7748 u28 28),(R u65 Z67 65)⟩,⟨(R u20 (R u4 Z989 4) 20),Z5256,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u7 Z1987 7),(R (R Z5813 u107 107) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u56 56),Z6899,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4240,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u20 Z1193 20),(R Z5447 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2243,(R Z6062 u28 28),Z2243,Z2243⟩,⟨Z3115,Z7105,Z3115,Z3115⟩⟩,⟨⟨Z625,(R Z4600 u107 107),Z625,Z625⟩,⟨Z1560,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1560,Z1560⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨(R Z783 u12 12),(R Z4959 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1779,Z5687,Z1779,Z1779⟩,⟨Z2662,Z6510,Z2662,Z2662⟩,⟨Z3595,Z7532,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,Z7783,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u87 87),Z5285,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5833,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2944 57),(R Z6936 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4347 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2283 76),Z6118,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3181 62),Z7165,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z657,Z4635,Z657,Z657⟩,⟨Z1614,(R Z5583 u127 127),Z1614,Z1614⟩,⟨(R Z2505 u111 111),Z6356,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3427,Z7366,Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z5027 u107 107),Z811,Z811⟩,⟨(R u4 Z1827 4),(R Z5753 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,(R Z6554 u28 28),Z2695,Z2695⟩,⟨Z3647,Z7586,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7636,(R u1 Z13 1)⟩,⟨Z897,(R Z5214 u91 91),Z897,Z897⟩,⟨(R Z1894 u38 38),Z5777,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2745,Z6648,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3963 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1107,Z5308,Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2964 121),Z7020,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4443,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1469 u30 30),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,Z6192,Z2348,Z2348⟩,⟨(R u47 Z3231 47),Z7220,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z702,(R (R Z4683 u56 56) u120 120),Z702,Z702⟩,⟨Z1656,(R (R Z5635 u56 56) u120 120),Z1656,Z1656⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z6412 u28 28),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3503,Z7456,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7713,(R u65 Z30 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5237,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u102 Z1960 102),(R Z5796 u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6885,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4108,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1132 7),(R Z5431 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2185,Z6038,Z2185,Z2185⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7075,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4576,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u126 Z1535 126),Z5524,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6252,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3328,Z7258,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 (R u98 Z1744 98) 102),Z5668,(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨Z2642,Z6460,Z2642,Z2642⟩,⟨Z3566,(R Z7512 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3830,(R Z7753 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1032,Z5270,Z1032,Z1032⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5817,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6906,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4315 u91 91),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5465 u91 91),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2248,Z6076,Z2248,Z2248⟩,⟨Z3119,Z7126,Z3119,Z3119⟩⟩,⟨⟨Z632,(R Z4608 u107 107),Z632,Z632⟩,⟨Z1568,Z5562,Z1568,Z1568⟩,⟨(R u47 Z2463 47),(R Z6312 u28 28),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩,⟨⟨Z788,Z4966,Z788,Z788⟩,⟨(R Z1791 u3 3),(R Z5692 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2666,Z6518,Z2666,Z2666⟩,⟨Z3611,Z7550,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7825,Z247⟩,⟨Z1077,(R (R Z5289 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u102 Z2058 102),(R Z5837 u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6950,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5482 u91 91),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),Z6126,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),(R Z7178 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4642,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1633,Z5588,Z1633,Z1633⟩,⟨(R u57 Z2512 57),(R Z6362 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3443,Z7400,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z840 65),(R Z5035 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),(R Z5759 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6563 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3735,(R Z7650 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z913 u84 84),(R Z5218 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1900 102),(R (R Z5783 u56 56) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2767,Z6668,Z2767,Z2767⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4067,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1114,(R Z5312 u127 127),Z1114,Z1114⟩,⟨Z2136,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2136,Z2136⟩,⟨Z3018,Z7042,Z3018,Z3018⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4467 u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1475,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1475,Z1475⟩,⟨(R u62 Z2360 62),Z6208,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3306 126),Z7231,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4700 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z5640 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2602 98),Z6426,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3515,Z7479,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,Z7725,(R u65 Z34 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z5243,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u102 Z1966 102),(R Z5803 u107 107),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2836,Z6889,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4114,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1141 7),(R Z5437 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u47 Z2200 47),Z6046,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7084,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4582,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1546 126),Z5544,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u47 Z2411 47),Z6266,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3339,Z7274,Z3339,Z3339⟩⟩,⟨⟨(R Z754 u111 111),Z4929,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u98 Z1752 98),(R Z5674 u107 107),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2647,Z6480,Z2647,Z2647⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3839,(R Z7761 u28 28),(R u20 (R u4 Z157 4) 20)⟩,⟨Z1047,(R Z5276 u127 127),Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z5822 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6918,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4331 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5469 u91 91),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2256,Z6094,Z2256,Z2256⟩,⟨Z3124,Z7138,Z3124,Z3124⟩⟩,⟨⟨Z646,(R Z4614 u107 107),Z646,Z646⟩,⟨Z1579,Z5568,Z1579,Z1579⟩,⟨Z2497,Z6328,Z2497,Z2497⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z796 76),(R Z4978 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1813 u107 107),(R Z5697 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2674,Z6530,Z2674,Z2674⟩,⟨Z3616,Z7567,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3876,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1086,Z5293,Z1086,Z1086⟩,⟨(R u102 Z2071 102),Z5841,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2952 121),Z6964,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z460 26),Z4372,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1359,(R (R Z5487 u91 91) u127 127),Z1359,Z1359⟩,⟨(R u47 Z2296 47),Z6136,(R u47 Z2296 47),(R u47 Z2296 47)⟩,⟨(R u126 Z3200 126),Z7191,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4648 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1639,(R Z5597 u127 127),Z1639,Z1639⟩,⟨(R u121 Z2538 121),Z6376,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3451,Z7409,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5044 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1847 98),Z5764,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6580,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨Z917,Z5222,Z917,Z917⟩,⟨Z1911,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1911,Z1911⟩,⟨Z2772,Z6682,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5423 u91 91),Z1119,Z1119⟩,⟨(R Z2159 u58 58),(R (R Z5869 u56 56) u120 120),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4504 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1485,Z5513,Z1485,Z1485⟩,⟨(R u126 Z2380 126),Z6228,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4711 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5647 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2620,Z6434,Z2620,Z2620⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R Z7736 u28 28),(R u1 Z40 1)⟩,⟨(R u20 (R u4 Z980 4) 20),(R Z5249 u107 107),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1977,(R Z5807 u107 107),Z1977,Z1977⟩,⟨Z2840,Z6894,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z343 7),Z4215,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5441 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 Z2208 47),Z6054,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3104,Z7096,Z3104,Z3104⟩⟩,⟨⟨Z609,(R Z4592 u107 107),Z609,Z609⟩,⟨Z1556,(R Z5551 u107 107),Z1556,Z1556⟩,⟨(R u47 Z2420 47),Z6280,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3353,Z7285,Z3353,Z3353⟩⟩,⟨⟨(R Z779 u12 12),(R Z4952 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 (R u98 Z1757 98) 102),Z5680,(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2656,(R Z6496 u28 28),Z2656,Z2656⟩,⟨Z3589,(R Z7526 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R Z7768 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5281 u107 107),Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z5828,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z6922 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4338 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5473 u91 91) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u12 12),Z6108,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7154,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z651,Z4622,Z651,Z651⟩,⟨(R (R Z1603 u87 87) u127 127),Z5575,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2501 u111 111),Z6348,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3415,(R Z7353 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z800,(R (R Z4999 u56 56) u120 120),Z800,Z800⟩,⟨(R Z1817 u107 107),(R Z5704 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2681 20),(R Z6544 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1095,(R Z5297 u127 127),Z1095,Z1095⟩,⟨(R u57 Z2086 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z6985,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4392,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,Z6162,Z2320,Z2320⟩,⟨(R u126 Z3204 126),Z7200,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z683,Z4660,Z683,Z683⟩,⟨Z1646,Z5611,Z1646,Z1646⟩,⟨(R u121 Z2548 121),Z6386,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3456,Z7421,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5051 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1855 98),Z5768,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2723,Z6594,Z2723,Z2723⟩,⟨Z3692,Z7613,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7629,(R u1 Z6 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5209 u91 91),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨Z2740,Z6636,Z2740,Z2740⟩⟩,⟨⟨(R u102 Z293 102),Z3899,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1103,(R Z5302 u127 127),Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z5852 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),Z7002,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,Z4431,Z493,Z493⟩,⟨Z1459,(R (R Z5498 u91 91) u127 127),Z1459,Z1459⟩,⟨(R Z2345 u111 111),Z6180,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3209 126),Z7216,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z699,(R Z4671 u127 127),Z699,Z699⟩,⟨Z1653,(R (R Z5629 u56 56) u120 120),Z1653,Z1653⟩,⟨(R (R Z2581 u34 34) u58 58),Z6406,(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3472,(R Z7448 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7698,(R u65 Z27 65)⟩,⟨Z935,Z5231,Z935,Z935⟩,⟨(R u102 Z1954 102),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2803 126),Z6710,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4094,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1126,Z1126⟩,⟨(R u98 Z2171 98),Z6030,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u57 Z3033 57),Z7070,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4564,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1497,(R (R Z5518 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u126 Z2390 126),Z6240,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3324,(R Z7252 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z4724 u56 56) u120 120),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u98 Z1740 98),(R Z5663 u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2635,Z6450,Z2635,Z2635⟩,⟨Z3550,Z7499,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3822,(R Z7749 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5257 u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1990 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u56 56),Z6900,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4243 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2244,(R Z6064 u28 28),Z2244,Z2244⟩,⟨Z3116,Z7106,Z3116,Z3116⟩⟩,⟨⟨Z628,(R Z4603 u107 107),Z628,Z628⟩,⟨Z1564,(R (R Z5558 u107 107) u127 127),Z1564,Z1564⟩,⟨(R u47 Z2458 47),Z6300,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩,⟨⟨(R Z784 u12 12),(R Z4960 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1787 u3 3),Z5689,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2663,Z6512,Z2663,Z2663⟩,⟨Z3596,Z7537,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,Z7787,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z5286,Z1074,Z1074⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5834 u127 127),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2945 57),Z6937,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4348 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5479 u91 91) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2284 76),Z6120,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3182 62),Z7169,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z659,Z4636,Z659,Z659⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5584 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2506,Z6358,Z2506,Z2506⟩,⟨Z3428,Z7378,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5028 u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z5754 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,(R Z6555 u28 28),Z2700,Z2700⟩,⟨Z3651,Z7587,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7643 u28 28),(R u1 Z15 1)⟩,⟨Z909,(R Z5215 u91 91),Z909,Z909⟩,⟨(R Z1895 u38 38),(R Z5778 u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2758,Z6652,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4054,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5309 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7032,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4458 u56 56) u120 120),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1470 u30 30),(R Z5504 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R Z6196 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3233 u64 64),Z7222,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z703,(R (R Z4684 u56 56) u120 120),Z703,Z703⟩,⟨Z1657,Z5636,Z1657,Z1657⟩,⟨(R (R Z2586 u34 34) u58 58),Z6416,(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3505,Z7457,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7714,(R u65 Z31 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5239,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u102 (R u98 Z1961 98) 102),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨(R u126 Z2816 126),Z6886,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4110 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5433 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u47 Z2194 47),Z6040,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3071,Z7077,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4578 u56 56) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1536 126),(R (R Z5529 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u47 Z2402 47),(R Z6254 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3331,Z7261,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),(R Z4922 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 (R u98 Z1749 98) 102),(R (R Z5669 u56 56) u120 120),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨Z2644,Z6468,Z2644,Z2644⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z5273,Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z5819,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z6910,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z387,(R Z4316 u91 91),Z387,Z387⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5466 u91 91),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2250,Z6080,Z2250,Z2250⟩,⟨Z3120,(R Z7130 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z635,(R (R (R Z4610 u56 56) u107 107) u120 120),Z635,Z635⟩,⟨Z1574,(R (R Z5563 u56 56) u120 120),Z1574,Z1574⟩,⟨(R Z2480 u64 64),Z6316,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z790 76),(R Z4970 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1792,Z5693,Z1792,Z1792⟩,⟨Z2668,Z6520,Z2668,Z2668⟩,⟨Z3613,Z7555,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z261,Z3873,Z7828,Z261⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z2061,Z5838,Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z6952,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R (R Z4360 u56 56) u91 91) u120 120),Z440,Z440⟩,⟨Z1352,(R Z5484 u91 91),Z1352,Z1352⟩,⟨(R u76 Z2288 76),Z6128,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),Z7179,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z675 u30 30),Z4644,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1634,(R Z5589 u107 107),Z1634,Z1634⟩,⟨(R u57 Z2516 57),(R Z6364 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3445,(R Z7401 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5039 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u34 34),(R (R Z5760 u107 107) u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6568 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3663,(R Z7592 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,Z7668,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),Z5784,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2769,Z6672,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,(R Z5419 u91 91),Z1115,Z1115⟩,⟨Z2143,(R (R Z5863 u56 56) u120 120),Z2143,Z2143⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4500,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,(R (R Z5508 u91 91) u127 127),Z1476,Z1476⟩,⟨(R u62 Z2364 62),Z6212,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7238 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4706 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5642 u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2608,Z6428,Z2608,Z2608⟩,⟨Z3519,Z7484,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3792,Z7728,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 Z974 20),(R (R Z5244 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 (R u98 Z1968 98) 102),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨Z2837,Z6890,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4119 u127 127),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1143 7),(R Z5438 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u47 Z2202 47),Z6048,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7085 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4587 u127 127),Z599,Z599⟩,⟨(R Z1547 u90 90),Z5545,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u47 Z2413 47),Z6268,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3341,Z7276,Z3341,Z3341⟩⟩,⟨⟨Z758,Z4931,Z758,Z758⟩,⟨(R u98 Z1754 98),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2648,Z6486,Z2648,Z2648⟩,⟨Z3574,Z7520,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3840,(R Z7762 u28 28),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1049,(R Z5277 u107 107),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5824,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6919,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4332 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1235,Z1235⟩,⟨Z2259,Z6100,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7143,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z647,(R (R Z4618 u107 107) u127 127),Z647,Z647⟩,⟨Z1582,(R (R Z5569 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2498,Z6332,Z2498,Z2498⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4988 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1814,(R (R Z5699 u56 56) u120 120),Z1814,Z1814⟩,⟨(R u20 Z2675 20),Z6532,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3617,(R Z7568 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3877,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1088,Z5294,Z1088,Z1088⟩,⟨Z2074,(R Z5842 u127 127),Z2074,Z2074⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4383,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1360,(R Z5488 u91 91),Z1360,Z1360⟩,⟨(R u47 Z2299 47),Z6144,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u126 Z3201 126),Z7193,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z679,Z4652,Z679,Z679⟩,⟨Z1640,(R Z5608 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3452,Z7412,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z851 65),(R Z5046 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,(R (R Z5765 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2719,Z6584,Z2719,Z2719⟩,⟨Z3689,Z7598,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7692 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z918 20),Z5225,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1914,(R Z5788 u127 127),Z1914,Z1914⟩,⟨(R u62 Z2777 62),Z6684,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R Z5424 u91 91),Z1121,Z1121⟩,⟨(R (R Z2160 u34 34) u58 58),(R (R (R Z5870 u56 56) u120 120) u127 127),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u57 Z3029 57),Z7059,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4554 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,Z5514,Z1487,Z1487⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6232,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3320,Z7246,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4712 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5649 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6436,Z2623,Z2623⟩,⟨Z3528,(R Z7491 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R Z7737 u28 28),(R u1 Z41 1)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5251,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u7 Z1981 7),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2842,Z6895,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4223,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R (R Z5442 u91 91) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6056,Z2209,Z2209⟩,⟨Z3105,(R Z7097 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z620,(R Z4594 u107 107),Z620,Z620⟩,⟨Z1557,(R Z5552 u107 107),Z1557,Z1557⟩,⟨(R u47 Z2423 47),Z6286,(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3355,Z7294,Z3355,Z3355⟩⟩,⟨⟨(R Z780 u12 12),(R Z4953 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1762 98),Z5683,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2658,Z6500,Z2658,Z2658⟩,⟨Z3591,(R Z7527 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,Z7777,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1067,Z1067⟩,⟨(R Z2024 u111 111),(R (R Z5829 u56 56) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2941 57),Z6923,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4340 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R (R Z5474 u91 91) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,Z6112,Z2280,Z2280⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7156,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5576 u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R Z2502 u111 111),Z6350,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3422,(R Z7355 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5018 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1818,(R (R Z5705 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u20 Z2682 20),(R Z6548 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3642,Z7579,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3881,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1097 u30 30),Z5298,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z5848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z6994 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4399,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1366 u28 28),(R (R Z5493 u91 91) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2330,Z6164,Z2330,Z2330⟩,⟨(R u126 Z3205 126),Z7203,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z684,(R (R Z4662 u56 56) u120 120),Z684,Z684⟩,⟨Z1649,(R (R Z5614 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z6394,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3458,(R Z7424 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z859,(R Z5053 u127 127),Z859,Z859⟩,⟨(R u98 Z1856 98),Z5770,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2726,Z6596,Z2726,Z2726⟩,⟨Z3694,Z7614,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7632,(R u1 Z7 1)⟩,⟨(R u26 Z881 26),(R Z5212 u91 91),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1888,Z5775,Z1888,Z1888⟩,⟨Z2741,Z6638,Z2741,Z2741⟩⟩,⟨⟨Z294,(R Z3915 u91 91),Z294,Z294⟩,⟨Z1105,(R (R Z5304 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7017,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z509,Z4439,Z509,Z509⟩,⟨Z1461,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨(R u126 Z3210 126),(R Z7217 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z700,(R Z4672 u127 127),Z700,Z700⟩,⟨Z1654,(R Z5631 u127 127),Z1654,Z1654⟩,⟨(R Z2582 u58 58),Z6408,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3475,(R Z7451 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7703,(R u65 Z28 65)⟩,⟨(R Z943 u3 3),(R (R Z5232 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z5794 u107 107),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6712,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4096,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1127,(R Z5429 u91 91),Z1127,Z1127⟩,⟨(R u98 Z2173 98),Z6032,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u57 Z3034 57),(R Z7072 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4567,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1498,Z5519,Z1498,Z1498⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6244,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3326,(R Z7253 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1741 98),Z5665,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2637,Z6452,Z2637,Z2637⟩,⟨Z3563,Z7501,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7750 u28 28),(R u65 Z69 65)⟩,⟨Z1023,(R Z5268 u107 107),Z1023,Z1023⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z2851,Z6901,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4244 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R (R Z5453 u91 91) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,Z6068,Z2245,Z2245⟩,⟨Z3117,Z7121,Z3117,Z3117⟩⟩,⟨⟨Z629,(R Z4604 u107 107),Z629,Z629⟩,⟨Z1565,Z5559,Z1565,Z1565⟩,⟨(R u47 Z2459 47),Z6304,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3376,Z7309,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z785 76),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1788 u3 3),(R (R Z5690 u56 56) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2664,Z6514,Z2664,Z2664⟩,⟨Z3609,Z7547,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,Z7792,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u87 87),Z5287,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2055 u56 56),(R (R Z5835 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2946 57),Z6939,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4356 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5480 u91 91) u107 107) u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6122,Z2285,Z2285⟩,⟨(R u62 Z3191 62),Z7173,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z661,(R (R Z4639 u56 56) u120 120),Z661,Z661⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6359,Z2507,Z2507⟩,⟨Z3430,Z7398,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z5029,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1836 4),(R Z5755 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,(R Z6556 u28 28),Z2706,Z2706⟩,⟨Z3653,(R Z7588 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7646 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5216 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5780 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2761,Z6656,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),Z4055,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,(R (R Z5310 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u121 Z2128 121),(R Z5859 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7037,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4459 u56 56) u120 120),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1471 u30 30),(R (R Z5505 u91 91) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6200,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3302 126),Z7223,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z704,(R (R Z4698 u56 56) u120 120),Z704,Z704⟩,⟨Z1658,(R Z5637 u127 127),Z1658,Z1658⟩,⟨(R u98 Z2589 98),Z6422,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3509,Z7459,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7716,(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5240,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z5800 u107 107),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6887,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4111 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5435 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u47 Z2196 47),Z6042,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7080,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z4579 u56 56) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u126 Z1541 126),(R Z5531 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u47 Z2404 47),(R Z6256 u28 28),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3333,Z7263,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4923,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 (R u98 Z1750 98) 102),Z5670,(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2645,Z6472,Z2645,Z2645⟩,⟨Z3569,Z7515,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R Z7757 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R (R Z5274 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u47 (R u7 Z1997 7) 47),(R (R Z5820 u56 56) u120 120),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R (R Z2874 u87 87) u120 120),Z6912,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4319 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5467 u91 91),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2253,Z6084,Z2253,Z2253⟩,⟨Z3121,(R Z7132 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z638,(R (R (R Z4611 u56 56) u107 107) u120 120),Z638,Z638⟩,⟨Z1577,(R Z5565 u127 127),Z1577,Z1577⟩,⟨Z2491,Z6322,Z2491,Z2491⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z791 76),Z4973,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1794,(R (R Z5695 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2669,Z6526,Z2669,Z2669⟩,⟨Z3614,Z7557,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z268,Z3874,Z7832,Z268⟩,⟨Z1082,(R Z5291 u127 127),Z1082,Z1082⟩,⟨(R u102 Z2067 102),Z5839,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2950 121),Z6957,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4362 u91 91),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1353,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1353,Z1353⟩,⟨(R Z2289 u107 107),(R Z6130 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3198 126),Z7183,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4646 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1637,Z5591,Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6368,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,Z7404,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1845 98),Z5761,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2716 u84 84),Z6574,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3665,(R Z7593 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z5220 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1903 102),(R Z5785 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2770,Z6674,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,(R Z5421 u91 91),Z1116,Z1116⟩,⟨Z2149,(R (R Z5866 u56 56) u120 120),Z2149,Z2149⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4502 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1481,Z5509,Z1481,Z1481⟩,⟨(R u62 Z2367 62),Z6216,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z713 7),(R Z4707 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5644 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2613,Z6430,Z2613,Z2613⟩,⟨Z3521,Z7485,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7734 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z5246 u127 127),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5805 u107 107),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2838,(R Z6891 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4120 u127 127),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1145 7),(R Z5439 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 Z2206 47),Z6050,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3102,Z7088,Z3102,Z3102⟩⟩,⟨⟨Z605,(R Z4590 u107 107),Z605,Z605⟩,⟨Z1553,(R (R Z5548 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u47 Z2415 47),Z6272,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3351,Z7278,Z3351,Z3351⟩⟩,⟨⟨Z773,Z4933,Z773,Z773⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z5678 u107 107),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2649,Z6488,Z2649,Z2649⟩,⟨Z3575,(R Z7522 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3841,(R Z7764 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1054,(R Z5278 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2016 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2938 57),Z6920,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4334 u91 91) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5471 u91 91),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2264 u12 12),Z6104,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7152,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4619 u107 107) u127 127),Z649,Z649⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5571 u127 127),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2499,Z6334,Z2499,Z2499⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z798,(R Z4990 u127 127),Z798,Z798⟩,⟨(R Z1815 u107 107),(R Z5701 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2676 20),(R Z6534 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3618,Z7569,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3878,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1089,(R (R Z5295 u56 56) u120 120),Z1089,Z1089⟩,⟨(R Z2081 u120 120),Z5843,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2954 121),(R Z6982 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4387 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1362 u28 28),(R Z5489 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u47 Z2308 47),Z6148,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u126 Z3202 126),Z7195,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z680,Z4656,Z680,Z680⟩,⟨Z1641,Z5609,Z1641,Z1641⟩,⟨(R u121 Z2544 121),Z6382,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3454,(R Z7413 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5048 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1850,Z5766,Z1850,Z1850⟩,⟨Z2720,Z6586,Z2720,Z2720⟩,⟨Z3690,Z7599,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7693 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z919 20),Z5227,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1923,(R Z5789 u107 107),Z1923,Z1923⟩,⟨(R u62 Z2781 62),Z6688,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1123,(R Z5425 u91 91),Z1123,Z1123⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z5871 u127 127),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u57 Z3030 57),Z7061,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4555 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1490,Z5515,Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6234,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z4720 u127 127),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1700 65),(R (R Z5650 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,Z6442,Z2629,Z2629⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3808,(R Z7739 u28 28),(R u1 Z43 1)⟩,⟨(R u20 Z983 20),Z5254,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1984 7),(R (R Z5810 u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2843,Z6896,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z362 71),Z4226,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5444 u91 91),Z1182,Z1182⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨Z3106,Z7100,Z3106,Z3106⟩⟩,⟨⟨Z621,(R Z4595 u107 107),Z621,Z621⟩,⟨Z1558,(R Z5553 u107 107),Z1558,Z1558⟩,⟨(R u47 Z2425 47),Z6292,(R u47 Z2425 47),(R u47 Z2425 47)⟩,⟨Z3359,Z7295,Z3359,Z3359⟩⟩,⟨⟨(R Z781 u12 12),(R Z4956 u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1765,(R (R Z5684 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2660,Z6506,Z2660,Z2660⟩,⟨Z3593,(R Z7529 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,Z7778,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u87 87),(R Z5283 u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2030,(R Z5831 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2942 57),Z6925,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4343 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5475 u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6114,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7161,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z4627,Z653,Z653⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5580 u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R Z2503 u111 111),Z6352,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3424,(R Z7357 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z803 76),(R Z5023 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1823,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1823,Z1823⟩,⟨(R u20 Z2686 20),(R Z6550 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3644,Z7581,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z290,Z3882,Z290,Z290⟩,⟨(R Z1098 u30 30),Z5299,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2091 57),(R Z5849 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2958 121),(R Z6996 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4411 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R Z5494 u91 91),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2339,Z6168,Z2339,Z2339⟩,⟨(R u126 Z3206 126),(R Z7205 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z686,(R (R Z4663 u56 56) u120 120),Z686,Z686⟩,⟨Z1650,(R Z5616 u127 127),Z1650,Z1650⟩,⟨(R u121 Z2551 121),Z6395,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3469,Z7427,Z3469,Z3469⟩⟩,⟨⟨Z864,(R (R Z5054 u56 56) u120 120),Z864,Z864⟩,⟨(R u98 Z1858 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2731,Z6600,Z2731,Z2731⟩,⟨Z3696,Z7616,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37808 ok37808)
