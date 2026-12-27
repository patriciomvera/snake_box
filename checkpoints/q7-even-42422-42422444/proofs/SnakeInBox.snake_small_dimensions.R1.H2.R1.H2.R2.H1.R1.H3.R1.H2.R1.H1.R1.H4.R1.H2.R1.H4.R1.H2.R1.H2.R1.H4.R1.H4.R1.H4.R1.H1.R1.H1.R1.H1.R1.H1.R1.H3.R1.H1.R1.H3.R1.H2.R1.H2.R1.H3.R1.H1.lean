import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085067) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8486529180390187106332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 134703328395332) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 8191210137324945391642) (lf 2023669) (lf 2023669))) (node (node (lf 900799099506311300) (lf 1026920777309929483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 819749697295401004) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 7453232278088559411208) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773386943) (lf 7305793449980110340134) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 7822320312737077985344) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 6125012663782550487052) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 999907975907491910) (lf 3457321) (lf 3457321))) (node (node (lf 846763051944411276) (lf 14630600794) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 1117019159478976598) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 765693307493105684) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490139))) (node (node (node (lf 1138823) (lf 15436177510) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 1144008871808172072) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593516682) (lf 5682263782215928414216) (lf 119860593516682) (lf 119860593516682)) (node (lf 8121147495) (lf 891817184522125344) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 954873077803057163) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 882806691161735176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 9371972915721065496640) (lf 1581245) (lf 1581245)) (node (lf 1818844) (lf 738667311682322444) (lf 1818844) (lf 1818844)) (lf 3326257)) (node (node (lf 10671579287) (lf 900805692213231644) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 1117019159479009382) (lf 6778691653) (lf 6778691653)) (node (lf 13282196222757233557544) (lf 7453376399873705295892) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 85769020735499) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 981894675969933352) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 828744803935240200) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 136348502523990) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 9372062976718496792620) (lf 1466531) (lf 1466531)) (node (lf 14564368585) (lf 7453376393276635529224) (lf 14564368585) (lf 14564368585)) (node (lf 3195157) (lf 972881985465417790) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 136351656640566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114341567) (lf 9150566955237920948296) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 909804097522712588) (lf 57731139018789) (lf 57731139018789)) (lf 3408193)) (node (node (lf 12013838499) (lf 774704904928591900) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1103489670241091596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 82470351667222) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 1105927) (lf 954857684640038923) (lf 1105927) (lf 1105927)) (node (lf 6936768500368374268044) (lf 139646433148968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 909801896485847048) (lf 5839167571) (lf 5839167571)) (node (lf 208915397443676) (lf 999889284209819684) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 7600842271574581133446) (lf 136347495776267) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 981884780365398070) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 6272559594774731063308) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 130854232637544) (lf 3391773) (lf 3391773))) (node (node (lf 10537361555) (lf 139651399532616) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028256) (lf 9371927890719907987540) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 909808493555613716) (lf 57731273252903) (lf 57731273252903)) (lf 3260753)) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 134703462531104) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949932) (lf 82470352060438) (lf 1949932) (lf 1949932)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 9371981903129110954012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 134704670769240) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 999889283538255904) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 954868683179196480) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 747672311913824264) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140203706269886) (lf 891803991053746214) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5570207763) (lf 12885426216) (lf 5570207763) (lf 5570207763)) (node (lf 16644571321) (lf 9150485886046581620800) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 7305604284502109274124) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 1071967769371410506) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651824268) (lf 15301689444) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624729795) (lf 1144050653250650198) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 909828289731313684) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 1204363) (lf 16643981323) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929608) (lf 981884780365135912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436432397) (lf 6272559592575707807752) (lf 5436432397) (lf 5436432397)) (node (lf 8523800663) (lf 108858631045152) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 109958276907019) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460911) (lf 1116987273641639980) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470487) (lf 972878683709308936) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326217) (lf 101166881767472) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 126455380754476) (lf 5704491029) (lf 5704491029)) (node (lf 12953559197) (lf 8412670170690432434248) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (lf 3473717)) (node (node (lf 14966579351) (lf 1026906483658653724) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 1103472077786349576) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261609002) (lf 909808493958610964) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 100059182333963) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292748) (lf 1144024264971190312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 891813892295540772) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1302673) (lf 1026940568519524363) (lf 1302673) (lf 1302673)) (node (lf 169328146415636) (lf 900819986804178998) (lf 169328146415636) (lf 169328146415636)) (node (lf 136354006204616) (lf 8781541966586139164680) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 107764488208452) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488019) (lf 12885606464) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200686117023) (lf 1144024264971468872) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134550210374361710628) (lf 675621314945531924) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3547567)) (node (node (lf 15235080355) (lf 819740899860201500) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 134702523645972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438291535) (lf 828753600967917590) (lf 69826438291535) (lf 69826438291535)) (lf 3408249))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1117012562409111592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 7231862342004387381256) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 7453277330577507614758) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 1144050654123114616) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1144014369366655030) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 7231790286609372577804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 7969885260326791331908) (lf 3178785) (lf 3178785))) (node (node (lf 14698143899) (lf 126458065109076) (lf 14698143899) (lf 14698143899)) (node (lf 106115557171377) (lf 1117009263874359380) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798886) (lf 6493992585651732906004) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829)) (node (node (lf 1026915284114751620) (lf 9371900838335818137628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 134701181108260) (lf 44535120453641) (lf 44535120453641)) (node (lf 1933488) (lf 101165404782618) (lf 1933488) (lf 1933488)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 1138774) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 819749693805658152) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303624) (lf 630578716770140168) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859763) (lf 909818389160312864) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 1026926274868150283) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8486403088396713525292) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 7453250292487068925960) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227907) (lf 8781559997477323096102) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 14630469672) (lf 12013707411) (lf 12013707411)) (node (lf 12819259547) (lf 9371900858127027437632) (lf 12819259547) (lf 12819259547)) (node (lf 17114587355) (lf 765688905285763084) (lf 17114587355) (lf 17114587355)) (lf 3440941)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 1035947768177016922) (lf 15235375299) (lf 15235375299)) (node (lf 57731273269289) (lf 7305766418486741418004) (lf 57731273269289) (lf 57731273269289)) (lf 3375461))) (node (node (node (lf 1597587) (lf 864776894657298443) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 900825483422728232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383245) (lf 7305577260705321746440) (lf 5436383245) (lf 5436383245)) (node (lf 7986667575) (lf 828753601907441700) (lf 7986667575) (lf 7986667575))) (node (node (lf 139275) (lf 116554004594699) (lf 139275) (lf 139275)) (node (lf 12953460881) (lf 981879283881033772) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151174) (lf 7305766411889671651336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 882802290967740464) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 9371900862525073948744) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 7305766414088694906892) (lf 15369789635) (lf 15369789635)) (lf 3408183)) (node (node (lf 1297054836638056464) (lf 1144000075715117084) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 954873085387358340) (lf 1103490769484300296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742821) (lf 999880487445594132) (lf 7315742821) (lf 7315742821)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 119852807553035) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 6272586614173472079880) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 1071957877390688292) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 1144034160575987723) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 9371846809433940754486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 74773770665992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 108863999836230) (lf 3326231) (lf 3326231))) (node (node (lf 100066162565254) (lf 136352327729216) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114325167) (lf 1035944469373567060) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260036) (lf 7305604288900155785236) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260743)) (node (node (lf 2751766563) (lf 8412580074508629049372) (lf 2751766563) (lf 2751766563)) (node (lf 927851487757353094) (lf 134702523662358) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114718439) (lf 101165136936982) (lf 17114718439) (lf 17114718439)) (lf 3506553))) (node (node (node (lf 1630343) (lf 1116987273641295883) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1144040757645852712) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8191093033839028895752) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 9371927874227233570870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 7969660049559096819724) (lf 6241869853) (lf 6241869853)) (node (lf 3326241) (lf 107759119499332) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 14630469718) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 1035947767908483158) (lf 106115624272048) (lf 106115624272048)) (node (lf 127008828350631) (lf 738671709728833556) (lf 127008828350631) (lf 127008828350631)) (lf 3539285)) (node (node (lf 1368103) (lf 85769021210652) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 134702523826218) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7231862351899992031258) (lf 974899) (lf 974899)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 981879282806915112) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181262915) (lf 7305541231908302716936) (lf 7181262915) (lf 7181262915)) (node (lf 2007269) (lf 108863999754272) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 1116998268757737483) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 954857684774584364) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 7453277314084833198088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 16643981352) (lf 14161207443) (lf 14161207443)) (node (lf 104466222563482) (lf 8486484164185122619456) (lf 104466222563482) (lf 104466222563482)) (node (lf 1144036915530023070) (lf 999876089398689804) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178801)) (node (node (lf 6375596059) (lf 139654620758136) (lf 6375596059) (lf 6375596059)) (node (lf 6778560579) (lf 9372063002007264231514) (lf 6778560579) (lf 6778560579)) (node (lf 66527500509225) (lf 7453367392674450538516) (lf 66527500509225) (lf 66527500509225)) (lf 3506533))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1035933474257109032) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285802430476) (lf 8191020976244990836744) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 17114783975) (lf 828755800930730020) (lf 17114783975) (lf 17114783975))) (node (node (lf 647179) (lf 116555346771979) (lf 647179) (lf 647179)) (node (lf 417811) (lf 9371972904725949218860) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 882780299124572168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 882809992917844030) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 119858981978166) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070564040734) (lf 1144024264971305032) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1035953273856082082) (lf 7453376395475658784780) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244351)) (node (node (lf 2885984291) (lf 774704903586414620) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 134699569905676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693613) (lf 7305604289999667413014) (lf 7315693613) (lf 7315693613)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 136347495235595) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 125351037157416) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8191047997842755108872) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 882795693897973796) (lf 1007707) (lf 1007707))) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 5682263784414951669772) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 118759604551760) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 125357748158536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9371810785588483047582) (lf 8412697198885266473044) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099008066820014244) (lf 747678904554356756) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457357)) (node (node (lf 6778331173) (lf 8412616103305648078876) (lf 6778331173) (lf 6778331173)) (node (lf 1035941177349128326) (lf 1103492969715548186) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 891795194960723990) (lf 17114718383) (lf 17114718383)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 900819990092513334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 7822239236948668891180) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 828753600028393480) (lf 51132995625029) (lf 51132995625029)) (node (lf 14093884496544902398014) (lf 999900283486847014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9371981917422762115126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 675616912067182604) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521677) (lf 16643981398) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570601027) (lf 1035953265466703958) (lf 5570601027) (lf 5570601027)) (node (lf 135805189808295) (lf 747678907372978196) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)) (node (node (lf 56628540203047) (lf 8486484144393913319452) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 108864000188486) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 6494019610548032061466) (lf 811091) (lf 811091)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 12214919222) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1026906484061798428) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 1103500669115629636) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007267) (lf 891797393983979546) (lf 2007267) (lf 2007267))) (node (node (lf 109960357789828) (lf 1116992771199516683) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 747672310303211528) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204243271902) (lf 882796791798988838) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 900825484362317888) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997)) (node (lf 3522857) (lf 1071965570348154950) (lf 3522857) (lf 3522857))) (node (node (lf 990878240020267148) (lf 136354072559706) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1144040757645852758) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 855785094202769428) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539291))) (node (node (node (lf 1204359) (lf 868363) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 900819985864507432) (lf 57727649128457) (lf 57727649128457)) (node (lf 119860392116362) (lf 666607513789169672) (lf 119860392116362) (lf 119860392116362)) (node (lf 8121147479) (lf 891820483057057824) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 981894675969933323) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681310224) (lf 9371900847131911159852) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232775721031) (lf 891813890416492552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 909820590197129258) (lf 3227913) (lf 3227913))) (node (node (lf 1946329107) (lf 11543429164) (lf 1946329107) (lf 1946329107)) (node (lf 1548461) (lf 1116998268758081600) (lf 1548461) (lf 1548461)) (node (lf 1818840) (lf 828753600296828940) (lf 1818840) (lf 1818840)) (lf 3375413)) (node (node (lf 12819095707) (lf 954848888546983964) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1144040757645885542) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 891794095449096212) (lf 59930564976683) (lf 59930564976683)) (lf 3228009))) (node (node (node (lf 2483134469) (lf 1116978477548142603) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1026930672914726952) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 7305586267904576503816) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264484952) (lf 792723701350400036) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 81605370723245044590002182) (lf 136347495612427) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 7379562420672666271798) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 891787498379329544) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 104465953521726) (lf 3227925) (lf 3227925))) (node (node (lf 10256777031044682629126) (lf 139650191573046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691372703) (lf 9371972920119112007752) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162274341) (lf 8781559983183671934988) (lf 59930162274341) (lf 59930162274341)) (lf 3440961)) (node (node (lf 15235063971) (lf 9371720694350722990108) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1103492968776024076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 828752501456273430) (lf 1957999) (lf 1957999)) (lf 3506547))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 1026940568519524392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 6125057697579801018376) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 828755801064947750) (lf 2007277) (lf 2007277))) (node (node (lf 1187857) (lf 136348770959466) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1026920777310191670) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 891817185193279550) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 14227783764) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 1026937270387376212) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 81370840039444) (lf 61029808365639) (lf 61029808365639)) (lf 3293521)) (node (node (lf 125905692565637) (lf 8486457122796149047324) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 16442523680) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973843120) (lf 999881587628425238) (lf 15973843120) (lf 15973843120)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 14228217940) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 1116978477548781596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 5460866824533992112136) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 90166933094432) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 954868679756480523) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 900814489246040108) (lf 11745452199) (lf 11745452199)) (node (lf 12544200348022960848916) (lf 8781397851398063046664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 13422362664) (lf 1812127763) (lf 1812127763)) (node (lf 12819341483) (lf 954868679890862144) (lf 12819341483) (lf 12819341483)) (node (lf 12913288357382309134366) (lf 7453178237092054122508) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309867) (lf 118754235842640) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 101165002522644) (lf 57731273498665) (lf 57731273498665)) (lf 3318163))) (node (node (node (lf 1335435) (lf 17046757502) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 6241738821) (lf 828743704423596040) (lf 6241738821) (lf 6241738821)) (node (lf 8523800631) (lf 111057654333472) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1117002667811340360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 1144008871808516140) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 101164197412872) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7305766433879904206896) (lf 3178765) (lf 3178765))) (node (node (lf 5704425477) (lf 11543593004) (lf 5704425477) (lf 5704425477)) (node (lf 12684992669) (lf 8486457146985404858440) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 909828289194442764) (lf 7181475939) (lf 7181475939)) (lf 3506485)) (node (node (lf 14966841503) (lf 1035913683047612444) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 134702523547656) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 8191264177221939052564) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 105562176487464) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 116554004594728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 675614717875765256) (lf 6375989319) (lf 6375989319)) (node (lf 136905775325369) (lf 909828290805055524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 119853881704459) (lf 1433745) (lf 1433745)) (node (lf 20669825044) (lf 8043681236124437119030) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 8191264170624869285896) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 972885284000301124) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 119859653066816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 9372062992111659581512) (lf 12819292335) (lf 12819292335)) (node (lf 13134568224772871192612) (lf 6125012668180596998164) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162439)) (node (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 1103489670777962516) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438291503) (lf 747680008495218710) (lf 69826438291503) (lf 69826438291503)) (lf 3424633))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 1035953265466703912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 7305649318299359805448) (lf 14295916739) (lf 14295916739)) (node (lf 1941693) (lf 792724800862027814) (lf 1941693) (lf 1941693))) (node (node (lf 5435957261) (lf 10469310492) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 7305577262904345001996) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 8191246189211708604484) (lf 3211553) (lf 3211553))) (node (node (lf 14698111123) (lf 14227947604) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118384) (lf 1144030862041235540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214755541699262988326) (lf 7231862348601457147924) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424597)) (node (node (lf 125355399856260) (lf 981870486714236956) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745223) (lf 134702523793446) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 891797393312579610) (lf 1007735) (lf 1007735)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 14630469639) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 900814488306286632) (lf 22542605918217) (lf 22542605918217)) (node (lf 118760746287240) (lf 6124949611188743929864) (lf 118760746287240) (lf 118760746287240)) (node (lf 1728691) (lf 91264834125856) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 1035933476472012864) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 900814490588217388) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 8191120055436793167880) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 972868784883367974) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 15301640232) (lf 14161191059) (lf 14161191059)) (node (lf 12819194011) (lf 1026926274868330560) (lf 12819194011) (lf 12819194011)) (node (lf 14967070879) (lf 101164465258508) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 6375612447) (lf 139653412798566) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 9150621008329054142554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 7453340371076686266388) (lf 66527500738633) (lf 66527500738633)) (lf 3391845))) (node (node (node (lf 1597603) (lf 900805696709787676) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 954868679756480552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241689613) (lf 7453151213295266594824) (lf 6241689613) (lf 6241689613)) (node (lf 17114800375) (lf 7305658340891777351716) (lf 17114800375) (lf 17114800375))) (node (node (lf 385041) (lf 981901273039798283) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 9150566939844758159404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 7453340364479616499720) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 891809488611885104) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 109963377180726) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956063) (lf 981894675970048072) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 7305793435686459179020) (lf 15369789603) (lf 15369789603)) (lf 3424567)) (node (node (lf 1297071879269629968) (lf 6715389547731715719196) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026930679425286276) (lf 134699302060040) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 81370840432660) (lf 893035) (lf 893035)) (lf 3539307))) (node (node (node (lf 10000375941) (lf 125351036780555) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 116555346772008) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 7305766427282834440228) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695883) (lf 1035953267949748324) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 954863182332723254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 972852293282758664) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162395) (lf 108864000032838) (lf 3162395) (lf 3162395))) (node (node (lf 819742003734659206) (lf 116561655005256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 116555346788436) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820260004) (lf 7453178241490100633620) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511)) (node (node (lf 6778298403) (lf 7822320292945868685340) (lf 6778298403) (lf 6778298403)) (node (lf 8486430125394151096454) (lf 134700241584150) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 8191210135125922136086) (lf 16040911055) (lf 16040911055)) (lf 3539321))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 136347495776296) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 738665112659066888) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 69826438225983) (lf 909828290939273254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288604689) (lf 109961632350236) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 8486529194683838267446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761941) (lf 8191020978444014092300) (lf 761941) (lf 761941)) (node (lf 3309861) (lf 972885278631592004) (lf 3309861) (lf 3309861))) (node (node (lf 18143888236557) (lf 15301640278) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115490054320) (lf 119853881704534) (lf 106115490054320) (lf 106115490054320)) (node (lf 135805726941383) (lf 828753600833699860) (lf 135805726941383) (lf 135805726941383)) (lf 3359063)) (node (node (lf 56628003282983) (lf 1116978477548617756) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 134702926594110) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007715) (lf 7453223280784909303834) (lf 1007715) (lf 1007715)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1026915279751708712) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181393995) (lf 7453115184498247565320) (lf 7181393995) (lf 7181393995)) (node (lf 2007253) (lf 111063023042592) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 1116998270033264704) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8043735273822407524396) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 8191147077034557440008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 909828291207708714) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 17046683688) (lf 12013756563) (lf 12013756563)) (node (lf 104466222497946) (lf 981890278997311552) (lf 104466222497946) (lf 104466222497946)) (node (lf 14967087321) (lf 828752500785184780) (lf 14967087321) (lf 14967087321)) (lf 3211569)) (node (node (lf 4228112407) (lf 774704900767809564) (lf 4228112407) (lf 4228112407)) (node (lf 5704851525) (lf 9371981942711529554020) (lf 5704851525) (lf 5704851525)) (node (lf 13282196222757368004648) (lf 882786896194338836) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3539301))) (node (node (node (lf 1409359877) (lf 981870490002604060) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 105560230330408) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 666607518621007880) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 7453250307880231714852) (lf 17114783927) (lf 17114783927))) (node (node (lf 385031) (lf 1117009263874179083) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 1035922479409578028) (lf 1499315) (lf 1499315)) (node (lf 66526426882121) (lf 7969876220142187741192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 891817192172601406) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 125356540198966) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 8412697192288196706376) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 891789697402585100) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1103472078054785036) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 8191048005539336503318) (lf 892973) (lf 892973)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 126450683002920) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 747672307484590088) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 891802891542118436) (lf 1007725) (lf 1007725))) (node (node (lf 1433759) (lf 1144039658134208523) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 954863183674900534) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 666609712812425228) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 12348883024) (lf 3293467) (lf 3293467))) (node (node (lf 10404368998033136959498) (lf 126457259802696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 8486484175180238897236) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 765693303332274196) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 6778363941) (lf 8486403079600620503068) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 134701180551200) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 8191246163922941165590) (lf 140203773452495) (lf 140203773452495)) (lf 3391869))) (node (node (node (lf 9740205152083120300038) (lf 900819985864507403) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 819749695953223724) (lf 7449468971) (lf 7449468971)) (node (lf 51132995624981) (lf 7010510420318724866056) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310388959) (lf 101166210678822) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1116992771199942710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 828744804203675660) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 972886377069412422) (lf 3260711) (lf 3260711))) (node (node (lf 10478164980977407000588) (lf 17046683734) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 125351439925334) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 7969741118750436147220) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391835)) (node (node (lf 88858040197222780681601030) (lf 981870487788011548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 111063023444042) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 7231889373497756303386) (lf 811059) (lf 811059)) (lf 10470121500))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 9371972895929856196636) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 134703328591940) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007251) (lf 101166075904032) (lf 2007251) (lf 2007251))) (node (node (lf 109960827576454) (lf 1116992772475125814) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702695) (lf 9371765739143089799212) (lf 11879702695) (lf 11879702695)) (node (lf 12544200349672429731908) (lf 7969741112153366380552) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204243271870) (lf 7969876236634862157862) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812111379) (lf 11543085096) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 8412616123096857378880) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 972888576092667978) (lf 3162411) (lf 3162411))) (node (node (lf 990895282651873428) (lf 139652607492186) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161584323) (lf 136347495776342) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 882806691967041556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211615))) (node (node (node (lf 1335431) (lf 1138794) (lf 1335431) (lf 1335431)) (node (lf 10920688686960707141640) (lf 954863182198259752) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 981897982089117834) (lf 6051198663690790535176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 909835981346619424) (lf 8121147447) (lf 8121147447))) (node (node (lf 95118293049477) (lf 981894679258415176) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 981879282807259180) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 909828288926007304) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 909828291610361904) (lf 3260681) (lf 3260681))) (node (node (lf 5704425491) (lf 119858310889516) (lf 5704425491) (lf 5704425491)) (node (lf 1548445) (lf 954873077937373256) (lf 1548445) (lf 1548445)) (node (lf 1802456) (lf 7453232280287582666764) (lf 1802456) (lf 1802456)) (lf 3391797)) (node (node (lf 14966579355) (lf 85767678656540) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 9372063008604333998182) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7969885233938512265236) (lf 61030076604459) (lf 61030076604459)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 94560953106443) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 1035937872303685672) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 7453160220494521352200) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 855785095276511268) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187979) (lf 136348770959446) (lf 1187979) (lf 1187979)) (node (lf 20669939748) (lf 7822284278442500816950) (lf 20669939748) (lf 20669939748)) (node (lf 136903762026697) (lf 7969885227341442498568) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277077) (lf 891820490707484740) (lf 3277077) (lf 3277077))) (node (node (lf 10256777044239291965446) (lf 109964048269376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200686117047) (lf 1035937872572366920) (lf 140200686117047) (lf 140200686117047)) (node (lf 13134568226422340206660) (lf 76972793921548) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3473729)) (node (node (lf 11476983971) (lf 7379517370382741323804) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 134699570298892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324327) (lf 7305649325995941199894) (lf 69826438324327) (lf 69826438324327)) (lf 3252619))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1035947767908483112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 6493992579054663139336) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 828759099599880230) (lf 2007261) (lf 2007261))) (node (node (lf 1140957193) (lf 139646433312779) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1035927976699150390) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 828743704692031500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 891817186803892286) (lf 3490077) (lf 3490077))) (node (node (lf 14698127515) (lf 119860995244116) (lf 14698127515) (lf 14698127515)) (node (lf 106115691421873) (lf 1035944469642133588) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 1071938082556870676) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 94569074278532) (lf 954848890023739420) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 134702523777060) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973843120) (lf 747682203089240090) (lf 15973843120) (lf 15973843120)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 1106006) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 1144000075715657756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118760746303684) (lf 5534653800828964536328) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023603) (lf 101166210138144) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 105562176667712) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 8043681230626878980140) (lf 12819226795) (lf 12819226795)) (node (lf 12544200349672429617172) (lf 828755799051681800) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3187075) (lf 891803992664358950) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 14227767336) (lf 10134659219) (lf 10134659219)) (node (lf 12819341467) (lf 8043735284817523802176) (lf 12819341467) (lf 12819341467)) (node (lf 105785658223678075989245982) (lf 8781343810401557757964) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375405)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1026940568922259546) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 972878684514615316) (lf 66527500755017) (lf 66527500755017)) (lf 3342687))) (node (node (node (lf 1597579) (lf 17046683659) (lf 1597579) (lf 1597579)) (node (lf 58826892337187) (lf 100062672109608) (lf 58826892337187) (lf 58826892337187)) (node (lf 5033730061) (lf 7010429355525432049672) (lf 5033730061) (lf 5033730061)) (node (lf 7986798679) (lf 122052770775072) (lf 7986798679) (lf 7986798679))) (node (node (lf 774704907479523466) (lf 1117002668079775816) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 1071957875511640072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 954873079279550536) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 999900281742016524) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 999903581552459926) (lf 85769020833820) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 101164197568520) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176132714901618730) (lf 909808495569223700) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 109960491499560) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 981901273039798312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 693629111553441800) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 101166076264484) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695889) (lf 1117012562409111563) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 909801898499457032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 107764488405060) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 125357211287616) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292319) (lf 981901273039814740) (lf 12819292319) (lf 12819292319)) (node (lf 13134568226422339960868) (lf 6272586620770541846548) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3211591)) (node (node (lf 15235113123) (lf 8486322014807327686684) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 134700107169812) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503516619794991923246) (lf 891813891356016662) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251))) (node (node (node (lf 1237127) (lf 1035922481624170540) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 125351439925288) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7453223270889304653832) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 855785095410728998) (lf 1810621) (lf 1810621))) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 981884781439172662) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 7453151215494289850380) (lf 6241869909) (lf 6241869909)) (node (lf 3244321) (lf 891820485338775620) (lf 3244321) (lf 3244321))) (node (node (lf 8043492070650799079562) (lf 136353669906516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624304824) (lf 9372062998708729348180) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526599) (lf 7305649324896429572116) (lf 131407143526599) (lf 131407143526599)) (lf 3473749)) (node (node (lf 1026915284114751620) (lf 1026906483659030556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 101166210834470) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 909811792090497050) (lf 974947) (lf 974947)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 954857684640038952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 6493884492663606050824) (lf 1663051) (lf 1663051)) (node (lf 1108019663920054450) (lf 891806189405683744) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1269899) (lf 105560230330379) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 9150485875051465343020) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 828759097586614280) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 999890383721447462) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 15435874344) (lf 10403111059) (lf 10403111059)) (node (lf 12013887643) (lf 105560230510656) (lf 12013887643) (lf 12013887643)) (node (lf 17114587343) (lf 891789696731185164) (lf 17114587343) (lf 17114587343)) (lf 3506477)) (node (node (lf 2080595991) (lf 16643981418) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1117012562409242714) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 855765300040679444) (lf 66527500738601) (lf 66527500738601)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 105558888153128) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802479684) (lf 666607517010395144) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16712130791) (lf 7453232293481722200100) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 1026937269984591883) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 891809490222497840) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 1026930672914841672) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 882782498147827724) (lf 15504007363) (lf 15504007363)) (lf 3522871)) (node (node (lf 1335331) (lf 7379472334386467536924) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1103463281961631756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 999880488116797460) (lf 7315742765) (lf 7315742765)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 125353654517800) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 1144030862041055272) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 7305793448880598712356) (lf 1040507) (lf 1040507))) (node (node (lf 1302663) (lf 125351439925259) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 8043735279319965663286) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 999873891047030792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195163) (lf 1071965575314260038) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 13422477384) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 1117009263874195540) (lf 140200551833775) (lf 140200551833775)) (node (lf 1099004218327990436) (lf 693635713455046676) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342663)) (node (node (lf 3020234789) (lf 900805693153017884) (lf 3020234789) (lf 3020234789)) (node (lf 1035937878814244998) (lf 1103475377529241626) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 882787997316579350) (lf 16040911023) (lf 16040911023)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 864791193073483830) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 139646433312808) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 101166210482214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 1026920777712959542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 666609717644263436) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 999906876395864132) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 15435874390) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1117012562409111638) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7231871355800711905300) (lf 135805726941351) (lf 135805726941351)) (lf 3490135)) (node (node (lf 56628540153895) (lf 1144000075715493916) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 134703329247300) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 828753601236353050) (lf 1007699) (lf 1007699)) (lf 1105931)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 94565113888808) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 8190984947447971807240) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 118759604551712) (lf 2023543) (lf 2023543))) (node (node (lf 3020136461) (lf 1144019867529101376) (lf 3020136461) (lf 3020136461)) (node (lf 91880723694654925561987088) (lf 8412670155297269645356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 792708308187611144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 101166479114282) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 103366039781530) (lf 9150566950839874437184) (lf 103366039781530) (lf 103366039781530)) (node (lf 14899970264) (lf 7305649320498383061004) (lf 14899970264) (lf 14899970264)) (lf 3244337)) (node (node (lf 6375596055) (lf 819740897712603164) (lf 6375596055) (lf 6375596055)) (node (lf 6778593349) (lf 1117018059967381604) (lf 6778593349) (lf 6778593349)) (node (lf 13282128667113555558440) (lf 7969876226739257507860) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359079))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 6124994647185017716744) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 828759099465662500) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1117009265149542484) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 1116987273641803820) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 8191237149027105013768) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 909831590682116158) (lf 3326223) (lf 3326223))) (node (node (lf 116558702747780) (lf 126456051843126) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575599) (lf 8486484168583169130568) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520101) (lf 8191246158425383026700) (lf 59930162520101) (lf 59930162520101)) (lf 3309887)) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 134702523580428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941733) (lf 738672804677025814) (lf 1941733) (lf 1941733)) (lf 3359091))) (node (node (node (lf 13221798021) (lf 139646432772107) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 7114244136) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513254010252492816) (lf 792708304429383688) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007709) (lf 891802893152731172) (lf 1007709) (lf 1007709))) (node (node (lf 1695903) (lf 126453166194790) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 6051198665889813790732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 118759604682840) (lf 3326235) (lf 3326235))) (node (node (lf 87421711769747) (lf 13422641224) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356162593) (lf 981901274113589332) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 101165002129428) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 6778298373) (lf 900805694495195164) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453701) (lf 16443179040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 891795196571336726) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 954863185889493046) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 8043600165833586163756) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 7231871349203642138632) (lf 51133264076869) (lf 51133264076869)) (node (lf 140204310388927) (lf 1071957877524906022) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 1144014369366818870) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 7305586270103599759372) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 108858631127110) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 125358956118106) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 1144039658134208598) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846502) (lf 8781397857995132813332) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440987)) (node (node (lf 88859811084653856798556166) (lf 9150566931048665137180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 16443179112) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 7305676349792728727578) (lf 679987) (lf 679987)) (lf 1105960))))) (node (node (node (node (node (lf 548869) (lf 14228185172) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 1035913683316555804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 108859906392134) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007219) (lf 891802890870751264) (lf 2007219) (lf 2007219))) (node (node (lf 109960827576452) (lf 900825487650652224) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 8412580083304722071596) (lf 12819243183) (lf 12819243183)) (node (lf 12544200349672429731860) (lf 8191102041038283653128) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204243140798) (lf 7453376409769309945894) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3422724115) (lf 12214255656) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 900825485704495168) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 7231817308207136849932) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 999910174930747466) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651873420) (lf 126459138850916) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235326147) (lf 139646433312854) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 891813891221798932) (lf 66527500755045) (lf 66527500755045)) (lf 3244383))) (node (node (node (lf 1597575) (lf 16644104312) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929636) (lf 100061329932328) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436432453) (lf 6124985639985762959368) (lf 5436432453) (lf 5436432453)) (node (lf 8523800679) (lf 999907975236206624) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 1035937874518523976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 94565114232876) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 101164197216264) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 972878686393663536) (lf 3293449) (lf 3293449))) (node (node (lf 1946329093) (lf 125355869110316) (lf 1946329093) (lf 1946329093)) (node (lf 12953559213) (lf 8043735289215570313288) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 12819095703) (lf 981870486713860124) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 1144050653250650218) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609034) (lf 891794097059708948) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 109958276907048) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 675614716265152520) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 882806693040783396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 139646433148935) (lf 1187975) (lf 1187975)) (node (lf 20669939732) (lf 7822320307239519846454) (lf 20669939732) (lf 20669939732)) (node (lf 16711885001) (lf 891787499989942280) (lf 16711885001) (lf 16711885001)) (node (lf 3162391) (lf 909834889216999492) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 116561118134336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 1117002666804592712) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134568226422340206628) (lf 999876090070286348) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3522881)) (node (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1103503963892465676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 738672809240461334) (lf 69826438324303) (lf 69826438324303)) (lf 3375481))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 119853881704488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 828752500516749320) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 7305703377987562766374) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 1144050653250650123) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 7010429357724455305228) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 891820483728162884) (lf 3522845) (lf 3522845))) (node (node (lf 10671579283) (lf 125358553464916) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 9371981933915436531796) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 6125057704176870785044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375445)) (node (node (lf 125355869642914) (lf 9150539909450900865052) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 101166076616740) (lf 57729796874311) (lf 57729796874311)) (node (lf 1949872) (lf 765696601867157530) (lf 1949872) (lf 1949872)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 704523) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 9372062967922403770396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 5682227753418909384712) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 891803990382395424) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 981890277923356683) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8412616112101741101100) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 7305676339897124077576) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 909818391173873702) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 704552) (lf 10403094675) (lf 10403094675)) (node (lf 12819259563) (lf 954868681233039424) (lf 12819259563) (lf 12819259563)) (node (lf 14967070927) (lf 747674506507845644) (lf 14967070927) (lf 14967070927)) (lf 3391789)) (node (node (lf 2214846487) (lf 15435907174) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 9150612001129799385178) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 101165002719252) (lf 66527500754985) (lf 66527500754985)) (lf 3514795))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1144014369366392872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6241787973) (lf 7231790284410349322248) (lf 6241787973) (lf 6241787973)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 774704907278172292) (lf 1144024265575612488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 7231979435594699227144) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 882802289357127728) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 139649520484396) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356211759) (lf 9150539933640156676168) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 101164465848332) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 10625612834976808796176) (lf 1116978477548240924) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276696404162) (lf 1103489669972656136) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 8781559987581718446100) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 9060401192) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 6125012661583527231496) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 101166076461092) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302667) (lf 1117012563684425818) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 900819988146356278) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 972852292208951304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 909835988728627270) (lf 3293463) (lf 3293463))) (node (node (lf 100065692762246) (lf 126456722931776) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325175) (lf 1026937269984608340) (lf 17114325175) (lf 17114325175)) (node (lf 125909316706469) (lf 828747003763834900) (lf 125909316706469) (lf 125909316706469)) (lf 3227975)) (node (node (lf 1351717) (lf 819740901202378780) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 134700107366420) (lf 127007486173379) (lf 127007486173379)) (node (lf 13503584176538181550126) (lf 972878684648833046) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785))) (node (node (node (lf 1368199) (lf 94565113888779) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1144039658134208552) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 738665111048454152) (lf 14698569923) (lf 14698569923)) (node (lf 134156258083004) (lf 882806693175001126) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 9150566945342316298294) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 666609716033650700) (lf 761947) (lf 761947)) (node (lf 3277089) (lf 972885277557784644) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (node (lf 106115624304816) (lf 1026940568519524438) (lf 106115624304816) (lf 106115624304816)) (node (lf 131407143526567) (lf 738671708118220820) (lf 131407143526567) (lf 131407143526567)) (lf 3490133)) (node (node (lf 125355869642884) (lf 1035913683047989276) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 134701315325990) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 6272631660065350516762) (lf 974931) (lf 974931)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 94563771711528) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 7010393326728413020168) (lf 7181295691) (lf 7181295691)) (node (lf 2040053) (lf 891809487940616224) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 1116998269764829248) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 9371846803936382615596) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 7305703361494888349704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))) (node (node (lf 12013723795) (lf 868392) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563498) (lf 1116998268757917760) (lf 104466222563498) (lf 104466222563498)) (node (lf 17114587295) (lf 909804095509102604) (lf 17114587295) (lf 17114587295)) (lf 3522861)) (node (node (lf 4228112411) (lf 17046683754) (lf 4228112411) (lf 4228112411)) (node (lf 4899512387) (lf 1144034160576118874) (lf 4899512387) (lf 4899512387)) (node (lf 57731139051561) (lf 7305793440084505690132) (lf 57731139051561) (lf 57731139051561)) (lf 3457381))) (node (node (node (lf 1089541) (lf 85767678558219) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1026926274868150312) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285399777292) (lf 7969660047360073564168) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16712130743) (lf 747687705076613156) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 1026937272601968724) (lf 385035) (lf 385035)) (node (lf 450611) (lf 1026915280154820652) (lf 450611) (lf 450611)) (node (lf 48934106603593) (lf 7453367386077380771848) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 96764003221552) (lf 3244303) (lf 3244303))) (node (node (lf 116558702747794) (lf 12214517814) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251527134608588390430) (lf 109958277021768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007331) (lf 882782499758440460) (lf 15504007331) (lf 15504007331)) (lf 3162431)) (node (node (lf 2617548835) (lf 7822194192156302082076) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1103466580496564236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893029) (lf 7010456384819777716246) (lf 893029) (lf 893029)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 119852807929896) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 693629114774667272) (lf 14966972615) (lf 14966972615)) (node (lf 1007723) (lf 882795692287361060) (lf 1007723) (lf 1007723))) (node (node (lf 1433735) (lf 1117018059967332363) (lf 1433735) (lf 1433735)) (node (lf 105015777091763) (lf 8412670160794827784246) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 5534689831825006821388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244315) (lf 111063023288394) (lf 3244315) (lf 3244315))) (node (node (lf 10404098780955983101962) (lf 119860189937736) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833759) (lf 1144030862041071700) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003074083391570215076) (lf 8781343814799604269076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391821)) (node (node (lf 55528357437477) (lf 8043681221830785957916) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177416278150) (lf 134702523695130) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718415) (lf 7453376400973216923670) (lf 17114718415) (lf 17114718415)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 900819985864507399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 7379517379178834346028) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 6494001586253917896712) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529086) (lf 972878685722574886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 10469687324) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 8781316788803793485836) (lf 761885) (lf 761885)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 868438) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1144034160575987798) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7453232284685629177876) (lf 131407143297191) (lf 131407143297191)) (lf 3178841)) (node (node (lf 56628003266595) (lf 8412697168098940895260) (lf 56628003266595) (lf 56628003266595)) (node (lf 57730333745221) (lf 134703463465030) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007667) (lf 7453232287984164061210) (lf 1007667) (lf 1007667)) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1116987273641295912) (lf 57727649128485) (lf 57727649128485)) (node (lf 113263322349706) (lf 5534689829625983565832) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523817079) (lf 12348882976) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 1144019866924613643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 954857686116761644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 855785093397463048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 891806190077001770) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 109962706092076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465551409306) (lf 8486529200181396406336) (lf 104465551409306) (lf 104465551409306)) (node (lf 14899970264) (lf 7453223273088327909388) (lf 14899970264) (lf 14899970264)) (lf 3309873)) (node (node (lf 6375858207) (lf 864776894657396764) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1144039658134257764) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 882786897804951572) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 1026906486276390940) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 109956934729768) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 6272568599774962565128) (lf 5436465223) (lf 5436465223)) (node (lf 1144050661371723958) (lf 7305703376888051138596) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 647199) (lf 7114244107) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 1144008871808679980) (lf 12282388627) (lf 12282388627)) (node (lf 1549287205854937160) (lf 882780300735184904) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178773) (lf 104465953325118) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 12214681654) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 981894677043822664) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 891789699013197836) (lf 59930430971973) (lf 59930430971973)) (lf 3350935)) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 101164466003980) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 891795194289324054) (lf 1941677) (lf 1941677)) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 136347495612456) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 891787497707929608) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 90166933454884) (lf 893021) (lf 893021))) (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 9371900852629469298742) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 6124985642184786214924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 122058139566174) (lf 3375389) (lf 3375389))) (node (node (lf 10671595675) (lf 136352864600136) (lf 10671595675) (lf 10671595675)) (node (lf 175926223028272) (lf 9150566961834990714964) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 891794094777696276) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 8043735265026314502172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 134703328296992) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960177) (lf 909809595080851478) (lf 16040960177) (lf 16040960177)) (lf 3441021))) (node (node (node (lf 900799099506311300) (lf 981884780365135883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 7305658325498614562824) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204310257855) (lf 7453340380972290916390) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 96766755176584) (lf 10469851164) (lf 96766755176584) (lf 96766755176584)) (node (lf 12886417590) (lf 9372062982216054931510) (lf 12886417590) (lf 12886417590)) (node (lf 1810645) (lf 675616916899020812) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 972886378143219782) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 126458467762266) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644359235) (lf 126450951569494) (lf 6644359235) (lf 6644359235)) (node (lf 1071983720075411622) (lf 7305676346494193844244) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473755)) (node (node (lf 88859811120685952419553286) (lf 9371927859933582409756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 134702925938750) (lf 48933703852041) (lf 48933703852041)) (node (lf 13651140118577370775602) (lf 765696604417376282) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1138728))))))
set_option maxRecDepth 524288 in
private def p31210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f40f4506d819241ae06685189fe70f9c7f950698c561a7235cc28f0bb9030e35c80c29f87012c0358fc2a0cf013c7ab506580963d5a831c4651e5501f6012801d00f9021e0288086a0770384014814c8d8b1ed436246cb88b6148235bc0630186018c35b87c50d9640ec0a0506184760a7a82fc41b148141767e7869ea0b71b543a646f58dea030a7d9c2771f65416604b828301c11ace03180c30d661f5434f8079000a40f282bc2af01c13f8e0618fe30285415607d9052884b0264212505380de0a140705037a06e01ea828c2cf1f81413e22d85188d77030c35d878b0f6e173a826cff90e11412621e806306f64122825c06320930fa41e1504781861adc7fc80788d7b1af406150458ce60ce2821c063028540ee16682068e9740ec3a5469380c61a4a820c6b3018540fe200845ca07b07bc0fe47bf8fba1efc2ff503b8faa1d7422e503980b204ca81bc6a30f8a1bb40d9503580c6084c01e8074a0670ab41b750319ff21c72817c0ed042e09c47e0502d8f6a1bbc0d8502b80c600fc1fd8076a0530d7415150278ce6173a7e0c0631fd61e2c37e81fb001e00147e04feb80c61a9c3678fea8deb1bd40ff473b8f6a1cea7e5c0c31f9606ca812c23b05651c2e3c5870aa047043480f5021851217720a7c06d029d407e03681a9029940760df82668eab1cfc3aa501b8f161b6a80cc1bf03c91ad635a80c29f9b030c7e681569e5f030c22e8f2f0d653fee14485e086c740341b141af9ff606ba7ebc1bd1fad405e3208304829701b40d3814aa02b018c072809f00ee3fe43564fab80de3eaa117c08f045d404e14d8362a023018c076818f035e05047f286ec8d631c2c3c586b0a01f03ec12c82b29fdf024c07d82591fdd40363e58742a01725ac09488fea0130a1410350078c8a401633087c90fba1f6a380c7bb0e011a6634c876e9f570a147d550038c3e1912800c7eb0ef71f743bd4fff8c4a1914168821906bd1f2e3e687ca9ffb1aec06147698fba1da23f3c7e90fce3e627cfcf9f15653ede03681a71f6d1c163ea87048df31f1437c4ffb8dda3fe63e286a282a301b40a84fb180ce085c7d84ff786b606ca7fac06501863f8c0a34421813210827cac2c50e373e5432240ab812602aa383c7070e360a7a7d8c03b00e93ca67d8829e8d3b17fc3308f290f7919e634e86789fdf01540534fe18dee3f763eb87068deb3f8437c469780ce3fba346c6f50dfa1a3434b869f0ea63f723a7c6b701851a4e06186b30d6e1a34349869f0e9e3f767ee80789fe7030c1e186b71fe31f143a74fef837607f27f6c37b095a0f227f5c0750006050238dc7d70e353fa6026807c9fcf3f8c0614fdf9fbe030a7f2c7c50d953f8e3658fe18f8a1ada7efc6b91e8a050238fc6970e3d3f7600383c28d8f1f543634fdb80ca00f40768fd980ea3ebe0618faf0d3d3f5e1488fd580de0b7410346d98f6a1b62054c09301513ef67de86f49fa706540a04fd18faa1bd27e2cfc50d8d1b563eb86d49f9f1f543a54fcd8daa1f5c35a4fcb9f5e1ba27e4c0c905653f1e06186b31f8b1a3437481b09f8703e403e46cd8d9a1ed437d4fc1828201d47dfc6c71f7b1f5434f4fbb8dd61b063eb86c09f731a5c37e47ab8fba1eaa7dbc2df029507be37e80c30d2e1aea0f3c1e7003a07ba7dac40b01053ece0dd81fa9f63030c38c8faf8faa1aca7d6c06f05223eae0de8206810701ac0414fa9892a04e27d3c61f0cee3c643214fa580e20e041ea4fa3803e3e8601981e49f3f141c554469d8fce1a743ecc7d90cc13e7649184bb123d3c6e30f8f1a8e6b1744342469b8d361cd2326c1c703921852262c617098a19327cdc4870fa31dbc32386998d321f427ccc61f1f053e5e1638f958f921c963ee87249f271f243234f918c6e185c17e864e9f1f18b41df84b09f1b18dc30b82fd0ca13e2e0e180349f1306fc7c3c05503d13e1631586788e5f1fa43974f838caa19e27c0c7e70fd21c8a79fc2c70e4f198479f87269eff0adc0fa82d08f831f042ff476b8f9a1daa7bec6330d093dee28a8f6c9ef30d9c2f34f778ece1de63f487789eeb185c3264f7389621d9c3b9c7e90ee53dc618c831b058208e229cc5390c293dbe3e687269edb0ac415480e08a7300bc01885389ed7073414782389ed30a2c11c4f678c12180c261864c9ecb18ac19882d09ec712dc7b0c46109093d7e00d803107613d760e081bf06393d6e18c831d012e06fc14682389eb30d0418c4f5780d603f403e4f55822204ca7a9c09908a20e242124f519ea2333c1f38cc49ea33d2466883eb19853d3e099802f03d53d36191831c8e6f1f5439b4f4b864e19ba7a4c3fd07ca331a1e8c07107a13d1e3a88f458f6a1b327a1c0d301b200d27a0c6610f2a3cfe3e687de838707040e186149e7b01c422883d09e7717842f482891e73116c0704113822611ca79bc06b00f901fe035840b00fd194e26386529e6b185c3294f338c2e18cc3284f3180d603f40404f2f8faa1d72796c66106be1f6c3ee87409e5713bc32c841b0b66133c33087791e531fa43ec4f278c8a151c792c7c90f271f743c94f238cb213bc2dd82471e43198438987bb0fc13c7e32c84ef0836135278ec5771e193c6e32286771e331f1c78bc7e90fcd3c5608e816c9e2718943234f1188d611b401a4f0f8be20b12786c1c50516083a113c1f5044d) (ReplayFast.packedGroup 6 0x191a89ec5330a6200d289dc46909c5415e1539056a273186489bc3230cdd44662769118a26b059427251338bb20382806d00d06c144c6094817aa25f1c5c125512d89724472895c6610bd6191a894d0050c85449e3ac877ea24b0ab42f25123837e08e2890c091011e446a88fc7cb0f5944768028646a23714ac2d5511988c6135288bc0670ea63fc47dc874f001607f288ac09108921d22700c01b03c9374e1c0840507a136ee02b80a89b6f36dc0ca8dd29b6f36ec6db819d1c0136ee0cd8197033e36ea6e9c199032e374a889c37b07de44461e1905da0ba01e2887c065095a1f947a381468d57010403280e7221e1f6c36386aaa21f05dc04f510d84e60d7419a510b8c3207aa884c03f01de088c1fd8078a20f09cc1ae8ffd0e7a0cd2882c5010311440e01f83e30786440682e80769a2f440463080e51a2d440607680e7183543fe00d80a8a1fb137c78a50fb8c2a070c01a853103d906be1ae8191035d43e60cd82cf028143de02b80aa8adb15b42b98614a1eb19ac2f0425b84b619ba879c5030cdd43c61c6838b0c293f3604782791f993ef67de81fca1df0e1c1d850ed8272140c0c350eb8bae1a0a874c1b7206a3ef40fd50e788821d22872c06d034e03823e2c7c5005e04ca871c3690cdd43861ff807721bf1aa486ec76508b9436e0d48152a1b305cc0d850d780a602aa862c359064a431286ac2890565434e3518076a1a314a42a550cf84f61d3a866c4cb02b5432e00b80a8a193014c05450bf81f6015485f50c786b2431615d831ca1870cac2df8268a1830cfc07050bf84b202aa85ec1ab1e7142ee02e83b0a173156c1e950b789e6198285ac1fd00260f0a859c45707b142c6138855f0b993ce614a8f38a15f115c1eb50ad8d8204b2855c3812153115c1e850a7858a1c943a0835ea14b050c00acf450029428e1c083d0a1430e041d8509f8c2e19ba84ec4ad028d426e240812ca1331b1400a509787020f6284ac02503c9424e38f82a2a123156c1ec508f8d021462846c6950e45422e0278f36a0ef0b3417f504b86ee0f0a821c04b0151410614a826588b20382130c2650cd6098281ec681052a0d6281bcf410a951dd63ba85fea05b069c0a846af813e40b4357502f87020eca814c6a300e9409e330874706c10e1e1c383850c2940560cc87489fdb01d47df8fd284bf19bc02a825f01553fa61628fdb85a21c1e3978722846309bc11e81b90e0e08c217cc04d1e6d0bc6178860d05f11ade03786b69f4f113c8134f8580c640da7a7c06720791bd603386f48cf3195433c468d80d21a327a4c18f1fb53c6e220845c8fd309cc81447e5888e3fb23f1c08b20291f8632a8f1a8fbb01647a747db831e41da3ebc18f20851f560c7902e8f9b10fc82547c580b207923e0c6551f4d1eee32a8f848f730ffc7a446538c2e194a03cc06300f101d6031807480ef018c03b407b80c601ea2d6c6570b5916ae32b85aa8b53195c2d445a78cae169a26bc65909ad134e32c84d2899f19642674157811a055a0fdc06703f508c6047823082b302340ac415b811a056a1e2c06907890f0e03483c2813f022c04f43c180d20f021e4c06907910f1e03483c68403019c10041fd80ce07f20ffc06703fd051e0328146828701940a1414580ca05120a0c065028108ce04782328ceb195433a44d58cb21352268c65909a119de32a86768f6f01b47f447b58f9a1f023cfc7cd0f3d1cce3e687328f2b1f343ca47a38fba1f6a3abc7dd0ead1c3e3ee870e8dc31f7437046918f8a1a423c7c7c50f451b0e3e286c28e931f54820468b8faa1a2a3a3c7490e8d1cb63a4872c8e2f1d2438b47038e921c0a373c7490dcd1e063c787808eeb1e3c3ba476f8f1e1dba3adc78f0eb51b963c786e48f5f1eec3d747a18f761e823acc7bb0eb11e5e3dd87968d2b1fa434a47a98fd21ea23cec7e90f391cfe39f87b88f4f1cfc3d3478d8e7e1e323b2c73f0ec91e2e3c587b68f4b1e2c3d246f38f161bca3c4c7b50f111bbe3da86ee8d1f1f5c34746618fca19823efc7e30cc11f6e3ed86608f871f8433047bd8fbe19822ffc7c30bfd1a563de85fe802b1a5400a46918d220052347c68f00291a2e3458014835f03b403181aea113065c13c83349f67019c7d94fd3821601947e95081831a4202804c06f2011421e31a84c49ed7025c7b54f69812e3da2057c093015d154e30c85529e3b01bc78e420780de081a20fc099083d108e04c8422841f01bc107420b80de082a104c06f04110836037820c8473025c11c449b8c36126a1e9c07107a5054e0368152810b01ac04240a78126029a056c09301590536036814c8aa318642a845598c3215622aac6190aa9155e30c85568943186c250449d8c36127224cc61b0931127e30d849e810301ac040464f8c2e193a328c6170ca13c5604a8f1482db02540b643d580e20f521ebc07107ad421631a8f749e7b0e2479e4f31809e3cc2786c06f1e1906be0d78074a10730cc0ba8c1aa1030234082817102ad40de1ff9036a0ff1ca4389c7bb0e253ec60778fb083070c9c1314181830619b40c04d619ac205cc0b88cec9ac3345c0ba8d60a0fb084414f507b86ba0a82351c6a30f8a1bb40d843d980e20f6283ccfe50e71406e7f5873d8f161cf237ed01b0df91b4e3ea86d2a0ef040c0a0507580620eda839c1d91e4d41c60de81eaa0df)) (q (ReplayFast.packedGroup 6 0x100477f52b79df6100c77e529580e201ac94a92b59862368c2008da6a52b4a541f483ef1b654a56035929518694ace2709250a5631d447f88f450e9e00240a152af87c232e2956c52b0b62151a64ec52f0aa5322664e8c88a55714a42a252a984fa4142953c7250595160e2c186090afd4a961f18ec8a197031c8654deba54a37ac0ba8d14a54b05dc0b88d08a5471b1c0a052a1904e203431186490f921f1c3928773058e17f425851658c32459294fc61f0ce94a7601380170b7a0eca937c63924dd4a6e06c8027083d46f60ca91bc989b1f24611c725058930466088c23181605cc6104c11a53630440ba8c4ca53705dc0b88c0ea533076c2dc854ca52f4a2c651529580e201ac61d83e718614446009800522214a4e038806d00d6312c1f38c42a4f70c9493d52918b7a1542906c5b924194a3e19382ad06e54a36038928d07d20fd46cb528d80e201ac61883dd185d4a2e1f483f51d894a262e0866ea50f18dc7ba5285a06a1a7c0fc8748a14f0adc853510386ee440a733c07100de01ac63f8e33043a399a941d08d05894a068fb82c4a4ff08043668146a4fb008c00b81388fe70d7c3a387f2993b084464e527b89fa05940c24de187de378293cc07100de0fbc10d8e8898cb08646325277868249d6190836e90cf07540ec8866a4e701bc036834f05760bea40ec81d100a0efc4065271842e084c71e526f80e201bc2e88582a4db01c4037926b8a5e1602724c07100d6328c1098e48a217199c88552699e6e007410352678d4a1d441f483c1000e01da886c191221949961388f4e8d1b1a340fe526384720aec930c3230631497e0d0814ca4bb0ddc1ef83c0a4b706dc92cc27f03f9495e09c81330a06126291ec04b24793ed60288fb4a4ab11641e95253819a032c34085dca4a30e0c212524f8c761a12926c64d040d492e266815aa08b067c1409044847f09bc11f524980ca06747fe524787221852922c0c7018a0e0c02d8034a48713847a9524184ee080291fc05b07660edc24a8410a47b03e4040523b88aa0e4420f52398f861ebc2d352378f5e1dfa91ac7a90e4548ce0a682faa2ff0c848bf523191f604a44b3522f8fee04a4403503b80da40ea916c7c90f261512915c6331ee948a6190866ea44f174431c8682a44b1884321521b8b6e486a3b8c04d010512261cf8771091217e42fe854b22d347dc16347718eda1dc43cb872d22d1488e2fd82c8a44314ac2a251e78bde17c48f3521f8a02148290ec63b068a1a1a90dc39d0b26151290cc61f0c85435e3358669030e435c0c247598a5e154221cc5bb013a1f0c3ac8438a42f0e8c1d58034a0eb006c83a52158b72075c14d824ca427015c05752119cc639cc2d28e7ca41f07d473d4fbd9f7a01e239ac6390e6948360eb854ca417026404a84fd09cd4826319864ea40f18d432752058056081a901c3a10bff17fc900c76f09093576279911c9a9f35746a7817319c947fe163872d0fa6191a8fec0930032025c01581eb04d147ee2608498a3f3151c8fbc7970e51476e1938093012e0ab48ed51f5856e0b1a8f9c4490d75356e0ea81db10a9353629585469a23025c6a68d1102e605d46ad4d119a9a024c04b8ce102e234428f8c32921d947be20d84cea3db118c24351eb8132025427d91e090171fec094880aa3d3106c2d551e7890e479616391e38e5a1dc2876c0930052006404a90ed0301478623484e8a3bf006401581e4a3bb033c0148152a217442c13451db8b7e099a6f3c7c30f2e15126a6c093012e02546818de702ee3532889c445222547661348019005607aa34cc699090d450623191410f79475e8af8484a3ab0a2c0e28208a3a70fec11085411485474681591cf9f7e05028e6c2852381472e527839d147947262f685f90961471e0e581cd0c29471630a81cd0639470e047826f1ff947060de8208a37f019c0db868aa37b042c7f151bb844639ea8dcc27d033e1d3a8dbc0e901e630428dac053236703ec12880aaa363189c33b51af88b20f5a8d6c28304711f9e3f387c6a3573c9432251a98a56152a8d3d19f01c2025418e51a58852468e2138ce8a34340147895101a2020f02800d00109a1426e17f8650a0bb10fc1f4905d078d08c62d28230847f08fc04f86b1045d055e0ca810b02ad011e023909aa33f025c14680e0a33b0a44103519b8206042c66c4fe380ca3f8a826d04d045d466611f9197837608ba8cac05d0069464e0dc8241045d464629a918f8c7a18528c6c44d0aba0f0a8c5c0df019a082400e8080a313068408a8152a2db11448b64fe7831e3f9c0a251878b524616196822b062d460e12e80fb015546063358669030945fe19d82bb062d45f62948546a2f71e743c8517989fe19ba8bbc4ff093104f631b864e826f04f400d8136a2eb183c2a85173851a0d628b8c50f083d45be261915ca2db0e241e9516b8f2a1eb28b4c2c90bf6152a8b3c5bd0bd145962de866ea2c7185c1dcc32b0b7e19ba1d7c3af003e0ee28b0c2b70e5a0b128afc76f0fbd457627d84690935456e2d89120a2b313cc1d08436a2af141c26b515588d2127a8a9c3a709410b4e15b833105a545463b58484a29f1f0c3d785aa870b183c2a9855100ba0e141d8514d8f521c328a5c5051f3145262fe82c69f3712e47cd5147865a0c628a2c4fd2269450e1ca8498a2831dac243513f8c3e) (ReplayFast.packedGroup 6 0x20ac1f183e907de097c778482b84be031c03588c0903b0f6c26444af89da118c242425f84be12d406383db00e201bc013801707620ecc261880d103a209c25684af0b0649b42e186391056205e33a8f190c8d1fde0db8fa88e0b13840b646eb831e03cc7f146c583ca155a356c5cf06ce32c224bc08b0122349219ac7690909097e40b80c684bb0674256814284b706740a0417fa56a0fd41fd8efc818f1bac24b807102fe386412f8e17066a0e5c12e80c7002e02a40388be10a02096a1cbc0c7002e02aa19ac07100da36fc081806f1c1e00ec1ed8061004e005c68a808b01ca0cd436286ad013e08ec84a8e07206a06dc350868f0d820e5c0968e2308ea0ec2362c0711a2a03940378e0f00761b1219ac0711a2a03940368dbf020601bc707803b01ae031c6f587f71c42066c13e82cf21f2414436782130e7a381c19a835b056608ec12787051c291fde06b80c700e20d9c1898e15204a1c1603780711c1e06ec13b80e5045e1c24362cff900ea086c714425f892e01c4036817f1b7e040c0378e0f0dd63ec4138869f0e0a1b1c87c8e2104be1b1468a8deb0626466470a46c5892e1bac0bf807104be05bc0378e0f1f621a9c38f8271042e03bc063801720c2029a12fc07100da36fc081806f1c1e3ec435086c100760f6c0968475257a0e6c711417f8dd601c40368db902fe097c0c78dd90802377212fc6eb092e03b401d807100de097c7448eb3042e40a212fc6eb092e03b4038806f080206c43768ff904be3ec4746425f80e23ad20bfcdb902fe1bac0768497007601c409080c700de01b43fb86c517ee39c46e6818f20521404882825f1c911b1670186eb080236e424b80ed00c2399c0c786c506ce06c43768fe520ee1f6a362c17f0fee1bac70184011d2e125c73381031b7203b401d812101ae01c471f835b1d3e11d4281812d03121afc362900f0d8e1a9487c90351ca53a7e1ed86eb1c060fd42008071004e005c1d88eec9d2f01c40378e8c9ccf01c40368ddc9c7f01c477290109c0736e4375849700da01c46ec810301da00ec1ed8027002e3bf41fd92791dce01d41d886a108ea42b23fbc7f71b731bac24b80ed018e01c4037806d002e05bc0bb81711c7e3a246ec8d3b1c06063c053823b1b723fbc1288e5b1d3e40d40db8277209936e603680711bb201bc7448eb31b723ec410b90510d3e3b8c3828313232e3a7a71fc49702de1bac200817700e2432c69f4db980e209c413e82771d560c4c74b417f8dd6125c03880c7002e399c6dc816f02e205fc200929b015237aa0bfc0711a7605fc7014db98dd6125c076803b00e201b43fb8db91bb238fc0c790289b731bac24b87f71cce03b401d807100da100494d8e3f00ea1a9437781b1031e06346dc4e3f86520cac06b80c71c7d4a6e038817f1a7d399e24b8177064a1fda71fc2b3212a38fa0bfc0c7002e05fc95f4e3fa54201c473382131c7d425600b9094996319c41ac4bb1a2ba0ec2375d2af09fe125c035807118be330c07a86eb17620f6c337929d253632d42138cc08dd701ac038806d1886063c081806f18fe4b240d886ed0dd63f9436a90f919620c348408c52a59301c403581771832031c00b816f257f0c8c05352af900e0f6c038806b004e005c1d8839b1969365e307849e91834a3465f83dd19a1213e1f98cc2892f213c4608d97092e14142904d978046005c27f8501026a365a946c3e7255d365e035928d18691f5616787d49183365c1fd83f5118201c477e52b59dce10047764d9780e2213c460806f1d02365c77ac21b0ff937562de87589b2f213c46080711dd930de3e7864891830fbc1f18497109e01b46cb8dd4909f30dc24b83db00da009c00b8ef50762125442783ef1b2e3522427c06b07b6009c00b83b1092a01b460f8c3b095a130c4608599109d096e06b80c721c6096c1594ef580e201ac95a8ef5186d49ce192816c9b4b1cb41654d97895a2032285c6d10f1a142a61bd27307b6009c01180170a0213fc1d88d97027630da6cec6230c8d365e0118017027601c40358d9d18620fe46cb4d9d87da0f7c6174c3780e201ac61b8da507c6367294acf970c8949ce24b85050a3d205e038806b25823d4440b83e519a1205e038806b1ea2334a24bc3db252a205c93992bf07d20f8c1f692c9092e3bba964c8170a494b1e0dd8f4ea58b09dc8c952c3a3ee1532960c3ed07de0fa478552bf902e49cc03892b68d2f09dc34b4ee5859e3b92874c21321d14a8614b82171ccd49ce40b929507b601c403592a1198a330c1f8927319694a8603583db2542333c1ee927319754a8603583db07ca0f7c65c9273892e14927d4c21124c93bae0c781b2892f009c00b84970761205e94a88171dd649cc95083dd0046005c7d4806b197d4a8694a88171dd649cc0358cd0a4fb059415d8318a4e701ac1f383e11dea32e2775c817252a01c40358cc31dd60fcc77a8cb4a3db18ec93951c989da47b2775c81700d601c46634817a52a205c1fd83e324fa130c25a92a0902f4a54775851b096a008c00b927d0c36130c24a880d102e19bc1928132902f209c03888171dce0fbc77848178b5e188c1f484010c861f243e387930ee647242a285bd102d3bd624a927c9dd701c401180171dea3ea47754ef587de49f424a8ef4a57b009c00b83b0a5771a8c81a52b98be20b1a95bd2b707fe))) (q (q (ReplayFast.packedGroup 6 0xe0c36249e789ee279a988c2970bc54c3e3cc879b0e5a1dbc98282c8a61b161c912530b89f21482965d1e725954c2615685e8a60f187c31189f4a60b17f424553038b8617826b2c4550bc1355e6ab8d6502e633da980c1d922f937be3068deea5ff161c32252fd8e561cb43b786610bea122a97dc5b710554be61a7863b0d0d45268a4848aa2bf457c24652f7874216dc8eb52f585764642979c38925e3114420f52ef881a014420850c782da431a8ccd1990d0d4bb60aa84d2a5d7195c29585b11e82151a974c2b7189948e632b852b0b6248e2973ce530c8d19e631485070cf14b9606e8358a28712d48a148ab818e22aa443c0c7110d4036198900ca5c700c400f8138a5c3048416352df856e0b221b1c3630c8d446e2d8911aa5bb165453a52db86122f9296cc5fd05894b5e31583310ced4b563128644a5a7415c2f252b98cae14b431087bf2571453e3b7879899331f648a7877919314b4625c84bd166d4b3e17a92cd834204540b652cb8c8e4b263e487250ed2455a960c5fd090d4afe6268648a57b195490752b98f92191295bc7a30f7a1f247b792b90c894abe29792aea56b457c24552af8c6a15ea953c72305893dde09489029ca74a9c3e447b99ca61ee24e8c4631eee44624cfc9d10b2a267a7bbcf7709094a8609489faa53b04a447850738b2a41ca925c46124954a6e00f81eaa52711542f24f9b88c23e6a946c2ab04d51f9e3f38646a4f30efc2b352678a5a17142d6525f898e1472925c1291f37188c7cd52418e5a0b1a806d00d1e2548b67b782c6a41f1e8c3e490029fcf01947f3514f8cae453a8fdc6550f461f2490c51b98c3e3c9a8dbc129091a478c16551a9851e178a8c1c6330d0d454623091510f5944d632b85b12269455e8a48486a26b14ac8a7512f8caa448630f911ca21f4014324510b8c464472814c0ed205110e627b84388d5f039c3574fcd832e3f327c2c0f11f0938fe0788e3e9057161c41550fd8cc6442a856c0f124cd08fe074823ea0bb163c90742a381ee0a8a81ec06723713da607681b09ebb03c482e4f5b833a443a7acc6111ed13b8e2d88ee29c93024c7244f1b850a49a274cc3ef251939fe0cc924a9cd311948ab4e3b84f208ba70cc0f51e351fa607987e88fcb01a43f247e380721f8a708c4ff23f51c5627e87149bff13ec70c41c7838e3d6a6fec1a50e0937ee2d891a89bf3045492f4df781de46da3ddc3310f7537ce0d5903c8fb701943ed4def86423d626a1c1a521f934260e68d09015534a67ae8f869a4f108420f838f2269342600e801f0472037c20f4d038cd21a0c344860b0626139264cc5f909a91c560b284e6816302c424b45858cd619a42bfc16509ca184c18e44978cd214820e6c0cb019a08e4019841e816319a42d7808d0122022c0478505016248b42de88d503b6092c388870d0e2a3dbc3bc875b09a610dc4658395074222e42349120816316bc045808f0cae02c40e68497039e19848979240892f0244047808b1a4e16f42df8e3b092e460c751804b192208846814497811e024471d808b1a4e16f42df8e990afe03e424b457f8116023c0488d270156012c24bcc91043a340a0e6c0b10b7a16fc048808b1c0607340658239003a06fc2bf80fb1a82125c68f82151a0515fe2de8091011615fc24b8d291a3d15fe2de85af011a024407c80af193205f41898584839b16fc70180b10b7a34240e681e71bdd0736046808b0122342c0d28e03092e177c1418d411a8608e42af8025039a207c82c84570afd37be04580911a3e125c2de8d299a5208446814d0d88b60a3c0704d099c0616f42d780ad01560074025805500a608e414682830b0932666fb8df31932340a2c2c16f0122022c04785851932214c42290ad1a07214c0ed88449933326463682171c81326610882131931161671a8e7f1aee39a47088c81035f08740d740b18b7a16fc32b866b0b5e02c4006800101720234048808b011e114c20f84210066007c1c18391071213840f685851a0637bc6fd8dfd0156460c07c8dff1bf231441ee821d00f21a7c7e783c30a5a453a2c2c08d0116380c11c80cb051a0a3c05583191a1a3424680860d0aca161440f525988ae374a920c5bf100148b62df886e91a3195432c88d0a333183418b519783b6092a890c49f222304841654e1982ca3862865c1bd040d42b6125914d2241425615d82f2a0ef1e0426b506389824132830c60b1ee941362349176a0870d1492750258b16075c2dc917c9f630a141064fa9805e006c0f54f6986320c7c1918f6a9eb70b641054f518c22160279ccfbf00ed06be01d81ae878b0ddc1e2468da2221a32776c1bb24813b9602c813a9d3b3b5c77085a51d393b8e1d091a89d5713fc24d4ba58c5a188c3148ba49d3f13cc4b284f111e93a5e28390629d1b0fa40bf4e898c7a14bc2bd4e539ca63d42733c31d049e3d6a3dcce5319a21ee46694e53a5824ada724c06b01f23ce271fc3ff08b9388e07c90429c4313e470cc46909c9385e29b80349c2b0d64190831c9c0707147b44de19bc207540ec89bc9bc3266c0ed89a89bb316fc15943b98a020ee26dcc2850411349613980f71e5d32c60428083019a2f8600f83d0918316dc2a2482b8c4214a491686448d3b0adc34e425f8aca4962063c25f018e01b40359293188d031e063825f00da0fa46f0425f818e) (ReplayFast.packedGroup 6 0xadc846546f85fe48229a4c1db26914e1e0ec93868f6b0adc31887b4a86350c49c8546da312053c01782c3272151ae0ed9469873a37ea3adc41b0eb54b063de8f3f0ed64b02a33c3950a9551963c98dfaa8c718a4a1254618f763e067c093248b5314ac2d4545d83b251728e2d1c52721517e38b879aa8bb4c948fb8d4ca8b7196432b8ab0a8b3076ca2bd2811a99515632c865717194d760fa8568a46f48dc2d3426580e209929a6d32503aa29b28f0c50302ca4782269c41b0cb21f6489a935d09a5274620d83a1095e27443b681550f5e4d3418e5453870e0eca9ffc3a127fd51460ed9448a6af0e849ab544f8b664c5aa26c5e920ce103aa25d0f107b1134e3bc87a909a5512632b8f411dc550c600e802f2861511e0c28187288b014c09c544385264932a20c551287f01740f2535f8cae4d7aa1ec6471e3219daa1dc5c30a0a4cd2a1cc453084150de360874ca86b00740178138a867107c00f943182720612a17cae1154a4eb452b542d8bfa4f2a269c41b1e3e134c2fc85050b4e170c99a542b80ba3e867d083b0a8530b7418b5173a2e6032486b5173863a45cc18c5427869e4ea2a12c7a30fd619d2a11c3591ee1508632a8657174d507e229841e9ec70e6c7b1541d8196435a997c505265d506e2eb85e0845f06e43488709045d50660df91aca82f188c89654158b7a3272976c50525d9504e1ca94118b7a15623e8c7d1095d503e2dd85b3153d503600e80330761502e88e94098bde475a8c7c6190a5e463a9dac65727694f9e895872d27ce0b12a03c50526b1501632c865716b9500e312862115b134ae15b862505a108fe7528d2b1d36010c11f540185360d7a9dec0cf27794ffe23091d6900b031c40253fd812a00849fa49d189da2742760d3ef062d3a9e04a802b272138766e78e7719523a9c70e87d51d812be630f86250c422be29fdc14d05e14fe6210845308aa4cd29fbc0ab03114fd618c831b012e4fba9f9c32527de00d49f8c16127214f8e19293b102c20c949d893e302be05329f7c2c1058600d26f7cdef27bd4fb61a0836ca7d7106c4bb53e98cb2195c5ca512b8fa644aa9f3c5f70be244729f2c28f0d094f8e15d834f0c764e4c17d53e1862e3dac30a53df86821a1a9eec7d90ef23c7a9edc4ef23414f661c1841ea7af187c8ff53d58b6616ec55f51878a5a17148c391b0a7a716cc2dd8abca7a312d425053b988be17f49dc53cf82aa0c629e6c60b091e3dd23f9c7f30ced48ce19d82bb24654f2e0ea82c4a793055478f53c788be12629e2c507253d4f0e10193c18b0215f49dfc45907a14ef606d81ab1ee14eee96b83310fe54ee6970849ea76f073c7ca53a98c6e0aec124c3252751026e19287110e860d7c1968317031208ac04d8248a76b195432c8b96a76705549d8c2bb069e0c629d7c2bb069e0c5a9d6c1d526494d5e32c9356a75714bc2aa53a986320c5c0af81611c0648ca9d3c38308454e9630f862515f948b691685eb0bee47fa793d00318473c9c3e485fb18454e8e2f89280a7432afc2dc8b9e974316fc89b4b9d973a2af45a38ba115f6076c2dc8589264a47dc8be539f8b724e5a9cec2850bc54e6e27f8520a7332acc9938aeea72f076c8b0539583b6076450f53939c060c5a9c8c31d06324e3e1468238a71b0adc8ff538b8646431a518c59314614e2630f93849483164c520538783b628629c2c62316ed4e0e7928642a70341cc508537f89f611a424c915d0706016c1d9537d824247d2916d11d0f7a17c4916537ba67e37ea9bcc4fb0a414dde15d834b062d4dd607987f6a28f1eb43cf85689f333e640aa91468d8b16f43624f2d86623cb29b9c5bd0bc14dc630b82bb0c6e18529b7c5bd0842108c22a91250d894db63068580a6d7119454c53698bc237642f3536785760c7a853c331214d46ae2d891ab24414d962328b54a40348043cc4497892e17826b2c4971ac93c3e3968f0ea6c70e848eb53618f2a1d0a9afc5b50fbd4d760aa822b06394d6e310911ca6b317143138674a6af118c8eb5355856e3e4e3df8f92a61700cc11c52eb83b64baa6b2d30b1aca10829a9c6010c0615ea863c16d218e0c6a9a8c7130f5e093499585a6a69f12b46794f1ba46247d2693c1d5149d340e07e8f1a8b0b19a42c28d2708aa340a9a6c22b223547968f2848ca61f04a427a930f1bf54d2e15d917f067618dc17e8e0305e54d260ec8a20a4bf19a492f511fa23e169a9a3c4b524554d1615b862f0d2949e629685c524f14d0e2fd85a6a683076450a533fa3ee0b2a7fdcffb0bd1408681085e8a67b0aec31e82f6a677076c99cd2e91e25120e32387c90f261c946fd848305954cde16582c70bfa17c424585410c894cd63198682a66718cc998c4c71ee94cbe34185c30b4d4bfe31092fea65b12d420640af80aa02ba995c5c326530a5c2f35069856e41a2993c1db264b0adc1625323890237ea3adc3a10b661f7c3de91350eb61e5421b82411dc515fe27e83250afd491e1c792469b4b369433053218f861ebc98e4e89993a160c2f38e891f554a4e949841ea63f076c16546c58066007c362529381be0334949531d8a5a17142d35303a60648e298dc32502ca1394302866ea2c34584330531986420aec19d8318a62f16dc2dd8ab6a35308e414191a8a5270acc94953159e42092a989c09d0fbe1d6c21b46c58722)) (q (ReplayFast.packedGroup 6 0x16145ad8483161e41a454d4b5b8c760d3c1244b0f89061614295947d16b613bc241858528fa14ac1928b5b280a2c3a5adca9b03b630dc99c858715aa2d6c893c34f0e6941a61928a7908363c4c3e4877b0f56446c115831d26d64f22587d1a126be1ef43e187810f961ebc20d930d22362b64115922725da0c7257dc1db257e17ec61b4adda90a2afa569c6550cae2daa3bec4ef16b9134e198835e8907120c3be84d2954314041928a8382ca511a533c34106de177c34244d3a6460aec15a861314ce5084771946b15422b4c2958add08c6134c560906915052b76a288ab295432a849cb8adc94cf19e49f4946b14ce2c3c569cabd172a2bec1d08ad2961f14ac587846309a62aa48938a8289a7076c1d084d296ab032c0554b0f96ea11849cc4a67a7d22d545508b6915ba2d7c3dac465161d1df630683250a02427c99883af0b5e0aec1619201288e079c0aa816514ce4ed43da921f09da118c28284d10efa1dac1d084aea4070bfc3275201864a140484f9427057651ba893c3a128fd3b8e16186130a020c940b2914509d2143ca194aed83b64d02569d32723c612ba33cc5112289134e89384ae8907134ca27848328420c9433c8a9928d62bb49b2942113a2480a33cd421064a2d545b68a9928d619e45af4a99864a14040b294308907513c2808483269652d40aa8165276a079c78283af14ce1ed4276846315320e844cb84af0ece1de4268850712ed2a6619289d08f6b25ac3da8a9915a651c459247b588ca3b8c28384ef08ca1ed2771caa316622b7c52a85970c6251d23dac4d10f6a1df2533d47307423b8c5338b3f03b24d8a771d201154a076c77191f7285d48061d0846109e612143b68797270e37ea782c4c70a49120ea278325296a05949da84831e0a480492fc4ed26ad48065b58b53200313bc33c4f05a76a2dcc9a88b5c890752d40b293b502aa0c94a2792010906274454c84ef03b619849e7872d25b1120ea5a8165276a05541928f052966120a3f8c6372661120e24193a9065a13bc80044838a0e119424184ef09a21e043f887bb26be29e2782c465296a05940aa832513a23c12900d44f24022d3455281db09e65122900d3b5289e48049a8925ea6c7165c72c535188c213cc9b1525f864a140484f8a9b161a076c92f863727522934998832d05362c9c1af839d28ca1d0292fca9b03b62b54a39925f28c1480655a8b61074213cc23081db2401497e282925e9e0b14ac551948f08363c7c3be877f0f2a37ec1ca839d16624d442638431081a3d4c78254b5864a1404a1853bd864a057c9de54b389da19e2a2fd45f04992e5e5cb84ed16d552c631a9330a8eb14ac0ed82b728e9423632c8679166d134e2c284d3211a51ae27784f316bd42362c2908ca84f0d041b785df1ef9423627784f30c664cc4a139472961f14ac8464ac5864a0d4c0af83188f6b14ac3ca87b514f251ac5634483961e2b145858f1f0a56120a9ffc39d27fd51ce5ae8a9b15aa2c9ca38c1db056e516e1ce949ca7ff165c90653e586a21764342539995de51c49cc4a7d8a2a1a22269ca7d09a64d9432c944f064a480c29587bd13a24d9432c8b550f6a4f3c9d98adca4074d8c5b444d38cb2513c192942709a64dac9019363153d480e9b586590a56274453c94731531134ea138659289e0c94330872d09a6480c2319362a4074c9c56d4a7da89e161453e93e916be2bb69ff8b7494fb1614a138aed1562516c53e8a9b154a14ac15b863108c2480a576d42727ca2dcc5ae8aed264e0e84395876f1ec14f960ed944f0cae14ac3e187972456152c263839d12ad4dae231936aa6cb118c9b253e1a7c21a1238ac35127ca0c5a2c2c5010a221c542c2931aa95f140c24d46798a0e19e2a56caed26762ac2a53d12b0e5a0b140ed945b294d52ae30f9073a0e62852a4acf6d06e5524e2328a1695572aac2329492a7bb52545514f9388c63e4a9e7c65709de4f729d1d3a30a8d385e29a8e168cf311943ef86790f020cb49e784d0890316c432b81db0f7a3dbc3ca8480a63f1ef47b78795263d52a60ed847c9f33141c7cc53c7872a4f1aa53d1a11501442ea438aa7262e442aa52c7650de1528e2d89484a94316c432c9485293e4f8c8858aaaa93f196488591a114f53e663e487c70ef63c5c7cc84d0a8f316c40eb94788fcf187c3f34c37986e151a941ca9b14fa2a942309354a287076c2dc928308be076c31282b7058a1ca439687970fa6152c8a18646a93b4a046fd549b83b61ef4a33c7951ede0b2c16281210bf6519c24f508d83b60adc8465393869e18ec9c954998b5e48a2a4bc6230c4a2b82a48d3b52921525655a846329274d5454254918b2a28bc9cb8a20a74316c49d0548f83ae2952a46ce0302be48caa45c70f0e814c8e2dc85b115794c7e2dc81db263e4c8c9f35489a8b62ac453e85b12341521e2dc948583b64f9aa41c5d10bc130de3cb8c36a9031654512547783ae51dc32454798b2a51e29aac62526a9120e3da877c88fb120c23e847f26f551fe31885fe890337ec24082caa8fb16e42d88a9ea8f7195c8b054798c8651de7928d4ca24f453c6fd4435a24e10d2900d2011dc51d6e32b875aa7270aec9c99094a5070adc94150018c52119428390011f054fc6192802f27e145ce1929172a11b18c48469324a8eb1a543c88d4ca8e71ed43de54718c62) (q (ReplayFast.packedGroup 6 0x1f243c98a91295a1964277910a953306bc2c98a9796b619c404d84c1047e06bc54a84ef0cb252848854a95951a4cec5654a918a56486a3eac5071e551f460ed8f268907486c5484393a4362a5a124c16509d106be0d78a66847f0c942348165272200cc1c941af835e026c280832509864c8ca10823f0576120c54a815502ca2a842958a990faa0c5c124822b0c1618f424f9467072a1eb43f6949d0b5617f43e8918708362e4a455c4ef13051f5604d823f0576120c54a832d064a06bc2619323284205945508a9902be0554260850103121df429080570a0a127c22f87d1279e2dd45a086290fa91f469e78b98890708fc15d8325013606bc261942126461404090849109060594550852b15321f4418b822b28ce4dec3d685ab08561ef23e8c325035e026c2619323284208fc15d848302ca2a840af84910242130428087d08fab3e0c3f5879328d11f4619685210a32116c54c946726f61d0c2f3829706be0e74584448389220c9415d85010c3619bc18c9391069a00cc1c985010906435a1c9c5011bfe0c0e8b884e8847f140404d861b064a19bc0d784c328424c8c11f8613056a0c0c24f839507264e54a4e8abd172a13bca4d439382ca4602181c303047e026c2618325098222ac28081af026216a48768af102be148428c845308ae0e4a2d4c16523d62bc2181c23f01360c94280861b0cde06bc562831121ad08fe04d84c306060c94a3681af28424c8c2608501047e2a540af816515322a842d483171c0606243be87d1247a00748d687d48b5305940af830306260d6406f82950842079c56e423f8136130c0d79421264614041928491047e0c6418b815f02ca2a64a3387ad1542380c11593230136186c90f85a90a32170c06f84570b0608e431f91c6847f026c2618303064a140430d866f264606bc8b9815f02ca0c4c1ac80df050e0a541488421047e2a82578c501064a061c5aa8f7095ab0c241784ac5819603241ac4aa1a8422e545d3900117092a660ed8aa915664004560423f82de05f40f38add154208fa0d7c1af14cd2a5628083250309299e2808524835f140404d861b064a19bc0b784c109864f8ca3688ab0606299c309860d058219e49f28239152a1cd4343868506362e7410790af0a2a177c04a84210726062491e8f870faa2a846c48ca51d4a3af40d78e1a872718443098131092a0e4c9f74a9594ce0c4404d861b0a024f8c192866f243e37cc86b818701f6179a533c09b0c36130c28093e306061304455832528da19bc2c28a9506321cd418b8155173a08ac701921f0a0a299c0c4923d158a127c7c48a98958b015c87b83b301964c2a54cc5af08be182c34285c30bbe16a43ea87b1270e2a8483b4a678b0a186c1928ea7243e145421084c10e6a42bc18b83190262124424a817d27c218241c993f3037e2a645508a671dad2a565628585064a026c30d84c1098614049f188ab06a22b540c2921f03120c4c28a867f1be648f48d380a101f62a54a29849e952b10842618303098211ac24783d103ce265456e8aa11d9e32947528ec71d360f8c11e8a9495bb38e472885a51c952b5619284c109864f8c455858527e23a9c30d83030262124424a921f0a2a19fc6f9842121f647144ca831302fa2b5211fce73036e08fa56ace9d14ce2a64550c41b270d2a6668d8e4d0862391a533ce4b0a823b1a4e8c52b0b4d1f566338dc31c6238f472287d51c091f46280818900aa1df628081890156120e83585208137026c24182bb13a1120e04d853d14ce1df424193a520d252b41d087d094cf3b8c54c453d8a020c9429e86070c1a299c337477d8a56195c04d84830a020c9456e82b50c0e183416182bb0cde299c550877d15aa4f7430f8f9316212b5656a875b89da1d6a3bec501064a181c337860d14ce0aec29585b10efa29e4312907295bb14ac2d886570136120c54c853d13a22b749ee861f15e22c449c084630a56195c9aa4b118a56195c9414af18c3e14ac2d8907295bb14f454c85b10cae1df456a84ed22422a6429e877d15aa13b42d8949125d52b562d886571bf64cec57849d1a7e21404192917f06760dbc15482b10472007409c93f68efb1df430f9479267628923bed33b15bd14f68f88325158a0d0418b836f055208e490f80251ef5026e29e809b05760ad42418ee3262e52b4a5384ed0ef914f629e85b101360aec2418ee313a2076c92f84f32911274627993e68a7b026c15d84830a7a3b8c56a8a9a8a7b16c432b853d27b629e229ec4ef2945026e241853d0136274454c8add09e6513c8974adda7422e5c56e49d1a8fa2dac54c877d225d026e29e83250906026c54c8b1113a216c455a861f225e4e1c23e4b118906026c2d88657162213b498f4b11890614f404d8a990b62195c5888dfb8c3e52a48904b618a0a1eea588c5b103b64f9c9c2847c813714ac2d8853d09062a64588809b29562a8a04dc5b10906026c0ed84ef27cd026e29585b10a022d840ed861f225e191c97387c90f9604843c987ab013637ec14b85e70b8610ac2d34b11953216c45888b0d240313bc8974b0f8a0a487a56ad33b15a914f6241858516b62c3c90094ad0cb213b4231948715024ce49aa853d234148065ad85850b624804276949f09da16c432b931ea40314ac32b9283290e076ca4b847c961f2d6c2418b0f20d32a7c99d8ada961f) (ReplayFast.packedGroup 6 0x24b29a8c71f0fd14d2e02781eb03ca17042a8534181ea06c299dc1c50516081a991c04d02714c7e228838907b1445e88b83c3001a004c7a753178442309a985c383283d4aee032806705a9060e2df8182802b0b5495d80650029139627c851109c94bb6149820c9847308c2f693a29847308c32252eb825213d496552e78ba215ea383c70726494b6629794151baa3e8c968c05d2782080c0f246758c42171433a52bf8c1e13942748391283d4aee16882d50336050a160c2c112591e1628481590daa1e12958c66d0a414a3627b92bca0670c9c819528580ba37fa941c5bf2451365e25c8d97227d2bc6039894915e149c603693f5022a00d2936c5650abe3b4a0bec17d02d9411e03190469e4b00ec082817101da05647928076a4bb112c92e525f887e129c92e5245888a0dec1e05221822a37f290dc195028542760ce909ca40303bc03c51f38b821d6279cc0ed0fb600ec79c44678206119c25951c782ca47161928318a37b0cb43f351ada89e44728d3c12923e946061f18ef0a2e713d4246517180e201bc73884ad1cf11a6634c8642a24b16fc8924d978f921da47b045579b2e155a8a1c5bd074e1d6289cc28f238e498a899c57715fd0a8e13a82a293a316c44e8510b8b624882724c1ab1c91058e27e816283c317040f0510780ce4a127d3c2811f4d440604891f29fbf01947ef50fb8322441a875c0ed2575435e03292b09b87063c6e150ad87ea00fc03b47d7a15a0fa47a287d70022000c88042ab809e3e2a152c2ab054a0382800c4f92001431629a83d0a183147c27f8501026d42362de94829ec713cc7b1507780b60ec2839c5170a4141ae342828f0e2a0c6c08d816ca0d3175c89950218a2a43aa1a3c349068e0382800c5110a413f2619093ec9f2740842f04f8fa2fe0cec127836e9f13028c9464f8780ae016c0c04f81812a02642744f7b8c16183408f4f71864a025404b80cf01a243149fe4b8981f202aa5b6c531074a15425a5cb89169612dc5b64b0d89de13cc5864c95992a1562793c6110c120bd2792c6d50d413b8e2ba86149d8f0ca48824ebd8c7a16020f0c53303c2154a754c5bd22712e962998e4694832e945204ea786063882124c249097212f45814ea5812a025c18e4dff813237fa74ec04f01052a5606280d10565058e0b18a948d8b1b1420f4e4581be391274dc5bd1baa50ac64e4e5180a2020a726c0db1f91392e55f90d49c8f16f42a94e45819a0aca71cc61103825102700c02f1c01386e5ba841b1709381602e85509bff0e0c01a4dfb80121d226e1c10302853576156826a9a9b0c149474c95876214c42a94c4b8b7a18645d3c3250fa92e7614a85dc85a718ac1694b99895a46f2559c4fd08e2058c18184fd1566139420f81631e852e5e306926d27dd2e5631e8b110c292dae2d98b6a972700ec03b4b838b760932108c21118ce49c47184b5b85ee2d5608c861496930f9c2008ca2967f2be488e4b11857a2c4255fc0cb019a1772108c211157d2c4615f8034961717742f34b09989612b46634aff8526082257ec61f2879205e30f881694eb163c53a49518a0a2aca0aec15d0309084610e821118f11df63be895095f732ac578cea9042e39ea573c4650a0e3e3a565c5031e2200d4097849a957f39949388c94956b140484f49499292399410d8c94956713f42714aab912e2a86425858f11252a667c092d6952b11c42724a8186124fea520c6211705252610c822318f124be25c8d5c8fab1404337433d867a43023bec9470972252233cc965097225c230ec457082116a64b584b912ed06be0d7896c8a7b12ec5534483897a258a1c9c62522850b0649084b912450aa69688b2d09762d4a124cb0109762c2a0d7c95f096e25e204dc501064a026c30d81af29320aa429e8249057645fc98c833b27e208ac701815f06de299c91982970982182c30e863d243e141433c892f0c8e1f243e387931e2e24ac295935909050926124853d14ce1304160861f072616a45678a810b261f422d4d33b12550e4e30f86470f921e4c548920115290b069da82c115fa2afc5a4839d056e076c2c992c305890b0629582c115d2290456842c18a564cec5558ab4849314f4280861b064a19bc23481651bfe08fc124818521ae141415a82c10586491409081311c2216a419687e7125e0b1c1c9872916921e5c2c98a988727516499d859315a10aa6280809b0c360c940d794990a7a0e4c15d917f26320cec9a5823f0456057c1b78297055208e4292801d0efa1244496867983b6519c3888246872706bc280809b0a4a14f426084c307260ad44ca895f154224b21c9c23f132a0e4c33c895f125a2a842fe82b70faa2b9a550c1db28b519e65608aff28e22d2a1c9cab315de51c45a041af8a0214941c982bb056a184c0d7809b0c36140419284c10cde513c33c8aa1295a13bca534aa19596164c3248f25152119e6192816523d637fc33c93bd283a508a54bc41125de3cda1c9ca670136513c0d784c1152e0e4a520c6230b264e0c90d4393847e4ed452086490f920e4c3d184ef15f62ac21c9c6490f921e4c2958d4d03b60e4c90d92011519290611f83250b2629045a48b3f09de4232520c23f148213bc5504a418b2a290256ec4ef0f792b2e54a84ef1542521c5494aa1a25e528254cc39d25312a5e54c81af01362d6c11f8a970c92))))) (q (q (q (ReplayFast.packedGroup 6 0x3440678097012a49ac42b86391c2921b68b380e882af034406985dd0056083ca34856102ad21ae191826690af18347a8484d8b06025c04a831f1eb24db2423ccdd0a8233a241fc4f909d103a63c380e8904351b445e4787818a006479b41ed812e02541a7936681d31e1c074883f01a2006404b802b012a0aec7a681ed10421584423886b1ab608246314847907e158400c802b03da03a42c580d10056082442381db18c5208600c802b012e025415d8f4d03da45fc06880c511a621b40ed820910ae0acc408cc6518c51e1e074883f0f0e20440abc0d101a61774068802b041e0264640809702ad1e1e068802b041e026404b8787102232040abc1571916157446e47878f0e20462b088208f0f00a406780d10056083c3c3815318791e1e068802b041e026464084450126304c04a8c4f012e31d4338806902161e1c643868118f6320c62d80eb02e63f323c3c095189e065404c8c8106f611140168019095a133428687871fe20f041ed83e1076631f23f2c0d10056083c06780290fca18cc46f8153118a15842ae8c3d191612b433d8c868fcb183406880cf012e025470a831e82af31d42d28c8a81d303440678097012a21340ab80e90c1a18f470a40e9982e30343f28157109a156c41f80d1019e031400c80970056025445686111c2a30747c8864f03d6314c7a682b301d230fc2568810987f02640448095199631646388c87193611140ca87f6983b026446788e3118a12b420d8cca915b055c068802b0b024f242c08157109a22b260bc157109a026404a84f909d2182c30786130b0222b6629946b0c9e236442d8597115930364268c968fcb1f94067802902991f9604c8c45012630342148c4682af21342ad883f0132024c0448097012a32b46fb91dd182e1f946db8157181a30fc6248c4504f2112c1bd8c47182b01a40758ff2981f3fc41e147e5992e026404b809509f213a4309831e82af37dc8ee8c170ab6024c0148097012a1f9460e8c59192609e4607874d1fba1b548c9815718e205bc0ba90391871303e04c8ccb06f61114016801907860f6c1f083b319791f9631a855b013200b400c8097089612b43f28c9104f2303c1e483c706ee0f6c65b8d5f0769303e04a809918aa025c648809318361d347ee86d52326055c636816f0fba420a3f2c55b012602543f2874d0daa305462b8c0f021639fa60ac097012a31440858c1498af156c3f28ff10896066c0348089012a09e47ea874f01d6315a60bc0991966024c60b8635005a0064a588d5f076a10b46574fd582162152656ccad1bef025404b9366995b32b46528300995b21344748097012a4d9c4428cad194a226a656c331193d329604b809518b921364268734991b025c04a832306353176190831a909b213490488e30132025c6468ca50ba216946564c15812e02546288c3f192621563f2905b1cfd03a604980e91bee3052074c0e901ce3172426c5d101a200ac7ea8582907f213441f885511c5325e06980cf0a31314e06880cf012e025416e8e1490ab026466088d928d651c4456839d196920fe04a8c530126306406880c50032025c01588551f2207ac6358c9704c237641348c5f065605cc41f81d9105d325e0498c19012e323c1208a95108e087c64b48558ab60344015820718fe0064a2d8097191e085442a8fe10d2d215604b8c8f01264b1460c484da8ca21542c5858928d6213242ac0d1003200aca308854a8e300b400c83b7083651b68f588cea8d700b400c8411277a103aa34ccc90abe31faa32c85701a200640159461841231fc10a945b83d631aaa2cc097191e02646608cc90b4a238c95788dca8a7195c2d984f70f45490688591ab0f3617c49205383a706442aa28c65f1c6f165471b544181f602a2a1ec2b902460b1aa19c61b286324d409488eea85f16dc611471b8c4a1c6c992542b8bf60b12a13c16526314f6e2dc93daa84714a46f3542181e242b2a0ec1db13154ff62ea85e2a7ef23dc0948962a7e718f417d535d8c5e4d726e8ce7b1ba20b3c761479d856e18bc0fa93cb0ad21e7439153f1814609aa9f6c4f51e7d4f9632b852b0d3943ce30d832b21e54f8e0eb92aca7c30a4492653dd871e13742124b5b85e60bdc0d38b5b02994f6e0ed8c229e130eec78453c985ca081a735c29105ba493271bc1d91845322671b8c8918e538de71b82170426390a71bce37043a39aa9dec3b709820eca9d4c06301de09bc061429da6d6087414e47d18c3e16e43e853a58c3613ec33751ef89f214040b64b8980962e227b9c05b09313c267b084611ee537a623291ee9a0b3c246f48d04a747140c24f53a18cce19940c24f0982ee3412680c17702e2340277ccebb0ac239b2748c0e500f13a3e1a3868691830e744604e8789ea1e8a6afc4c31ee935666ac8e8f1dee15947844d599ab23a1c2ae8e909ab315842af8ef89a97352c6754d139a26337a6a8c01f0101352e6af81731aa1344e6a581731ab1341668981711a0937a60ba8de8916f07640ea8a7e90c7218c0ed88b6a40b4814070536b807a4daa9ccc22300f54e5e01e8076a72b083410482e30c994e1627f9228a7030ca40c352b388a64aca818c45324a135266a48db5095a369a6eec40307da377214ed03105393f2e1398fcaa6f70ecc0188132a6d7087403a536589fe4d8e30d9228a6bf00e403b5357813a) (ReplayFast.packedGroup 6 0x148480f8bd1031e207407686190c364e5c35286ef036205bc9188dbb17ea15045fe47e3855a229443e82ad04761f8c0b786170c360c2409b8afb02ee2f72452c61706122ef244dc0530275181615382ad0c0a03b40728bdb201e2ee2302c87d0c0a057430d82ad047624bc44d88a517be2f043f1816f02ee3b945e548a5849e229430c861b00ba0eda302c605125f0ab412c889b8c2e4b6a302c2ad0c0a00fc44d8bc517760fd412788a500ee1aa43b28e19178e507c2138bc291370574156823b10fa185c96d861b0fc605bc0bb8ee508622f32302c6171135094630c8667055e16fc82b9059012647620aec15d021e199430386670c3604dc0c382511e9905760118029005e199430086070cce185c30282af054e0ab41848afb1756047c5e8892f01c205740d182f517e6081ca1982cf17d524be49782ad0c2e0c2430c8fa917ca00c400d861b17020ed45fa91d317f92eae30b82ad061218647d48be515f604545eb86190c362f749d08171246207644754b81925e01cc018801b0c32186c2df8b81076e103a5c0c4590bc12bee30b830917912bc6486812911d5296e3328524929303c4870492f80360abc156888491d311641ec48df9702165452d48dd89722cd246cc61706022eaa442cf37117921f6442887d07b6186430d83af1801221630b82ad061222141fd8bfc91a7113c7a44885855a221445ec61706122eaa452c033003e43f244dc30917b922161ed882e90fb0f6c43e83f307ea20bc5d9487d87b6186430d83af07b63014200882f175d21ce7f190d700220f02435c86b1c9e39ec1098caa90d721ac10d821518cd21ae718822118f1218e7a681a3062d216e4a48afa90770fbc0bf48119c72079a1b2cc8910760d94408483b9912087c110821518ed20d62db87a290670fa41ee8cbe905f03f40424825803a00cc1da481b82524c1479f48158b664f3a3fdc623125d1e9e307860b25cd168e23084b9090d025609493ec8043024c0148019012a168c27580210f4e1fec0c0878702711fee27b84ef10751e9e049809523d61e9c0c084f709e620d2010c5a30126025401084ef114a1e9c0c084f7106500862d18021005200642cc87fb103604ca3fdc093012a060427b882e8b4700a400c85a323d61fec0b7813310b6205420d882490b7026404980951ac2216c6f681771a151fee3fd881b864a43b23c3c4c10a49168e04980290032025409c81810ff60064014813910d6024c04a818110160084688885b1036209432b85a30f461f7c79f87bd0f921dbc15b8f6f266e21f4165878710c521ae00c80290272024c04a8181101620943fd885b1a2216f406980d10126025432b85a50b461f7c6ab8f3f0f7a1dbc2fe82b71ede0b2c0e794150ab217741ca848b03da21f242dc099012602546b08d5290af0e9c8ba8e10909b1ebc9a1482189fe13048a947b58126025c86147a7a3d600a400c81388e0f106c2d99237099d18a620083fb1b35008601080d3005a18a41e894b107b118a63148707119e13e47c0861321ea3a92383c707109a21cc31487a7012e0344067802d0052006426587b51ee243d486347b591c6195ca4181ed0b7a231444287b511b11e9e068802b012a4c6442b860d0c221e9a314c8210c51215e1908ea4904313cc27788208c531c1c2e885c311c623a42d98657118a18a442b8e97119d215e04c809509f2139c2829424909b1c1c47185b30cae026404a91db0b7e520c47487ff0b8621348f584f909ce22f4462850509e6518a426c0d1019e00b40148019012e3dc49c547ff8b7e17823d3c2070af91c1e01080d3005a0f62112c60d0c2215ea0bfc0390b423a440abc7a70d5103a61f7817e804303a40ab87ff044a18dc010864f0f0e025c04a870705ba4d9a112c22500420bfa383c0d1018a006401582b303ca0d92112c0cf01a2008404b809524120d64327860d063d008601080cf01a603140688f91240a006404b802b012a32941a08e150c1a193c1b3822503ca1ffc1b2c21b0446088471742258126006404b802b04c221ac0f5415781d2216c1108223043603440628019012e00ac04a8157044a4d9c3c382b303ca38bc16e8e3c844b03a442d821b0442055c06980d1019e00840628019005648141808af11c62376415981eb0e0e215c6464157812a4c646528341110a0cb447482b70c563fa2074c0e902ae08941b285bd109921b615d8ea4909b034c04b809526ce07b45ce85e28fcb15846644787812e02543c3436582ae03440628097012a0d94159878785763d323a2c1751a1d0d960ab8095263108960748019005650540f280e9282a073c0ab852f1d7a0d9414b878703e2025c04a91db0fca216c44d82250e021d141af832d26cd1f96a0a82571baa14bc75e863d0ab6026404980890052006404b80950c9e0b7416c918f279a43b409c880b185a302c6148c311866308461a819704f211141bd8c1486cb505443591de82af03a40ab80d301a2033c01080c5240a215c426415790da03a40ab80d1018a006404b802b012a0acc2de8ca506ca0c740f286110aa5055e4368787012e02543f28c8d06823d341b381570c1a193c46f47e581d217043c380d301a21c1c90186330fca17740ab94588e0f024c04b888511be216c31781f5056e3234191832d04d20b440e78706915b37ac6a5486b8126025c2e0886a90af)) (q (ReplayFast.packedGroup 6 0x33846738ce3038a069c0d18cd719b2353c66e803d04423fb46a9c2cd040d353e1a68faa996f01c401080e1233e09b4148828719c2337c67181bb196e07f437f873f2162352e2d28d25a5e633b2688c43b19de1004078845c991b03c482348d38356336c4698cf2989f3cdc6054c1d838a33840de8cdd005600946468577189e30746754c8d838a33840de8cdd006600ac01288e919d612b467990bd191a03fa687c1c519c206f466e80330056009413d8cf718a242f467984ad19d634162bb88e898a309ec67b826f19c6313c6464789a6763382284c45319e5094607e828504123cdc66b8cdb192e33d400f804f00a2211c9d58ce505ba339c6748cf519de0fcc07e8285010a09442048ceb087e0ddc62887510f121aaca0f842319e6132c256850884a333bc66d8cf5004201bc678840d0aee0f3440c8cf701c2148c22181a504a23362664c207005e053a65ec3db07f60f4c1c08ce8996f00842b0855f19d6410467b4cb385163384047828519c6019413687490dd2336c1ae81b2995f0a2c670808f050a338c1498cf700ca09b406f80db01ee110c35e86b50e7e1b542e685cf0b4a19c43398ced19e6146426584e119b2466c0ad4cad833601941678c9b0e9e3fd437c800f0401326e004800b24fd325e0c781911923335c1758ce6989f023c2bb8ceb00d233d407180cd0192032c0628c911816318c6778cdb19c610fc137823d043e313c7944c918aee33ac67a80e3007a0fbc110807919221a7a649c23d053d32466778c91087e110c675857719ed324666d8cef01c603243638fcf007a156c0478bb5192233ac1f48f5d0f9a305c00886a50dde324c05e827904f6339c67b856f0aea054c66b84ad028233cc1668ff71be5054e175815316ab045c5aa4c9380c63d243a48cd7031a064466c8ce705d64622648ccef019a00f467a8401182e156c0e786a70d521e943b28cf5044210042ce8e3f108e374c6784c8d99de324407180fd181633bc66d8c8d19be032c64b8ceb1926082264bc0fd181633bc07183e921be4e5a649c033019a0f62648c43d087e33b498f8cea991b023c0c78277042643a47a492a9059a11042218ce519ce33cc67b8c8986ce37ca643c4ad187931ee14b8c6701fd31de2208f2e98eb4e6467a4c71888633ba636c83f0a31319e07e84090bd219a42924c65804233d2631c06b01fa038262dd221064a441262cc19104e61d2262bc08f04f21d3a62ac3872329314e67282e119ad31461e1918d0ab6158467b8cdf00fa2bfa627c18f031a335c6fc8cd898930f74674805107b6020a623c3c3187f158467a4b81833a06645c08cd6987b054c66b4c2d888633da614c1bd19ba01f40e4c1c9038a33840e780cd01fa338c130823d1852101c67a8555108e087c50d4c2980660f42610c3d1019a020260ed0bd269d305e0788078982b03dc22e44db851e115420f84210066136c5d08238982708f483e4c0d85c23392602c2dd19c93006187830b1ccd2fde04792c697eb086467a4bf399ce1fa466d4bf181e6064c5e64be589c210825efc43f19dd2f760798cda97b70c4c67086970dfe1cfc2e685a5248633b25ebc19319b52f460c68cda979b157c10c8bc51797023c0468ce1178f0c4c66c4bc584e2019c7a78f29036a06ec11d938f19c12f0e66d80ff032242f46734bc18002002c7de46b3812210f43594bb99e7a33b23a5d05119ad1c861508cf48547475467042a1887e01a41f387210e960a8c10c821f19ca337c66e8fd719b6339c0c882a1231a003469242a18e421d2c151821f19ba339466d821919be3f5c673819101ee09d4150823b087e01a47f8874f011e2ee23a5c74b0432087c6728cdf19ba3f5c66d8bbb86ba339a3a5c55d07ce03dc21f8bbb0e960f0a5dec74b078d2eee07b83e7087e2eec3af845c97770ddc6748013000e09d407b8721053e08ec2ae83e71ff21be43c7807903fa16746058cdf0a7601448378cdd047a2ee67018ce08e430f9c07b843f21ba1c825d7c44d247633da5c0d18919b12bee0c5815094b733d410a906719b924be19580a3031123b64768cbb07d23bba476c3dd07c6333a46ccd051a9d218e1918862910b3ddc4b7481d924204a447646c9a34a366a355c68f1b5210b4677468f8862109c67645418066072472383b684a303d403283fd08ba1d7c3ae87611fca1d243778fd3065e3baa0aec617055a0c245ee854102ba186c1568251059a236499182ad0c2e09441668301179208ec3478bbd02ba1aac57d8bd08d5705dc020818f0d5d1a3e1568251059a150440e42518a820ab445e815d0c364c8c3558baf055a296c4978b810cce16fc128933b20122f445f28bc904d22fc40da806502061f6c022923d011e1b24204840b0d1e2fdc1bb8bf484a31aac156892f170201bc2a086010c0e0abc15385bf05ea221400e82090bc2174c1a68250975f013c5d74bab88b22eaa5d7c61920e12eae899857700660f62355c6ab1703057457dc665203e1482497c617061122960c784a702891f8e21f83e508b91aae3f18617055a0c24355487d803e0f4a355c54102ba1804303861b055a08ec17b88d9177a2f44355932317911f8e2a086010c0e0ab43f182f7103b3f0c46c47e38c2e0ab418445418c2e0ab418485408c0b007405445418cca149430d815d0fc65114156861717ba2bec3028665055e) (ReplayFast.packedGroup 6 0x33ac06e80c9114902ce0078cef0fae33ac06e83ff07ea3074678407d88123cf2007ccef001e1f5c675843d1a49003e677818b19b6003c67381a7034606ac66b919b19e601f467884a502862ef4368407d878a302c3eb8be119d5003e67781ad01660f1460581a100fa337c033818b04fa003c66b81a918ee33ca007c07d19be019c67781ad0342062c13e874f0df20b3c100800f1fbd068667781ad0fae33ac03e8cdf01ba024404680b719da33641c481a10346069466b8ce719e632b425283d1081233c21e2ccdb19de06b403e8cdf19ea086c1e28cf300f61aa45dec7651c311cde10d8cf4835b03d466d40b38ab61f5c67580b3181606b42038ce90fae33ac19bd31f0d5507e60df824f047106b63eb8ceb01ba0f5a059c55b0fae33ac67780dd016606b41e9916d070207ce8d28cec816701f466f827d03f207cc6738c29016506b62ad807d19be06b46788cf504361cdc0008336835b1f5c675807d19be062c2028cf519d2086c01f9047012206b23ebccef00fa337c033818b0fae335c0d381a10352339c66c8cf319b609f404680f5177a302c1f48c76977b353c67787d719ae068466c808d031601f466f806719b603d40d38ce704fa06a467983db18ed1f5e677843f00fa337c0c58cdb01ea1f5c2568cf3035606946738cd9233609f41678d608faf33bc66d80f5087e01f466f8067031603243eb8c0b1aae339c0d18cd9011a37cc5de874f1fe20f1c1ed8084977b37cc6778cdb087e03d403e8cdf04e2338c6fb83db177937de6778cdb087e03d43eb882f181537ce03e8c3f19bd355e6778cdb087e03d403e8cdf04fa30fc6564d4f81920212664c0ed19b530a67df807a983b374c674473780fa337c10d83c519e6100c03d869f1ff21b1c81e8ce7034e068c66b8cd9094a466c90d433780fa337c033818b1fb2023466c81a103460cda1e2c07d19be062c0d481ab19ae4aa467343378e96339a14ed0cd084906b698f8cec828b19a42f440b3834e068c14e8cd680fb01f406d8cc919c901f60d680b300fa33aa059c3c5028a335c03280db18520824128863d0ae2338c6728cf704ea336c07982cd0166062c5da82dd05b2339c30a835d0fd21c6439b9115066e33b43398cf309ba3d4a03ec3c5059a336c0a28cf719ae01f41288ce301e6355c469cc0519cd01f6064807c828b02cc0a280c9003a3cdc0d6ccdb19ae302c05980ed11a633dc0a281bd19ba00f403a869f0d8e06b40c581a3183a466c0a148d3981603b4059818b18e2234c6f98001000600f47ef8cdd04ea06b46a78ce29be702cc46980ed031637cc03a8009239d37ce03180b3031603b44698fed1fb2336414081a319cd2f8606e80c9081222965f08080878b032406d9268816702cc66b80c901b60f146058f37003a303410343c58166335c06d8ce51bda0b8486540b3914a0f1405948a58192036c103801d037a3cdc6f68c0a878b0f140648203027e33d41288ce3043e422c66e43c58192036c03e8208816733d460580db0442337467290cb05c20b74059414581b6082467a913319d6081c166855b031603241e288a518160fbc6f98cf30896303466b84ad1bb23d1c0a24df3835206ac059ccd70166336a452ccf51e6e3ed402793ab108e244a1e2d13319d6036c1048cf519e20fac10382cd0ab603246f98df719e606a466b8cdb0166129c4528f370da201443aa83c519d137de8998ceb0946243a6f9ccf1034e06ac66b8cf3094a243a6f6ccdd044233d26f5c4ff093d33261708cc89bb312b41e348d3859a032406d8207267606f46708cdd011e09ec6ec88d300fa302a6ecc2cd01b6081c00e80c91e6e06b26abc18b050211346ab84ad19e6069466c919b1ac302347ef4d57a1ae3f9c0478693801a33841e4855b23a906b667a80b3981603b406d80b319ee06b46b0822119ba432c8e68d57059a156c67583ef0d2633cc0d28cd91fa61b447a287550d4a01dc00387cd19dd35860d680b319ee302c0768ce70316037406d8063176a35841668fab19ba00f49768207267601d42ad85750aee33847fc864d19d6315c889844b19da4f746794d61816633dc60580ed031603746b08cdd007a3fb403a8cd90d3e06943638cf3028a12b42528ceb19e215dc6e9931f1b6f33a4676842719dd35860598cf7181603b46ab8ceb07de1a4c03d8cf30d3e06946adc6c7053b3f4c66c41ad981603b4673818b01b6338c139835d044606b416690931fd506b66058ce706ba09cc07690cb19ba0a7411d823d19c2071411c40b3981603b4673818b01b602cc0d68cd9034a33cc3398d6119c6088c6ad87e9059a1c748658ff926d633726b0cc0b01da06b466c81a519e6113c059818b01b603540678063176a35841108cdd19ca06f48658693239a0b3417182d919d615c430a811d18aa33a481591d11bf61a7a6b0ccf3089e35841668fab19ba36a67a48d9ba676023c6704d6199ce33cc339844f0b8603b40c58feb0f163e9c2ad8689239a21747a48cdc9ab703b41ae822320360cda6abc0db0aee4702349c0ed095a112c3eb8cee835b02cc0c58c0b011a06b4675855d089a0fbc3498d57044206f466e41ad827e05540d6808d016603746058bb51ab600cc0de8cdd07b208842bc8f490c9a11249ee8cec9ab702cc6058c711aaf042c046818b01b61ada059c0db181602cc13d828104ea))) (q (q (ReplayFast.packedGroup 6 0x33cc2668cec85df02dc05d8cd70336019417791c30f1600c42248cf715f6156c7a98ced0b4a173236dc2cd04150bbe018843b05de11262bb83d885df33dc22488d285bf02ec66b819b011e019405b86d90186065c66f843b00620f642bb825f98e233da0cbc6db0e7a1c2c36b86f903760b3c71d81fb0536422205dc03104be33dc0cb8d570176097c67b829319be0b7c1478ce10036032c1448ce30dfa3ecc16682ee8dfb085c62742df8176097c67b829319be019c08a8cd90512338c5ee82df01be023405b810100621bdc37c86d51bee1d3a0cbc0bb04be33dc1498cdf051e33840dd828919c62f7414a8ce701be045466c8119022e02dc5da855b0ada33ac67a8219032e1bf40fe425f8176097c6718115050e0a0c08b831e95f700c41ec425f84be337c67282e105dd097e5fa825e8e9b1c84677429d80f60f6c1e8425f98e2019c5ee82df0176045466c808d016e3ff438f8fb917e6037c065828d19c206ec12f829d19d50b7e08a8bd119b10a760078cb719e902ee66d8afb19ee31c408a8cd9031a1d3467680290046003c16f80e101c602ec66f8067011a02dc080803101861b6414e4d6199da156c98f4c6d899610923a6cafb19ee38bc0148023001e0b7c07080e30e9a339c05d8cdf022a336405b844918da33ac2b28e3c98db31b43388afb19ee00a4011800f05be038407180bb19be019c08a8cd9016e00c41ec855b17a24402636cafb19ee112420a80290046003c16f80e101c602ec66f811519b2046405b81011ac231b46794afb95f60b7c3a68ce70232045c0188bb5173a156c2b68ceb1cfe107c6764e7f9c5e00a4011800f05be0384071874d19ce02ec66f811519b202dc2228e3d97a2023437a82cd20593586033808d1ac12bee0148023001e0b7c07080e30e9a339c05d8cdf00ce045466c808d016e0404018868119e6066420f8ced088e2bea717c02905be02ec70accdf1bf736dc67a4d6183322bee06186d91cfd0b7e6a7874d19ce358467282df15f535866b084531ac9358608a8cd9011a02dc21d80bb19be019c06186d91ac233dc3a78ff1019a040400d8ced1cfe33cc22b8ceb19de15941bd90490786302c1ed80809ac3040422d84551ac233ca0cbc197016e04040188bf71bef056c22284cb1be710946764db7801e086410d8ce318c6302a6b0ce7f19d9355e4748cea9a9f06b46774c0d8abe33d23a6c115065a045c017874d063d234e7a98cec8e9b498411c40bb981a02ea2bcc5710af21852177c00f02a10bae0178208828f00c468240bb805e081a05bc0b704da00bc10380b7017633dc14088d2827f0bac0a340bb816e09b4080802f0176116422d845519de33ac6798ced0e9a083c1668d25027e335c256909d05d73d1c922413f805e02dc136874d041e2ed408a811905de0bac6739139027d34961f48c4918151d3605d845919d61154676837b08b633cc67780b701820404018801b004600a45da855b19ea0f9c1e1874d0daa4fbc73f8855023a3362688cf5b19ad02ee014826d004602dc018801b005e2ed49f780bb041221562b78ee2817700c4014802300364fbc05b826d020200bc007811908e2047466b842519b233b405d855b0aee33ac6238855211e33ca623d2611c060c7a05dc20f0bba0d3c9319366816f09b40118029005e003c66f827104ee338c67080b720ae08e205bccdf04fe33dc22a8ced08b233ac1bd845b19e6008c677827719c209c4671827d19ce030405d80b7020200c400d802927de0c4c1858cd91cfe1b5c7f88e6719ba06dc348803d181631246234cad829a335a632c19318ed1bfe2af827f043607f437f87651a2130f6017800f187a110c0d6855b0066019460e8c6519be0714670808f04f63ff43c585cd0b4a4bc46764c65983a06b40da802b001e09fc632808f012233846768283037e114466e8c631816084c0fe8fd10d3e40d2632c27f00ca110c0d681b5001e1d3c7fe86f90f1608041678ce519ce0a1c35645cf86b219c42e74c1d831e336a09fc27919c100260cd8ff900ca06b462b8ce10d3e3f3c09f800900221d2413e827319be338c60e8c0b23aa156c2bb87cd19d530760e2825126750a8e0cd8065035a001c632869f1ff23f3c36381410012004460e8cf7175633ac21f87cd18ae156c1514c65835a30a603b840119e9001e0cd8065035a00040038003007a050466e86d11fca47343aa855b0f9a33ac2bb8cf7183b110c140874e97c3003c0a64bc3842e48025ddcceb1776157467a4bbb99d60ddc21f83db108f0f0c7f8875f1c311e3e6748ceb06ee10fc034809907b606b400784530f1e33dc66d840f00d603f4631905320b20a1c66f8ce119ce15940c88c0f18ad1e3e229800f051215ce631840e89bb06b426e87e319d513761ed83371c3233ca19bc38907b612d45da8413182a110c67b923b1ea60cdc26e8cdd11d215cc0e1934a866f01c414b8cf500420cdc5e18bba866f33d410f8021039e0f6c038840719d2211c19b8ce718f642f219bc7e90e3a1e3c2ce855b066d2eee14b8c0b01fe087485e8bbb1f092ef622c800f051231946314bb984e203cc0db81fd1f722ef46798441249202445dc4bbd9e7a49640f948a581da01da3ebc08f047a3ca21e2d0d7078106868548389070236da0c5c00f04da09d46318ce2816720bc671400f8166302c00783db0fae) (ReplayFast.packedGroup 6 0x33ac25680b702023f8a0adc0bb19ae06740028ceb095a02dc0808bdd19b63f8c0478ce1016a33640028ceb0176335c080831319ce0b3c84e90792219051e22a816b084902d60028ceb0176335c03280b7011a065405a8cdf099a338c1778bdd0ab6051c67984ad08961af43aa8dd907920f6c00983771e9e33a410b8e511815051e26682ef016a02ec0aa8f7b000a33ac0a3844519da2ebc2c0414785d633dc0a38ce70d0200a42668ce3032e008c0078bdd0672038405d8cd7032a023403280b702021ad436a815b099641b20a3c4cd19c602d466f80bb19ae0b3c0a344cd85d633dc05a8cdf0176335c0ca808d000a33ac05b81011a9e33bc21f8ce517323f7c67982cd059e3224673433985d633dc05d8cd7032a02340028ceb00ca02dc21d845508b61af46768cf319de1d5426642ef85d633dc05d8cd7032a02340028ceb00ca02dc6718bdd06721af43aa82ef08aa116c6768cf319de13361bd84ad1a4a0f02177c00519d602ec66b800f05d633dc671819705de02d466f82cf19ce137467984ad0052008c0708bdd032a02dc046806506721af43c68031157e19c428684cb099a37ca26ec0290046494c07043398176335c05a8cdf05de0b3c6738ce3032e0bac67b800519d6008c014800f0876112c070925319e50bbe0028ceb17be338c0a38ce717ba0bac67b80bb19ae0654046800519d602dc080802300523fd42568cf324a642f20a3cbdd05de051a0cbcbdd05d633dc05a8cdf0176335c0ca800519d602dc080803101be0a541478ce719c20b3c0cb8df7028d0bae0028ceb09ba0bac05a8cdf0176335c1438ce7059e353c19c42eb9a9e001467582eb09bb1d3467142eb8176335c05a8cdf067233941678ce7000a33ac2268195016e02340328ffd0f160bac2b2800f0d590ce60028ceb089a02ec66b8195016e02340808fde85d70014675844d0176335c0ca808d016e04041668d4f1fbd02d601780b505d62f746dc8ce285d702d4177802f05d60a441428ce719c61b6c0a342eb816a0baa177c00517be33aa05ac02f016a0a4416fcc05040d0a76340906c828f02ec66b808d00ca43ec66d40b599ce00146758bdf017600140aa80b50526353c2b78cd7032a02346758065016e0404018801b004600a4017800f176a3ff4061873d1e8a15e484e8cf308b60ce4338851908e22e5410340b59ef608942bd860f023d001605d8cd7183a0a7466f814718161cdc05d8cd7000a0b3c67380b705de156c05a82df19c633bc0d68bf719c20c4c66c808d1e9e06dc6008cdc85bf02dc5ee80b505de156c0a38c0b042e2fdc67080bb19ae00141678ce7178a02345e3429d800a0b3401790092676081c6718ce105222f7416f8ce6828f0bbc2ad8005059a02ec66b802f19b6063c14e814719cd0a7614e80bb19ae336c0c780b505de008c014800f079a319c6778cf501c206b414a8287052233dc6718bcd19bd0a76018801b1841097e06683d0816b097c05a8ce684bf02fc177855b000a0b3405d8cd7005e051e1678cdf040e32bc67740b5816a302c21d80230052003c0a380e1052a097a0a3cc67034233bc2208cf2816b02d421d8005059a00a4017800f028e032c67a82230436338c8298cde828f081c39b8cde816b051c05a843b00620a720a3c0730876001416680bb19ae1a7c7e88cef0886110467b8cf3028e337c67a82cf043613746738ce5191203fa26ec2ef0ab6001405d8cd70046003c167869719ce467c67042ef80620f6405d8cd7016e040421d845708a233cc6768cef033a02440d68fe319de06b405d8cd700ca10ec22b8cf3033a02dc2288ced01221d2434f8031094a0f546788405081233a48568c0a800b02ec66b80b7020200c4002843b08ae11446798ced19de067404881ad1fea129467882ef07aa10148d142ef800a115c67980bb19ae10ec0ce8cef035a02dc2288ced0122019435e8765019a006c1e680811816050681f8cf4800b00c41e883db02823d1435284dd1816001466f82ef19c62f7463a41478886051c67b42ef805e0bbc14286fa800b137460581411e8a1a943678fb907b602dc39c800519c602d417744dd82821b443b284070812336c6778ce919e21a3c26e8ce305de2ef4616400587b602dc39b800500f11ce610b8bc3000b00140fd41418176335c60e80bb19ae04040a047098aee179a177c0bb19ae04041778289050a0a1c1418cf719be339c6708cf50abe3bb47dc86cf21f11b363668eec85df02ec66b80b70202008c014800f01c2318c0718cef1816336c0c781411fbe3d1400086a518510b7e04780bb19ae02dc080802f03360b7c67182ef19be0a142e38fdf0df731c467b85770411171e1428579805e354a177c0bb19ae066c0478065016e0b3c177843b08ae11640618cf319ee1cec82242ef8176335c16781bb05be338c0cd808f00ca02dc018802905de1c2439c874f04660ce42e38cf705122ef4605844999ea36dc7e042df8176335c0cd806500620b7c66f82cf0df610ec22b8459238633cc4698cf685bf0b7c66c811d023602ec66b819b00ca00bc5da85790892037c21d845708b2083c8e18cf319ee0b34469c73d208911265da82df19b2046c08e857915f50bbe37c90911dd90b7e08080bb19ae066c16f815b099611241778cdf059e00c437dc3d90ab63bb437d873b221a336a224c45708a2)) (q (ReplayFast.packedGroup 6 0x3cdc047806719d601a467a80e301fa338c677826f047a087c21f8f2880cf01f40598cf700ce116463383d680fb33d40598cf7177a338c677802100d600142ad857719be09c410c807d0e3a1be40fe81b5036e3374027815a80fb0a8c67080b319ee2ef46718cf50aee337c10c82710ab6019c6778bdd19b6068414f8cd7047631ec1778cdd177201f467842ef809e4062151c0b319ee2ef46718cf50aee337c10c82710ab6019c5ee86970df21c746098cdd009e319c0414067816633dc5de8ce308b233d40108cdb00d6003c070826d05260a3c14a8cdf19c2339c10c81bb00ce156c0fe81c98df21c743f4406799b602cc67b829519ce06441478ce1011e2ef46718cf50526337c10c806704da2f7467787e90e321d2421e8ced071223a2059ccf5004201ac00280b30abe157466f8ceb19de072466e804f037a056e0ad8034839333d4059855d19d6157c66f855b0546032c0e48208854733d4059855b0aba33ac6778443035a157c66f91d519c209ec010800f05460f6c2038ce908ba1a3c3b184510e3e414c671821f19250a8e040918b10f902ce0598cee831709d43a740b385de33ac67a82a119c620bc0598cf105de33ac67a82a119c6336c2058ce9177633cc3c7868e816702cc40f82ef19d633d41f381ad089a01a401087e30ebe1d947f883c3078e0dec25184a719da33cc66b82a308a6062c35e40b385de33ac67a82a119c603f41f381ad089a170c010800f0b06414c059833719d2102c67887e30ebe3fc41e183c706f6128c2848cec866f0bbc67585c30b0602cc67a8021001e0a8467180fd20a6336c5dd8cf308a61a3a059ccf5054202ca177c5c305de115c24b42ef99ea0084035800505de0cdc6718219043e337c66e804f037a00d41c0838d26950cde1778cf50042003c07e905314b6337a177ccf50042003c1778cdf2656338c07e905285df33d4010818b19b60ce4679819306ee339c1778ce317ba0cdc3f44377889e33d40108cdb001e2fc4671828718c50ce667a80210316336c19c80bf032206346738bdb19b10ce667a80210316336c1778ce317ba0cdc3f48ce718e22f3219bc06719ea008403580050e3a1c6437c911503fa496c67681b519ba0e24027803485df33d4010818b00d6003c07e905919c21a5c37b8fdd0376352c11941a199b600143f48ce71f6e339205cc271087e0f9c2b08c150ebe3fc437c90b480fb01f466d818f04e2019c67a8bdd004201ac1fe8c7719e6068463384070172110c21e8cf719da42f419b8ce726a21d8a05cc27100ce3cba03ec27119ea024405c800b19da0e24228807d19e20ff460a875f0df242440fe407d812201f4676428d887e063c1f284a7051a0034439428d87ca0a3216fc4550512318a151ccdb032606346798c5b19b10a360c784a707890a2e21f83dd20950a0e21f8c49182909466758cdf04e206b421d872119ee116c6798d2517ae30fc88b423199ee116c6798069035a10ec0de81c519ba338413787d703fe2e02100cce317ba11642288cf719da08240de81c519ba338410f823083ff06740cf8c9083df437c03c419588ae0f640adc381071207ca0a3cfb119de047667282cd05c20b7466b82a319cd02ee10b8bdd1ff201ea05bccd703361d2a05accc9181501960028be080270a1416f40058062001467580b519b2004c21d844b088a065467940139a9e02ec66b8c1d023a337c0028ceb028e339c0098287051a0a546718ce119ee023c0dd856517ea4992009c2ef0176335c08e8cdf00263394166814719ce0014675815b19e6019405b800f0d7a1cfc61f81ef17ea338c64483670b9e33da0f7c11d19be02d466c80b717ee065a009c00519d6047466f815b002633ca0a3c00519d602ec66b811d19be056c67982cf002707bc0098cf7028e116c61f80b7023a337c0148dfb0de9004e08e8cdf000a33ac05d8cd700ca02dc2b282ef0e9e1bd47f886f917ea08046718013036e0f0c66e8cef07d2419c60541ef82b633cc05a8cd90062037c0f78091032b065467641ef83de338c065811d19be02ec66b8065016e006c3a786f903fe33dc1478ce10dfa3eca0ffc00519d602dc2b28bf503fd07be08e8cdf000a33ac05d8cd700ca02dc144828319ee33842b2808f03de3bb208ec11d0516338404780b7050a338c5ee80bb19ae01941488ce703361d243748cdb06ba066c0d9411d99de353c05a8cd9023a046c05d8cd7016e04040178bb50672302c66d818f04a233dc42a8147041e0b347ef4251800a33ac05d802f040e33d412882a119c50ce605d8cd71a9e02dc080802f05de1adc0cd8ce7005e0b7a177c15b19e602d466c8031012233b4175c453032b1384212415b805e056c66f81950522354c0ca80bb19ae06740028ceb095a02d466c80b70202353c7fa808f032f0c4c670419599ce001467581010176335c0ca909d0da21d547f2815b19be06742568065016e353c7fa8c570d2506560ad8cdf0b8e338c5ee82cd0176335c0ce802f1966081a0adc0bb19ae0654167815b19cd06560028ceb032a33dc2b280bb19ae067425680b70202353c64d8ff482b7056c671800519d6065467b8565032e141400782cd19ca0d9c1ac9335060d065e0028ceb0176335c0808283050e338467382cf0d9a42720cac195028f02d466c80310122051c67641959a9e02ec66b819d000a) (q (ReplayFast.packedGroup 6 0x2c6798cdf19ca32246738dfb2551003e00280bf00ca335c00180e3019a032c062800d18160b34007844919bd003e677800b97be33ac220844319e633dc2bb8194800b002c0078cdf000a013e602800d18163eb46f6400f809e00160058bcb00ca335c0018cdb031e33bc07180cd001a302c03187491fb21a7c01f807b000a003c674404f8006033406580c51bf5003e1f48cf11ba633aa005c06519ae000c071800d1816339c0cd800b001e337a005c06519ae0034605800b19c6336c0278fab19ba36a405ac00d18163eac6f6400b809e0034605800b043a085c05d8cdd037a337a005c00301c60034605806519ae339c0cd800b2552337a005c04f001a302c005803d19ba06f400180cb040d002e0328cd719ce066c0068c0b00c6000c0718fd9009e339c0328cd70006032c04780010016338405a8cdd037e02ec05b869f1fa204fc8658cde827f0b3c0fd40bb8006032c0068c0b042e081c66f40b78006038c0068075181502d6027806519ae339c0068c0b043a02d466f82cf109102d66cd804f809e337c6778003001a03fc006811d1815013e0328cd719ce066c00180e3001a302c007c737255100161ff807a8007000c0328c1d19ad000e67780b7027e33ac027800319be09c40068c0b042e2f740028ce9007e0fd48238bc101223582002c0b519c2025c05b813f19d601c4027800319be09c40068c0b042e2f74031800f070200143a7809119da1144070828f19ee02ec2ad8bc1028f0f6c79e40bb8006337c606881e800b04fc67580bb07a202ec05b813f19d60034605804f0006337c10b8bdd08a233b404883d50ab600145e28ce6816b33bc05b813f19d6013c0018cdf04e20034605821717ba018c04781bb17ee470c3a7855b0e163fe405a8ce9070202ec8b6925519da33dc2d2823281770034605804f0006337c1ed80ba816b00fc1fa8c16800b02dc027800319be09c40068c0b042e2f74002800f016a1bd205bccef028e33cc027800319be09c45ee800d1816085c03280b719ce04fc6758071088610f467b8ced013242f20a3c44119dd04fe677804f0006337c138800d1816085c5ee83e9087e30fc34640b5859e32b2001c00305264ca4027400399de01bc0278297001a302c0078cf50042088c20080e1016a080467582a119ee08c422d8455041e33cc67682cd03fe314c256813f248a000c3aa86a900f902d667a804f052e02d43848cea816b156c21d800d1816100402782a119ee115467690491fe21d7c60a404f99c6013c67a40b3a6763eac134407d87d2305a033c213036e00f460b81df0de61a9a027c00d1816013c2ad8147009e0084007855f0ac233dc675828904c9013e0068c0b009e01bc77a8cde809f00840068c0b000a003c5da804f0436088466f8cdd19ca414c7d581bd05c610ec16c8cc918aa33a4033910319d5019e67484510d55013e0278cf700420034605800f00ce02cc66f858300fa41640708ce1016a0a1c047869719ce1be47e8869f00f6003460583fb080633a4678925918e240f467940b380ce013c67b8021001e414c0a98ceb044a33bc0068c0b07de00840028bb5035a02cc66e8fab037a18f462a8ce9051600fc3aa86a9182d054e21d8005079e33bc0a980371e86080c61e4153801a302c6778401035a07ba033c00d1816019c0a3c14719bd02e632682088167003460583ef007a10ec002800f222601e4676869f08a63f3c67983c71bb2314c6434067809e33dc0068c0b001e09fc03e905919c202d434b8fd10d3e02cc675844d00cd02ce0068c0b197a003403d8c0a80fb09fc0068c0b0876353c0338ceb08ae11446778cf319da100435986ff0332067c0dd8cd9032e339a033c3ef0d19013e010800d1816003c1448cef01c206b421d845908aa116c6758ced19e6412404887531fe23ee40278067222600f466e91cd19be40f434b8ce719c20c2c189830f1ccd019e0068c0b0436088466f91cd19b9013e0108cef001a302c22a8ced08b233ac82487550d52116c6798401035a013c66f857500ee00346058005176a000c01f803d19d233747d581bd18aa0b341748d10809f0034605821b00f50036007806b19ea00840598cf700fa00340278ce30512174c070404f99de003403e855b00ce33ac0598cf719ea0084035800f087e0f9c0d0829301c211541418ced0ebe0dec607400d80fa02cc67b8cf5004201ac0028bb5019603f46718cef0172337c2ba800d043e3374672804f219606f416c803510aa31541c781f2801b01f40598cf70172337c2ba856f19ea03f46718cef00ce33ac1f3843f19b6003c5da800d19ae30543b1871f0fd2054c673400d8172337c67a80fd19c633bc0338ceb07ce10fc071807d0ab601a466d806b000a063c60a875f0ec61d747f8871f07860a2c1e387e9001a0dec6748ce70e9233b40288d0f1bfd02e60338ceb19ea33bc07e8ce3019a032c0108db7017101f60338ceb19ea008403e8cdf0392032c06680fd1b6e338c05c8cee8393019c6758cf500fa337c2b080b319ee008466d806b001e0684671828905be33bc0708ced087e0f9c22d837b108e33ca0d0ccdf00ce33d4010806b001e08640d080e104a233ba0d0ccf50432019c6758561016633dc66d828f052a338467381c90d2d056e0288f3680fb02cc67b8cdb05264bb48ea8aff2382325c670801d19ba) (ReplayFast.packedGroup 6 0xbc443a8bc50e951f862e18bc710ea2a848f6874b0fc22272550c55b15421d2a5e3c74b178601bc5e2d05d1095225e037806d1ba11d2e443874b112d2f0e18488870e9701ac263874a8f0f13fc3c34bc1862a1852384c70919a2460477e42258c221834309858128860892384ce8d0e12331a5ded1d521292eee97e82c70bee17f495a4bb98b862a62113c58b044d2ed628184a0975f14cc0de8552973b198c2f04b9989f213fc2394081818a020212fc381080e097a5c0c3c502520b22507c08b0122342a4f9ca0f13fa141c4f9471d8c461c725b9c4c109fe1282238c61508df11c4237803496131a1428c44438886117257dcb0919a901e603c86db0076000a574c4f5025236920e2c1c5063d2ace22a841e823f05ac238811e94b7025c6864a49811a40522a4c52903b21522520c34114630c8418b49e79e263c6496b49d9a03e0bea476c65522c1234e0c9819d1b8121f627b84f313a521ce27b89d890933b849368e7a908f13cc4f34833926a250425c89368fc700ec07680748e9f023c137874e8faf4bf416347c381da039468a474d8b821d340f0921683fb16e414d81d703f91e7e30686110af91e3e335941504ae17a23c6c5890a5223022a4c58b0a911e261cf85fe8eab024c130474d8e9a154209dc031003e04ea3a9c7530b2a16645824753946228da3a6d13d03c615623a5c0710822221a39fc12912c91cf64b6812912011cee78b91b08e73184405c473784fa09e47314733861202e2390d23b09c50b268f182c88297045c0a542e58c2218342be82e50d091c76312861f15d11a4e0c686928723189c1c841f3857e07ca38cc18d1e490a3607a828c8e1703d43f1470987ce20ca37fc4ef1bd11bf604793a88df703bc9cc46bb805e1aea37cc3291f11026e29d809a8def13d48984217842e46ea26ec4ff09b90876301821c8deb024c82a46f381ca4d7a0c1c2ad03051b6e01c8e908dab128c92e46b58c821ad2359c5bf0d651b4627d913a86a30d4483542ab80d60aaa367c65919311b362d894568d7b16dca2446bb80362aca35cc3271f1d1ade2dc91968d6b187c52046b3864e35720d7c38d035d1ab627e931a8d2f01647c5469381ce436202dc133026e016c826468f80ae0e0c1d94673833e19cc35d468d8b7a174c1e68e88832f065c47683ed07ca0f7c65c4197832e1a341fc83f119851a3677383ff1969065e0cb8ee88c9b4a5c768421d8c12184410e420d852208322edca530b2a2d8a2e7c5bf21e50b4639982d08b8f08248e685330aa515e615891668aeb174482145698b7e0ab414f8d5c8acb18d4957926b193a0a4c865450d8826425c2084509a04a4d8480944dd8986126a266c7930a4e1512241c63b27620aec1a792ce889314a49ae443b8c324a2221ac5890a5216dc7a088c087b3186c8bc43cf89e6365a1b8c5170a2a3db43408370832f065c77d43c98a224cd21e2c12922e50e4629685c50ad10e3e04e84f71e4209321c6c38d0976120a1c6c953097225521bbce011dc90ce602d84951ebe04e219bc6371abd02e617a82f7052202e2185c4c31e690bbe312900685d3076415e42e38f3e4d7215ec7c30cc21e5c39682bc85bf16e40ed87930e4a0af6a15854685470c940c442a19eda002a14fc1e703d616fc80e428b83561a04280828b08b60a560b28518851f063c0d8428b864a061a141c611057e0af490b929084ff18e428a85db0d0509de87883d084e3063c8144265a39609941cd8a4284cb0e848e5425191fa04a44b4423d89ea46da119d3411f76011a118c7bd0be6151210fc6b9173a0c5a027c327009d087687883d4842729242ca8b42840316ec2db8aac83ff115492841c983b2072416541fda8be151a0fdc391084507e63c987252446151a0f9d31922fe0cec08a91d505f507be2df9308836f4e24311862116e206dc8468b6e836f188c0db8e370b622dca0efc32b030907268fb8548838b49cc18b41bb8b7e17a20dbc62314ad06b698e852d228d0686194836c832f23b41fa8cc4832b37e417a418b89de16cc20d84351bd105f6234861f22ba127c25a83952705054e2dd9312828316ec04e84f7262904fe122907f058904763079290818311947cc40bd8e4e4eb205dc5c3224902de295935480cb12e403240b5865a2bf2032c461074213cc242404f8b7e4e92009c6110c120bca007c10f02f90036079818a80170ca41b7400981ea439a003c1bd239a079ca1f8dd4800b015c6ff4003800e0b3405a8cdf00ca335c002800300123eac66e8c510f110026006800a800f019466b800d1816001400180e3000e338c1378273001e33846738ceb19ea0fbc9cc83131ab61a7a003c0b519be00140328cd70006001c673800919c2314466e81bd002500260038ce7016a337c027806519ae0034605800301c607141898cd91fda00dc01e8cdd049e0792003c00319de02d466f804f00ca335c0068c0b000a030405e80e30502001c67b80750d3e002495140b5801a302c00180e3016a337481a86a90eca001467780c1028102d6002827119c609dc6708003019607e2027c003019a032c0628e15000a0034605804f19ce09cc6718cef023a02d2007c00504e6339c1378ce104ea33dc1388cdf180a3c72002c00d000a002e07f8002800b003c00280bf00ca335c00180e3019a032c062800d181631c46778cf70882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aac30982b525c2126a555c61b0c7a2154234906d0a321f6c5554bf38c7a4f045f98ebc8c0718f413b82050af6180c5f9c46b070245da5f8c4ff0c1e14d45e683b322ed2f8615d9095032b06546234bdd8b0615f422b90c491bb2f2c5ee859511b92f7651f84b91479180e5ee83d084ef160c3cf857d0c0609dc06f8bdd819a4da25e8c641035e13245e84213842616645ee4bdf82ba39325eec59314dd2f6e33485e097af514c05f89de8bb716cc2ed4bd1875e19041848ecb04ca16542cc8958979b3dcc24d4bcb8b32164c25e8a4e978f1a5c24f4bc592f612e44b74bc38ba60f342c14b039626164c581453f8c46447429f8d96975b487422d9042972b16ec1c7402f85760d3c97c82fb0a2e37e40a6831f005e498a5aac4b912cd2cce27a924a965f13d427689f6965b37e417d4b2b8caa195c5cf42c988c204a41648486965313dc4e249b589ee26d24ebc4f709de275a593c2b7276d2c961969032962313fc28f48dd91ba2ca20f4c1e916612b760949294959700f41384aab857606a40d28c4705f52a8696682fa83d707ac5208a898c66357a53ec5bf07b1296e1a290329483257c4ac85b71c6e242a1c9c52b072527562db85bb151d274e1ca812127a122be28b8686914f0e545da489da6fe4782358c39527724d520f5c1eb06420d0465286b12306225e28b83c906dd224e09488f287930ac41e446b183d63f241a087350d620c14381c0710c764c6490e81f30a2e05b21e4c74b109229f21cbc60d148101c6288807083d70f2425a922b03d62ca459785b7072d1b36311900687931c0c30b81eb16521d9c0f58a3d0c2e2ca4596852b0d9a144427c83c9244e4be45d085c316562b1c544858b0f391b360f58b2913a62cb451e81d9160218cc8108b270842106c3668a8903ce027414d8d1f1c8202b607d80ac8d9b07ac59485b7064616fca418b2b147a0764446858b0d9a1e44a2e85fd0ef22b1c9d98f1e8e0707ac5948b2f0e061f2c3e481b90b6e1e8c05f887d0b0a2c9a381cf13261a2b1c8938b2a844f075c812829b0f361c0c113488d8b164c0200bc01714b511c600b84708d2f005c34b474d802e1d321b8c01706e10a0e00b82829113005c70b42a1802e0a82002c0170009221e00b928490f3005c5ca4875802e44f2433c0171d1d212e00b8ec0854b005c1524347802e0d1a424c01720d10cf600b833c904f005c565480d802e2c42403c0172929201600b93ee9007005c9fa47fd802e485a3fac017233d1f8600b90568fb7005c85e474b802e3db22bfc0171e75038600b80e0806b005c01a44db802e3c421e7c5bf290507ae3f0874b0fb604dc4ac83af0b6e04a427a83a10fea0d3c97c87350a224fe426d81eb1b3211842bf83cf09151fd609484f50c6606e484d84b522bd1f863a587db11e507ae59e81eb16890f3e8a783ce8fb7185c4ac93470ecf0ee404d474b8d6213cc4af88f302523e6c4aa44cf8b72133a358c5010992149234cc51125f115fe82f8a4689b72cdc0f58b32899f076c57444b383724472237c1d90a520adc9a292a6872f38dc51e4237802e408496941eb883613bc1d08463245612d4257876d0ece1ebc3bc89d12876133a0f4c4b9167106e632b895c826b14149bc405b82d6016a06ccac913aa469c59240d58a221a0a04fc3410e6901c69ef86010c160d043448321233237bc27c84db09c501be00b857f228a08dc237406b808609040dc809f0d6238ea030cb550299005e00b87fc804f17ac2fa8698804b16dc05f402386520dca00bc80500c207bc00b802500e219a406a851b004607ac0f2806101b201bc0358e47282a21ac3048f9306ce1a1a011c07109fe14041cb8017004e0edc01281e9004604d491788671ad635bc218800280e30184038806f00d6009c00b802503ca07ac06a886b081e0da48b293bc89630ee405543cf8b164aaa1b1c34505f507ae0358071081e0354013801722ce4ef20cdc4fb22a904e66af84c30c163aaa030c80500c2131c06a412b864a49f2092c32d238d03be21f83c081af1704879406186120182063c5b3200d02fe32c8adc80db16dca114061900a01843c3880680c3201406381eb01ae0494095812907b601bc0368139096a209c40686231b3a11843e9874700c214140cd80ef017e45c46e440bf80ee1a9437787f500e201b425880bf089606c46e683cf06c103be07680ef06c512c603b86a51ff21bbc81e836106ff064c0d8419b80e201b40358c41095a328a030c4b51b3a1f4c3a387c70ee6188c3fa806f00d612c4259806106c20d7c0c780f303621bb43748ff91fca01dc3ed8bad18f24ce49aa837f237d01863fa806f00da01ac030832d03360f3c1788c7910060cbc7068e7501da10fc7e3413987b6209c09c880c879f01bc036832d059e0bc4401413980da01ac31184b91b3a373c65487d30e8e04e40c7835981da434a09cc06f00da01ac1b18361052e0cb470e40d788ea031c011801701ae0d644068139097236321acc0c7104d035e25a882709e64b2a06ac07100d61042063c13d0ca6035c06a920906b207ac904807100de031c43c88af0662225c32786351df2229a0f5c8870fc2224c424926f113a1d2c00b802503d6450c6ea8889111a0e541e74849978601bc035886b10951f862ad874b0c822aac5e187e100e201bc42447e180da2f0c03787e1065a) (ReplayFast.packedGroup 6 0x5242e081e103c62db4032880d006a136c30a87fd0a9e0d8c0868dea80cb14bc0108b6d0aa24f0410180648293004c03083552246018402f85bd023218ec7008e390bae2c941a781c48027017c08c81491c8e01842de8b7906aa18ec320834f03e6004a247c6190a9e123a2ebc4fb0a3a153c5e345738c1e144439080d488e713cc2778a9a85e3475417842a5854a0c9c1b7405580aa01640c443578a5e49ac1c093c0850724242c7894e8233018402f85bd0bc2175c010863b0c321ccc2b9854f17560a0c1d1861502320d5c13b8e01200211ca08cc6190c76153c01082830c2a0d5484686870d1a046480f468da3820bea2b9c06100be16f42f085d706aa0084846863b0c32190494886110a66512c3fe88d90d1a27641ab85730bd12766009929091b3017c03087330b7a178446c8a330d022762519c6410992148a4ecc06100be423494883550c82004a46cd08d0b7a18ec30c8345243a0e140e187fd11b22e748198fa291b318444ec90331c011cce030864100be18ec010908d06aa391c2de85330ffa1844a0d868d0026178434085e906ae038407e80fb0c1e186490f8733061237e409b886b11b223aa346c3550c7615e41a2921d01c206a417d40138612004a1d2d22d04a229c480543638c760d8c399435586aa17649274065874a01922bec6550cae2e8a1e5c4f71345069e51d8a33166a28d205cc6090c22183c30c80b9021a053406d81a700250bc6104828504c50526297863d00424eac1d683a527860f2a032c52f075a0f2a030c05f0b7a01847c9805f0b7a2fc403280210e9a006c2f482af0c8207bc18485e10062018454b84b51ff6171c0f085c308b61484336857115fa0cb493882f080c3017c2de8bf10bd2019415781ef00421d342f085c30506215c30c86410d1a09dc1848149065a06ac1dc8523096a2bf403045719236163c4c943ab9362163c504406580be16f45f885e11ff617a4010828300ca0acc55f85bd0eb218f4a0a83ab074638040f28baf24d6463c2028b990a490196032805f0b7a0d0e7fd912322fd019602f8bf10b7a01942a9857d0c1207ca179c4f917e901962bc85bd0bc217a401082830c3218f4a0a868d0ae20d0c003926b27e60bcc03290e297e3017c5d58bf116aa16f427f8bf30042078426d8b6d101a463a5f8c05f175616f42f084ff17e21b2c2de8f9297eb144c2904bf380360eb45bc8bc796da186401085510c1e18245e34bf18b7a2db431e8dd5282a14bc9684bd185b643ba231c46309092eae5aa805f0b7a0e1430c852f25ea2e7254bcbab152d2bfe22c8a968ffb082457f939c8afb16f40108559174a1ff2009c5330412004a246c5b316b9047e257848d1ec2048408f92eb13d5118e2fe846308c22e044f542058c7a1754102857c866b44fc89787c9066a503a5d5c8e90bc12e762de92912176154a247c48f0c292e6ea0f8d6496f300842ac8553075a21d25aacb550b1e16644ad4b559216163448a4b378c764ebc701802e89db2d3c2768b6e966b195c3fd4b258c760d5c4574b1f96aa25ca589d2131712104a588c969097225d2555c5b308364c82538c65726b528fe2e1924e80bf017c51f88de94c313e43374a3f80be1bd251bc4b514cd240e58f858f146d1bd62c385951229180e30186f491bf244c2c789868f3f29642c78b788deb29bc2c78b9a8c07161c2ca8a708af719042c388de8adf2a2c59b8a3f28f22cd202fc05f263245fc19d82bb0c7a07bc2b7457180421d2c9fe80e08adf380c5964569a24a170c5928afc8a6f4ac41b64169a63245fc0b58e03263205a491942f5864e15a20a4c63d05e60bd41028149207514d648d85951319147630d84690c2909de01087e10375017e13b878700bd0f2e30d84db10f10d3633585e286970d2c1a680e085ef198c2f44065879615b408c8b9880bf09dc02f85d10baa174c2e1863d0c820c2417b8203175615bc03285050a3a12d440b8021057606540d587db053a14d437a828b00c114d60dd85e90472198c335861509be0c7228ec41125de3cdc836830389f21492032c02100be174c2ea921f05ee15bc1018641061217442e1863d05760654032834d0cd219b433284f901c217a430a82af1e2a4e42032c32d00ca14720cac2bb03290bde15d86410612017c2ea85d30ba2170c31e802105e60bdc6fc81a721ca053401881190a6a0a7427c83028a6b0cb42918065896a2bf403242e5946a165458940658c0626346ce85950f9229543b4806480bf09dc2f085bf0bce3914726866921ea18f43208021061214dc10286f518c6149429084b50a0a017c2bd840f0a6a41d491f814d220a3c9c19687e7069e01864bd896f1666240a02fc2770bc219a45ce85bf0bce393429b82050a42149425a80211c8a318c37a820303ce43d431e83cb0ae2101403082b505ca203402f812127ae47fc311860396fa165453040619c9a018432083090c2a0bd41a78e451c9a146426f93908a6f17842df8641061243d431e879f0afa0bdc29b8df9272109de3208603061209dc15d85d1042612d42e18afd065a18f417982f50ba2084c25a85c315fa0cb46fc8c4684ef0aec3018aab0c7a09dc2f085bf21ea380c28284b5275e0c5c8de821295574e6c5e8460397a22fc43018aab0ba2084a555cbd117e22fcc30185d30b862c4428284ff004219c494f87eb0e4a)) (q (ReplayFast.packedGroup 6 0x16541c9c4f309ee27821bbcf130fa61d1c4f3932b09a50d8e227867282a7004c4ce859513950256a3e8a9d0b6a2d8a032c05f00ca450c8468dd5282a0e5490981cf06ee025400981f309d6054a19ac4b50a4907ce27984f7138d02de27983ca812b004c04a80b703e6503ca3d8a9e83e707cc4e18d97137107ce15b91a702520e3c25c92fd0b662a9a05bca8514f229ec25c81f2812b025419a93ad26721cb47b78363097202dc23e89f086c7503c5698660866b004c19a89c7139e272432b8362866b02dca078adb0cae0cd204ac013012a4c943968f6f072602dc4d6847d8cae16d43de4393a81e294c32b8660812b267405b8a2480cb019404a83930b2a13dc4de439389ee266a04ac4eb012a16541c98525096a15ba1c9c013013f13dc4e54095812a027c0a0c4f71351027e04f862509d619740ed839308fa0f2a04fc4f71359025600984f713390196a2780650282027c04a8595137a2adc5439453056e1cc43a087c91ffe0cb41988735157102560a086251336286c50e93e5056e195c20c80951e7e12d42a5409f80ca027c2ca8926813f120425a8065028218944cd8a1b013e28743de87d9056e14ac7b782c7012a1a542a5c121142a4574a498a18890301942408141802629fc2ca8a1080cb190400980650602079c02f8141096a2c4c2a58599275a07543968be70cc11666489801300ca1904180805f028212d4589854b03ce4e7c0ed8be68a97079c00985990b2a22dc2a589ca8b33267451581db0a97027468d414183ce44ac39681410c4a447432b8be703b64d320a0c013028102f6009912f223a18942cc8a2e80cb01942a5809f0179152e04f939f122514fe15b812907421f5a240d1a1013f027c2b940658a7e004c03281418b32241a032c6570f7a1e547b78013096a12042b480650b2a22dc4e58141058a0b2c11585fd056a04848ae832115d60c740aa881480cb195c4ce8a2b03b614ac0a082c50a960b2c11582b5072a0484190831d062e127482680648903195c00984810b2a22dc57489ca890312045154599802622dc9f345738caa195c96e8b2a8ad3004ca408ad68a7f004c57a8595145912ce27b8a0088c7188c3128ae4887316ec2d98aba82331da43d181190cae2d9202fc05f16a910663238417a8a61f22199c4f906650e3e27a812923c90cce3048572845b073ca0941278b82049a030c6411a99017e02f8061029316fc093c32307b1017e0a4806100be50540e78dd5072a42346258463024e13fc0a9c525096a4ce2093c01307d606e45678a7710ee21ec56189c515a22ca4a29861f0cc210e40a98141071e1fac39680f70832105c2d2822d0cee0b2ca1e833318ae049c348446380be01842de936487d716ec2d98a92866b0e3c14b916680bf118c25a8a6700be05244ea81b9066a21cc1f543358292017c2ca833509ee2682231c01302922754231809b159a3c4c3e581eb1686187c9c680bf024249ec59d44638292275423186250966191c3e488730b2a2684a298a46896718942594463802607ac0dc8ad1165244821f5c727066a16549d68a8e866b06e4521939f1425017e0098149159a165402f42918a220c44343414980c2186c0a484ff174103a60748e99109e32d2124cb49194e0fbc768414980c205242de8dd5282a0a442f085d30baa4f6489185bd16da004c6ea94150bc24efc2e183ad072a1904010908d189616645cb8301066a12ec1fe83eb17f2092219ac1cf072a166400986411c020c0429f8655102e2bf4282832d0da2071406480871692092428389108523018427f81490b7a4d8a124ca170872269210cc4ef13ed078e01086392042174439a83490e96179a0a4c59303c50466132940a81b304dc00140b7813a04a4001406180c2004c8469415039e052405b824901b22c045988ac7147a046415b8219214d03662cc80d88493004c19a8291227e16643e48725023102de0308149282a073c84685bd002602dc25e84b90bc209245648bb91671086610c87230e5e3d9205bc061016e50540e78dd5072a4234625861900261c7432387c90ed22e8427584f908c514fe99c8a2e866b4ce456f4291a6722892109c21304cb17d42424213a8163d8450b85b514b907ce0f985fd066907ce626913e829307cc05b4119a64a2b1a06cc4bb149502de74d806080cb068c78a406180ca520c33181eb1796164c2cc801300c2293c3128735244e18e42e88bdd0522141452c8265249a13cc78487a680cb2374009871d029216fc05b806516862b342b48b050c8e1f4c3a3811880cb084c0a480b701b2156c030859900c903662b48212816f16542c98a3d042605242eb80130b26165451185bf0e3a191c3e4872501b202dc4f385c3077205742f140b78b2606e45818b0708c202da06cc593002606e406c887d0a7d175e0a481f3a51e004c80b4149802605240f98acd151e290c2b7c1d526710196032875289b72cac5718a7f15ae2bd41b1c5b50ff507ce0a481e38b32244a0a4c5930b2a16dc04d80130e3a06e451e856f134213d4a0b411993ce170c98884d280cb44fc3e38f170f76279c22783310fa61d1c39787c90e4a214c99282d31a5640341af818f26e901860098a2b0b322b3202fc0131446164c51540138232018402f8013074e16f484685e128222db4474944c80270464030863b00be186432080210026) (ReplayFast.packedGroup 6 0x19243e487d30e1e1d1c0c4891d0b6a0a6c809910f03a223bc0bc81d50499074600a801d120e062448e81d1189624ea0c4c01d002a19243e4818928a623ba0c4c015120e00740c48061127507462da9476831314ac2d881d9186d05261e58a8280cf48f43b88188802b08940a4801d00ce005431286430f9e1e843e48725264a073ca0a8459275a247ca2989bf137214b415940158b7a189432187c70e5e1f3c3d087c90e4a195c15b932523ea073c02294150902074423d82510a5a07d49a282d50ad604241be84ab00291206392847b11d6469c486447b8c3211e627f913688b3514c4754443a53a251a159c1f5077e15aa00ac80f0029019e11281490b7a1904183801d10ae17a476d8ffb026e363c40580671c8a0acc36280fb05873b5c12cc4291a5d019e76d85bd0bd2019c12b82590e9a4594697803109f210a42118ed6844b312c0a44067a82a08ec03381e10415019e29d83db1dba50447278e7b1f6a32ac0338eda8293189400e86430f921c9411282c31e36189432187c90e4a052449393ad12250b0e1618225003a189432187c90e4a47d409086570b66447493d84628587089400e86250c861f2439282b70b9e0b0c9e589268587244c112c01d0586007431286430f921e4c95681d9044a2432161c44309d60b0a221c01d0b62195c88742258b623c4c3e386570c4a0adc112911c885b11ec95c441983d62cc2207d04d127101be905806e81ef03dc22142778c1a09da1e5c0310d750b9e0468a0e82970b9c0a543ab89ea206a1d2c0631fb106b62e281ac86a3036c1a8419983321e12142c2850b8d0dde0798c588013064c004437189de1c1a19acb1113210b9627986bc858719243e487250f26195c29586b122150a4625d897685072dec0608b8c804f00748878027280909de309829109c9089629591ab08f21a520f4c1e9097612f45ab421989ee13bc4fd42078f7a401c3ca85ed0c4618942a28ae283c713dc4f641a789ee280a0b3c4f71409054e27b8218823f13cc0d3411989ee13cc4f240d58a0a1bfa05ac2b7071d02ce27b88fa80bf0e9ca08401d803a0c8c53e805e80c318641dc405f803a017c2df806102ba2e9a030c1bb0039017e00e805f0192033413b405f80c2037400e85bf0042017c25a857f0a45017e02f801d004202d43a6801b0026018405980dd0b7e506c0f785e10afe170c22c8f3702a2103c1ca8521002613ac2b88283227e279c3e482c3126a1da408f40b5802600742df805f00c2506c05981ef0ae60f2c30180d5016a12d40dd85e1052e116420683950232365c2b485db1e5902d600e85bf00be0184a0d80130166180c0f780d5003a16fc2f085c313ce054a059c0df0b7e174c5e185e721ea081c30280b280c3007402f802100c2089405a874d06a6059a05ac013003a16fc030948303c604640dd815d074a191c3e491370ed213ac27c80b5066a16dc2ed92310b45018600e85bf00be0084030874d058606ec7c983712829018600e85bf0026190403085350376178414b815d226e170c27c82e50efa4eec41942e5a27e2bf43e487c71e2e0b94198815285cb267c17293c528a62c6a1b8c7e1049e218a030c01300c200720b3c3230062006c4258803046a059c07041538ad24bac0a943479aca139a112c5bf00421f8442485e28427181c11240bd8b0e25ca00ec0bd003904662bd879e816b196432b94550b0e2e4200ec3770b7a18645d3805f016a0ddc2de85e90426506c00e83710a1a12d47fd9001056603ec74f8118842702d41bb85bd28360d1a08cc013003a078c32387c9016a0ddc2de941b0c821b1418082130b1e10e488e811917f610b45df42138426195c5df89ad013a2872116cd131a021d146f242138c8e44741d587c9281e4ce43b4822d04250eae5128a11145a289c32b85b522590dde05a801d06ee16141d5841908c713cc2778b58883300741bb80b50756161400981e328aa2c7c8d643ab8b0e2c4404d4335a23a17bc3128621066a500a1bbd44f003a0ddc1d2c6f5163d0dde1e583a486e300842f48ffb1c9a318a1a3c0130c820c1401083470cd60dcc2ef874b0a2e125a1a3c0210bd217841588371068e14da1b5c681112d0cd697b8af283c7188423140b5803a02d40f185bd0bc23e4c22d921e817b1e1c02f40b580be078c2de8857003a02d423e85e11f26116c1d58523096a02f205ac01d03c6004c8b385bd0bc23e4c22d85c30c820c147258523096a148433680b506d9078e00e86f511bd069e27b89e281ab240c2c38595147102f69ea801315f22cfc20c8a750af901962d989ac803b017c3c38065017a13ac00e908d0c72174439a832d03c603542f38b0d052e0d7c2928743096a026c3e58d9d09d9007605e8065002600742de9415039e178453384b5034e4ce41b5401d817a13ac19a801c86d713cc56f41a78b862c3c40b401d8a6a004c02f8065017a079c3208305003a197c89f87c90e4a026c26d8377034e4eb45434113860a0daa05ec065002619040108501017a423431c94830ba21cd491381e30a2e09fc06a85af0cc619ac2f38307050e14941598c63096a026c07d81e728aa4414971811327c221ac8d08a2a817b01946258065146e15cc05e401d8042008c26983cd17864024681801d0901134e0d082b1067902f6a2780bc89031504207447d89ee13cc4f443cb816e))) (q (q (ReplayFast.packedGroup 6 0x7ce322827b200d060e3078738823b060c15680650b7a391c2f08f6b22fd02e62aa80b90239060e032832106760dba038c4f704490196032807106520052063c3051c9d01c62de86190fa9019633f801d282a0194a01807103e62b6c32b80c680e3060c03884b5049a00520c1c0710cfe0e32038c01500e2060c11586b31c460c9c00e94150cfe0194a0186430f921eac3928ba50b7a18648fa900b0b66082c528852d14c216ac20d8a4c84170ab410586410d1901c600e94150cfe0194a0186430f921c9400a83c509ee01c21e2c639134501c600e8643281e1f2c0384065878a12e425e84b500ca00541268ac8878b19fc03281f3282a2e941058015003a19041e282ad0d66388c1e4868d13390f2609483c8878b19fc03281f3282a0074a0983c48793479c9648642878b0f143e486430be218841c789cc878b1c943b483c5090a2674a1689b2849b50542de85e91c8e15e47fd85e10c122bfc2ee8341194a0f22032d415174a082c00a824d003a189432287c90e4a0adc94a812900ca4eb421682ad0d66388c1b2442d8b662702126c2b70c4a505433f801d049a046408f842d2529093600a824d003a189432187c90e4a469c3b48e47282207bc1ca84af1ec24af4348833313e9093600a801d09720934a0a85bd1c8e07bc2f085270b8626944f7879d13710f2645783c8849b0074312824c8d2b04a495b40718f7a50140388ad28d2326ec9d689a68d1b0c14108467f89fe0054339c5bd0c3248a2326c66d04d5191e27b84368c7326dc9d689c68c3b075438d426584ca1e8a302caa124c1180e8ea94288b8f48643e38f170c3e4af42e38119023e501c27145f58c3e195480385df8b6e16ec50d45db8836260a2ebc9af013a287a2eac2472916500211bc5bf0cfe1a0411b42078b7e081a0e9c39903a501b61d0806c8a1b18742864541877e15022e9c8ad07de30422e3d1290c8609ee08c84f30f921f2c13d407d807a01f22ccc5b70b3111fe23f89588b4b12cc8c381a68b472afc2f245998b762ae22bec4ff22ee2f34817423981b608e42be458f968e106c5a0457d862e068c18e40df81be083a2bdd1af0bc115de79885e88acf254c1d089588aaf037c97245418a52159c8bd85468843007c019809908e21082168c62b0cee0b443f644e58cb245021f1c3e31cb5100e2ab84e487ff02745c143fd82e601aa1fbc3ff0a82100c1fb83fd197115ce35586c91b310ffe2a083ff07f20fc466843ff997e0ffc77843b580620ed22a0c5410ae60fcc1fa8cd28ae7333c1fd8f0a8a97152c63c45719f3e2b022b7c4ff1e9515ae63f83df18f9157e2b5855f0ac23b522b5ce710aba39f22b4cedb1d9a10c469744e989d231fc2ae8c8a8aaf155c64183f91d05155e1ff83f118f9152e73883e91ce915067798eef080232ea29bd009233a0dba29ac577235d13b64a0893f123a250c2da91fa89d3157c3f244e5990a3a141fa8e9289b7321474283e31d15134e1279418895731ac63783dd18d106ce07681b281d303a438444a19e063bdc2d28ea08493092425044818c9a12049528ca6894332ac76d83e91da5125e85791af2669122e32b852b0f11120694583dd194111ee4eb847b09de13dc4ff89eb24f227e223fc4bb12e511ee27781b688b32cbc5ac84f113c1103e5a784f513d900962348025070613a21bed191111221e21bcc65f263a4d6420a895085df13cc56b42318c8a1f243e5879304610b562fc848a8583025c0498268856714b42e2935c84f716cc5eb42778b7e47f2126c2b715b908be20d81d2840f1ed43f093f101c1074e8ad89d1223609ec117411d8cda19ac2ab406184ee1852022c6570a5615149e38694804b11a47534015808a24fc0228015052225742d48625003a19143e487250f9612d48fa812122ba20844c080251311011600a8641008a20cc0308045002a12d449b84bb023a24ca030c0451276005425a801d126e188c03088ef0b62195c8d59007072a13c42074061808a005449b8623127616c432b84b5003a46ac03084ef072a103a0e8d15d209a04841ca924080c3081c95b839502422ed2022c625003a19143e48725008a018432b80150c820b042da82ef03a211fc8fa41d1808a005400e80610c820b0431286450f921c949d6890c808b01140308625002a007432287c90f961c940e884b51f3a16d48fa812122ba074c25d80bf12e1074e05f8956808b018400a801d0c4a19143e487250f9612d4a27804523ea02fc090915d12f904761d3811d22ed01860308015003a074c31286450f921c9415b871b23ea073c02292310b82514c47a8c9d08ee4ae447e40458c4a19143e4872523ea1c6c3e3872f056e4aeca29804483a7189400e86450f921e4c27f84b5056e4a5409084a1072a442c0e9882128a6089647b84bb11e5074ea2988fa80c3007400a85cf0c4a19143e4872523ea05bc15b93250f8e1cbc95d804500c2195c4b3847f0b660bba022c0450c8a1f243d586570a56456c8d581d30f7e04241bc9099008d07469be8820802b005449f8015003a189432187c90e4a245c0e893ad1255074600a891703a223fc00e86250c861f243928225234e25aa112c3230c36005448b801d0c4a190c3e48725031226242e0917883a30cac00e86250c861f243928189131218642e087d4831307649924015803a195c00a8931120e) (ReplayFast.packedGroup 6 0x3742ee4097812e1d52177c3d108ae487a117c0332535008e320822f055a008c09a422f8a7608960f380b284334e1c61141f3a2fa1cec3c841538c4a2c9c0304135803a01840e7942e80c3018405980270c820de400981f30726054c27b869913da280c502862320061f1c78b813526b23e0c259832d0c7a0c245f041f386f2089400981f30d9a0862112c061004e2cac34c94548433004c0f992bd00c2009c5be8b7b0cae1f6480387a90bda0e420f9c5b30b5e01840138b7b289e280c59981dd86460f645b141a189f22e820cdc50702d5048e09482cb0a864522038c1d704950186091837900e20d3c0cd84ef0c7616dc0098061036e493c10c822f0c8a170c295842b223d066e09183790b6e004c013864104620e541ce8a4105de04845b9412386f201c40f98379002616dc9ed8e3700e219c411883950742068450a82bb069e498431d8013164a1a640b6924f044a18140188d05265901c61bc82bb0b6e004c09184f709de01c40cd81dd045f08640db91aa83bb20ac009838d0026283450390030c7a1f24266851c83370de400993db09de13dc1ca839d0336186c2758ba0833726ec83189b482470eb41bc80130b6e4af49ed8c2305de08c40ee8121072a0e640cd93b5200e1f6431187a913ea231c5c38b77024608ba1d6c379002616dc95e8e3704620e8452a43918bde18ec34c81b708364cbc795438da60e46aa030c61b08d20ccc030437981660052118c2310bda17ac6f3436389ee16dc29f434d8576147219dc4f309ee23d219ac96707362562193c39d0acd0c6615b86551e7d0bbe95b85eb0bee4a52164c1db013a3482153c49b179a4dec24c41a18a760682152c58b0891009627d80248543195c555427b818a0a92135c28106c505f627d817c835b03d4632416989ea0b22089c627035902ce059816923e2044c1a28bad164a0a82089c0b302d2190408991f106520dac90f4113a3e2044c1a48329243e14540fcc305100d065627f89d282271a2428a85170e960d3408941698c8205a405941838a5a05ae232837082d30c841a087350e060c141b64161896a229a0a0c3a1261d049e2798834816702cc32080c7a51e0c14060c33b2065008e18280228167009c05980c70182166400993db1c6e2882060c0c70166009c09380130282513c19480130fa2400c3e4879301821e1c5098a91143903063e890030f921e4ca2881d903f215340908395073a066c5b98deb151a2a2c30980c082831f442db816b251a266a093c0c70166004c013816b024d031e013898d0166009c063863d028218f4009861f0caa513c803816902a505068bf931902c25232063c0b3004e249c0a080c700260b34013944f20061f1c78b87c90f561c943e5861f0caa401c0c18a6b017e298c536846906f1060e281832902de0d6c0ea93cb0596382c08381211d8e06145c48df918e640446e34141804e02cc493801320061f1c78b87c90f561c9430f86550b76401c0a093cb056a0c842d240c78026009c06385bb257a509c23140c78c3e19541c985bb200d02ce00e80c7004e060c3208305032a02ca134d1f72531049e2ef865520061f2409387d1142a099627987a2824f293c27985f4818f190409381d9018d049e093802715ee187455c41a187420e7420c412784ca19040938305032b299c0d084b504d1049e0ca80270fa213fc30d812684d30cb458787e6832b009c0ca4265804e06543e890030f921c942dd92bd275a0bba0cac16b124d060e51093db14dd02ce2ef90030f9202cc16f890482d716dc71b4127a93202ce05992bc823b529470c40b9a462076c40e4071a8a202da032c3252725009ea0a802680bf0aec5968318804f312c032811d004e19041aa863b069e00bc1848194804f02e4013805f04ca0074013805f0172186409380712579049e27f85bb0b662e8429e83ea8173009c2de811d00ca19041ec80b9024e009c27f861917424f5400e86b50c861f3c3d0805f02d64ed4134900682d7009c1d684ff23d605ac43a8e4681730c2405c4127804e049c032811d003a009c02f8e470c12186432084ff04d64afc6fc818284d71ad432187c70ee61f3c3d0826b04d24af2135c3eb087216cc2dd8aa715ce2ac2134c47b043105ae0b5802483070c240c1426592f612ec4b0424d8c760c8c1a78bbd275d082e10587c90c8617aca04420b8ed209920f9c6991d3d009e30c8065004e07cc5d28355041218ec15d8323069e4ec497c8ba109b218120f9c0270b82019400e861903e62b4c35a864505760c8c5d08a6109d609ac10541f383e612e4a0880270b820c8c12682af1b7609a41538297174a0bc430c8a6100ca1ad408e801d0c82191410587d30e8e09ec1af832d24c64b3456a427b8b662c520f9c0270646504400e80650d6a190c3e48619004e17045308225276a3a7c3b4839503e60aec135c48d16d603045a88b4d15562d4a126c26b0b4636ea0f9c4af1ec20f244f54027803a190401384b5066a16a431086570b660c0c0f9402780ca007412680270cba13ac08c811f1d3e192434c87c90f9e1f1c23e87ab0f423c5c15d85c507224c7433a87c103e21054282832d0b8e139c3058b2c804f00741268065257a443c01386570d32265a126c5b30b7624aa112c64904f6009e013910f0cb2195c950940484174ed40f9861f0c4211f4504869516cd)) (q (ReplayFast.packedGroup 6 0x40398e0d24b239c42ff80fb1cca018c0618dc9031e39d421f80e3021a3fe43a78e6302020c3c736410d80e6003a080c0731c1a496473885ff01f6399473a843f00c60ddc34f800e8187000408b901e80fb000406282431c620174402403d884e39ca007cc790bbe1bcc1188d2301f6216a000c1591cde030c73b810118f2043c6918e0d1cea03ec732806300fa177c07180c9018a2fac12f8e71087e0bac73e827501ee0a344a4875d1b92000401d803d06ee1d240a88d731c6239b40c6810d05da37d41c3869709be003a175ce7504be39c421f810f1a46030c73b810118f2383407d8e6500fa177c17588a50002107c73683030539107e03183770b8d0bae73a825f1ce210fc0618e77020231e435487651c7d097e0ac8e6f020231e40878d231c1a39d407d8e6500fa177c1c090b30ab639ec42d86fb0d4e1aa438f87a50eca1fa42ce859f01ee39b400980231cfa1a045624159818604040878d231cea0e5420f84271ce6104c79e410f9c1a040463c803900fa177c73a88a50d4a1bbc2f7410b821e35ca080ce7501f2348c10b810104be39c2080c0f91a4638340618e7700fa39d41c48e6f085239cc1c1903105d6132c6fa8173031a10840ac81010216407c6e444218dba1d94385438981f2073469140c39cea108469180c3042f10c473740c38c3a383407e8e650842348c73a82171ce201f407180cd00a2102c2148e7307060bac1d88df5092a06346b980c3071239f230ec42100fa38342ffcd2318f239d410f86ed0bdf10c473785dd8d2610a46fa92b31ce510862ef80f901f631e473285ff1cea085c738843f0bbe038c86f441f81f231e473880fb1cca39d421f85df1cf6442435487651829085e03e85df1cea49647378e7b042e348c07c80fb18f2216c73291090d4e109c3d28e73263e156c00e859e842f01f492c8e6f039b10c473a407d9cf2085c738807d039a348a1c4c431071107360e68e75085210c473983899cde0e0c559421f8bbe087a0e6ce7d039a399407e861d18f109be70c875f043f3fe437941cd811601a473a84410bbe038c13a80f70eba1d24524819d0ba901f610b8e711cf2073473c8e730122383407d8e6500d239d42ef807d0b46398a03ec0fb01f239d4065821f00fa0956129912280fb31e4108807d1c61087e3548765043d073673a84410bbe038c0e6845c843f177c73a844101c611720e6ce0d01f231e473a85df01c61d7c7f8800901f6399407c8c791cea03345f5827304ea09bc7368e7d1cc6107c0e6923b06ea108412a87cd0cfa156c10f42179cf217bc10b8e73071218e469180fb0bb918e673c85ef042e39cc1c4861d18f203f42eece6504ea177230ece750882177c07190df0bbe1bca10bce75088217c43af8ff9042e399407d84291a45085e2ef8e750c3a348c2138e6f042e097c63c4217842e1b6a30ec5df01f231e42ffc6fb1cf517c62ef8e750852348c07d8c151cc917be73a8e79088217bc69180f901f639942f88c791c1a39d42ef80e30013018c3af875d1ff2002400080768be3177c60a8e748bdf38340458e751cf217bc00485f10beb10a473945f180c631e479e84090a4517be2ef8e7501c61a7c21884291cde39cc79e840726be31e22efce75019a0f6c2ef8e7707e20f9473790a31ce1177e73a80cd0bbe39ec1f98dd31cdd17b60bb8fc51b85177e73a8e7107ce39ea087c16f02e637d408787048bbb2acc73e45d59bea37e46e445c78eba38fa27dcbcf0cdd0c7619282bb02ca04ac18e832d045613ea2e0c635099116963fa801716110b563b782d48b4709bc0d645998b761ef22c2c6551e5915e60768fc6889b224c4a942c385863b6a0bac03b1291030e0ba8105011a01a4226827501861b6463681588acf023c867428b8fb6024c145455584563c8a2a6c6611e1e401a091c7690e4a3a1c27a812289330aec301805e8927004c3e84491803a4af2242c01d237111ae1a7868481030064040425b8206096a22ac2ff0c6e0c2220ac24912bd0e6664f8e6d04363b0a167ccfb059e348a18fc5bd0bc248ec22a93d925210a4e408831e838718540e1811b110d08c6076807a84270a4c9ca885505b2084a101cf750c662c2a0becd271539058600e81318b9e14eca27813104060e6432b816109de4e1c0be8585269105861188161221d0e6671b8484840714eca278c2282630c9409781310a86186c10184930731080e2a1853b0c82124410180b30b9e079a101c503093211ac098861b0612105410190ed104d124687681310a861244097861b06fa0ad425a81211f2e19221ccc86d0731150e01180148a830074907453fa4aa17821d5c3a107550a8627782a08a7b076c868453983d22d2a01fc03f00ee50840768e1289f70a6c2ea43b580360ed224ed061093908e611c816d2721139e1438f7c89b30f5c1ea80cd1aa1133685791af0d050afe15f853887fb03b41fe44b3a83a24b220ac60b0829112e738844b1cf112be7268e450a31126e2de828486e314b41b8448d8c7a4b62126d127049912160ed8a1c88f724345c088ea88930e84486443983b60764482442da48e108a20cc13107524e8a1f5c1db07d51056307861316b501b6279806c87d716242a043c5896e0f121ecc3af01d10f16230862d0bfd0eb672a8e5707d212aa1ccc2bb06f90e461df8e5c871b181c3ea437981b6) (q (ReplayFast.packedGroup 6 0x1f6c736819118ae398c00b8039834a42046fa4009800a39cc92c800f1cdd00160218d731c1a001401f8d22800b38340028e6f1cea03d4004845108a639c473c803907ba064c0d8816f1c4601ea004c0091cea383402080431ae6011c03e8e711ea63cf492184cb081237d438c8c7880fb0024020804300fa31e47118b890a36077c270943880fb39d40028e6f28421a94377843f00d2002470680f50132010c6b98001009a0384136807d17ca37d203ec08d031a05c42bc40099c1a39d407a80051cde39e40c98039036205bc7118c7907ea002201cc0051cde1bb47fc942118f200e40204047800a39bc1ed83dd1e7a39c2002c0431ae600140868d22800b0e0c0218d730002015c054816f008e31e401d807d07b639d407880770d421b0400283b708ea04b408181050ba9001600090f703c200149ec8057000202a42298163274d01f602b8001015243dc1c183b101ae1a3a023c057000201fc020c043021e348c073804b0082011c737840701d5011e023810f1a46039c0258001015101060878d2301ce012c00080a901c639e473b8e710946112c0218d73008237d4082816f00fa39bc0cc84cb1cf607fc2af858312e9039e07180f91cf1038e071801f283d038e9858e6f021e348c00080a9008f05bc70680431ae639dc0208df5020a011c36180e68083043c6918001008239e4071816f21fe37f2071ce751cee010473c845309c2494473780431ae6045c6e48103008e1afc7e7925f01c5045e0208e79034a114c04c8001022a436c1a593fa808339d473b81171c1a064c07a81b10de21d940208e18822f043c69180f902de388a087c0431ae6043601f8e0c8203010c6b9803f82ee00fa07cce77008635cc63c803b01f239d2075c38317623d4a020c3e5028e39c201fce75042e39d42fa803f028e39d4706810f18f2101c79e403f807e010c6b980411cea39c421f8e77000225240ad8c78807f39d410b803f0002102c043403f9cea03ac63c84311cde00fc37986a908521d9473981011ce210fc22e4101880a3cf201fce75007e31e2073c0431ae61b5c84040e39ea639c205ec103095a142c12e407d8daa50dc023405388520ec402b8d22809b010c6b981a9034a37247068df502e20a3a021c043009a39bc0868e74809b39d403e804d01c6014c05e841120ed038e021813a809b11d473880531cee0f9421f80e312aa12fc32983a70eee39ec7e7804d078d01f673a80e71a4610a403e40e78002010c864405381ce39d40298e6f092a014c7378043000236ec83b81011a45039e02184c1026d014e086804397d6010c691800100a612c2021c16f039a39bc0218c791c1a39d4073810f81ca1bcc08786a51cf21bbc1bf40e78a02149490f92590a95010e7068e75039a39bc0738001008639dc0b78523022239c41f2843f00221edc6e44011831e0a3c25380110dd1044620390aa81cf039c70640119f9e1b1c1e080110285043e37986a50dde177203dcc79001338640c980f50ebe1d840048ff90dde1bcc03d93970366348c14c8e311fde3992006c001001a09cc73e87db1cd9042e63c8ff90215043600084312192348a085c6f300f6348c42d90bf10d503e6220894881c7128c2538e792046372205ec00105f101f69798e7280e74fac4b8404d817a25e201fc4011cf500f673b80399f6a39bc73a84311f86348a007c4271ce9000601c8d2301f231e407d8e65001e39e47068e750bbe00f40008e62807b018c04785a2800300e469180f918f2018c07d8e65001e39e470681931cea110400086110c1a184c0718beb17820c3c6fa8e6d011a0d747e540399cea10c473780391cea033421492511ce500e601e80391bea00fc69181731c1900fe0078001007238846fa803d02de38340b88d730222226a01cce75001e39e42208001062239b418a819f1cc600e469180f901f631e47328e0d0dfa0d7437781b2807300041888e6d062a398c0078e79033e39d422080e30072399407e8c7900c6087c62b4039800200f40b783151cc6023c1888e6d0e6e003c73c819f052e00e463c804d1c1900e673a800f1cf2110400086110c1a184c2ef8beb00e600e46468429042239cc21881c31cdd00f6706800f1cf2064c07181b1001e39e473a85df0239003e00085df01c63834061800f1cde043463c803f0d4a1bbc0d8810b1a46383401e8df502e235cc0298001022201f4099403d801e39bc03e80011cea046c6fe803c8217003c7378e0d1cea0324085803c809b05dc6b9804d1ea9043600783891cdd01f60078e6f1cea01f407c84311a4501f60b7800f1cde000470680c30bbe038c63c86a3007d010e2058770801f003c63c80f91a46383473a80c90086042c2fa4043801e31e407c8d231cea01f4080804280fb39d470680010186003c63c80f91a4603f473286af00fa040621483831ce5030e0c8818f1cda052c6e4404381f2348c000860d0c2603145f58043008238c46b981110555003e70680010c1a032403980c31b92063c0808651001e1a9435486ef0eca3da40b7810f1ce6042c69180fb021a216c0e080611231042e0bb810a821f39d421e85f0821b00042ef80cd000a4944088811b099635cc38c8df4820338340618dc9031e01cc03180011cea038c92c8e71087e17fc07d8e65021a3fe43a78e6303960404048808d1ce637d408d80048203) (ReplayFast.packedGroup 6 0x4e6c1d8404b800a459c291804b20ce3ed4a08404b800a0f6c8b38093243e1e1c29184c7018602b4062804b00fe34b2025c0050f0e487c29184c70126459c06180ad07b60314068804b026e1cf4615404b800a0f6c8b38093243e1e1c29184c7018602b4062804b000a0f6c8b385bd0126487c3c38523098e030c05680c50bae027410d908d050a0002068c07f1a5d0316013801d20ce3b6c6558e1f1a5e09bc76f40c3855e030c013801d217e0b0c9d38568818704dc39e8d8b1b1e00843a6801b006202a4211804b08523622049c0050a46131c04981ef0611024e002852109d6148c263921f22ce1e1c1ed80ad026e0c14184936f243a0d9c04980030116030c04e8db1085236aa04ec9f3013a15c2061c027003a134c8338d63187636d46d98d811b2a018c13c81ac81272074805873d110a16d4248402985761812002c029000a16f404980c30a2a1f842f44093805216f406e81a50356145c8b38f93282a1e3c127831a805316f406280292906024a014c0c50b7a001401484af01860de42f14029805203142de93730c66176490185e9093600ba014c0c50052038c28280d1211a264406993730bb219ec3408983211a264406c84650b7a1864277837114e62af40ea829b01d613440aa80ef01ce1ca2077c1d5264a0b1449f82b5188e00ba075c1d50b7a18643bf80e78e260ffc5d38a0a81b34f4c70d8b7514be2e1455483710a5a17f42d392352795034e5918b1d03062c5a068d06d018a12bc00285bd0bc6030c3ed81a506f2505403d8292818b4dcc062904f034a001483687db0b7a0de4a0a807b18b9031600285bd01b217a2014c027005219b42de807b0bd2031400a93af095d03162de80290bd22f6c22d802700f60014158874b0fb6069462e40298ce600a2061d06d0afd00a62de80270c820054061908d0a2e0d542f091c10d0200a2061c5bd012712bc2f440299c022a02002d37301a6033c28c80c301a200ac8468209018a00a400c850501261a040f2903315020012061c0d3019e146406280190b7a186491592090a36130c263866f26e617a464a83690185038e2e1937281b3145428b874a81af2bec6ee83ed094a3c02061c25721a9029e20d8d768133189c3f94093a82a170c42480271322238c46781831189021e27b859880ff4d5c480407d867e49d203dc1bf235101de45b8a1103b628aa006c4390019014e27a83c8809b0ca413383132701012e39e80d8808f0fcc6174043803a46aa020c34f0576071201fc60f0a9e127a01ec759193a159402e90a0807318d49014035865a017a008c29b06621fca007d17d0f361cb416285f70579003649381d5122500262808060800b008404c8301002a3b5c467841b11c5000670680010012064c73a810101ea348c0078e6f1b7605bc0d886ed002239d40808d23001e39bc0008dbb00ae02ac195800d000a39cc1c080530766140c21d4011801a04046918e71002248f42a54011800a39cc1bd8ff91fe239d407a80431ae603bc0088b9318f1003673a80051ce601dc01a8e7107b6040469180090326010c6b98001080e31e401f800c806b0f6c0808d23001239d40c980051ce600041bd800f1cde00d473b84a301de1d44377803f268100d61ed81011a46002473a80f503260004205810b0dda00fc0d840118012128c01e400d80760d62004c0051ce6002421e8e748013002473c800d008239f401a8e6d032239e40028e730122010c6b98001002231e401d80ed114a011c35287370dde013400b4011808635cc73c80411cfa000401a8e6d007201ec0258737002e06946fa8171020a06a46e48191001239dc73a8233002239bc0888e7080f739e40028e7300d239c473a811100ef109c737404b9cf2010473e845b006a39b40c880051ce602440218d7300023ff438f81011a46024c025807702de05c40538df504760694070828920f6399203bc191000a39cc04887490dd24d0473a404180820404691404780c6011a020c0091cf20104006c00d1ce9010601a8e6d050206440028e730122010c6b9804118f2018c01d80ed008f3ebc4524041801e39bc01a8e6d050239e40888e7100d239d40c880051ce6024400080f51f8e00fe0b78dba807303d473a4035801239dc0218d731cea00d40ba8c78806b002473b8e75000239e40808d2301261f6c73e800d006a39c40028e7306f639ec8c68ff10ebe1c2a01ac00101261f6c73e81ab000a39cc22b803501c209b41438e6501ee1d8c213878b1cde17341c084072171003673b83db07e20f9473790ab1ce1002673c8009007e003408080470a9500d600280011c9206ac3fa9210801b010c6b98e7900f631e401d80ed00ee1a7c3698ff90082002473881011a46015c01a8dc9031e00e400640359cf201040808d2300ae024c01f8955001239c40028e73088a0dec0218d7300f631e401d80ed00ee1a7c7e783c30c5a3fe403484b5012200045f58bed035200340c680c3032237d4736811523121f6c1768e7d070e158c01a81b50d16041c084877508cd003604980051ce61114034809100021d24136800d01c2399422d8e7d0ace46cc731407b808200fc0008086808f48f4691403f807e0106737800f800a003c739403f87b6001473980091ce20dec2228069008635cc000840b1cea31e473d80f5007601dc010810b0d3e1b5c7e783c30abe))))) (q (q (q (ReplayFast.packedGroup 6 0x144002806300ea01ac03c83ef148a2d1459e821b014d01e661c84ad183d01ae1df806a80eb25541f78c33184e15840714073809600fc03d85bd0006024ca0680370ffa012c01f807b0b7a000c0498051274e01d401b803b004225541f7807312ea15846404075804201e41df804b007e01ec2de8003012600dca068e4700ea094203cc04b007e01ec2de800301265034723844d00eb14048b181e480d7030c4ad895712a62574296855d09de16cc0b585a70946454201dc021077616f4001809300f64e9c1ca803f00a2012c0028619006e018c09c83b106ea01d4035806900762bec05e80c300f23c1a05ec3bf07d2263c4bf818b083601e62568dde807700ec4aa40699ebe053c09e863717a100ee034807312ea25dc4078f071c5633346ef83bd0b66064c01d80ed02063f8c05e811303ee4292035cf5f274e36b46c7864b21de01ac16d814e80eb01ec025803f0b7a000c049803700c604e47af802107764e9c002851f1eea140431b814f007a36b4035cd4900e500f62268251077e4fda010c5bd0006024c03d93a7007e01440258005004200dc2bd80631dee04e47af80c300e600f47ba8eff0c6e053c06b403d80f64e9c010803f0b7a012c0018093006e15ec77b80631b4e01cc06181391da6301c1ca86190c9643bc15a8ba704a2402c74f852d08360f144b240378b7a186490390850c6a130c1ab90ef05b200f2010c5bd0006024c01f807b009618640108037240e421431a84c306ae0e1401e8f5f05b20df201bc0050a4600fc02585bd0af6018c01b807b027201ac1c280031c8e073c1ca8619096a192c30a82b500ea0e3422682510b2211ea03ac003009616f401f806302720e149b885bd009600fc2bd806b0c960c84901406b80a201ec9d3804b1d9e0924061406380f6012c0028339218100de02885bd009615ec03d93a7018e3682001c07b274e00fc32080510096001430c85270c22182429885330a5e153c7b3821d21de193c83b8f5f00ae018c01b814d1bf23edc0a780db1f0e498c8c182e106f201d44568079018a000c6188d6d1b2235fc3e1806a818b1134128900b110a16442e280c480f31284805807880eb01d403c844d04a20efc0394079800630ec6b18d711aaa36541fe8d8080eb16f403a856104a2000c0688c25182203644d54075845a01d412889db07de309a03ac55d09d235f41f7844c806f018c03d803f1ece1864308804b0c1243bc02b80370a6241dc297821d0a9e14cc3208051000a16f403c80750006031c0688c39183e12b4071856101a5038e5bf841b16e1036610a80d38ffa309a068c5bd0a760fbc0bf822104361ff46b340c79862030c2008da280eb16f40028051007e14cc297807b0a9e012c10e86090a623d9c83b86190c2243bc01b805700c601e47af86410a7601cc0618075018e0efc4c7841b12fd031e60c8c5f188631ac0bb818f0d5e08ec12091a9191d01d604880c700ea0fbc06880d904422b2c0b781770e7e402c69e841d01a5036668e817704e2086c3fe8e3281a7063c1f782210fc62b2c7a4869f0d4a05bc2e981770d8e1bbc0b681a31a62096c19781b281a333f46e2817704421f8c7fc8ddb0dda0dfa061c9570836257203ac0c70186034c03a8dbd01a236fa069ce091c4e0346110883a80eb024422384ad033a381c11083a500ea09b434f86a70d8e1e9412d859b059a441c1078e0e818734640618d14818f1f0c07680e51a32030e2568cf880f301cc57d8d4900f238b46a38de31cc205dc0c790eb0ffa3a5203cc8d300f212b469f8e291cba05dc56581d50d5d01e667f8dc11b8e05dc87587fd1b95018e01f804b0c12193c03d8f670c3218448778057006e3d7c29890770a5e08742a78533274e190402880050b7a14ec68b806300f236b47838e2b1dee35046ef88d3018d018e02b8d17029a37e47db814f1f0e0b9c8c182e106f235641288dab1866364c6d7806304d501e668b80d101a601e40b780c307de38946d081771a71034e10d82210ffa38d203cc0d307de01e40ab85a081a738941388dd681a3345c6308ccb1866330460d8c450326031e25685ec818b26944d8819b134d030e09b844d000605fc619409d923624440cd891680f700fc02585bd0aa23d9c0fd8dd50af6156402880050bd2487c07490bf026e11342b9403f80a2012c2de803f013a163c03d8dd50aa203a4298853e80f700fc002921f013a01ec29084ff0e7a148c25a84eb0cda012c2de85e900a20e547af940d018616f45b4823d071e073c15a8239282a0ab41788a73061221aa061d3e9083616cc8af8b5e813b16f42f08005243e00fc29084ff0a4612d42e1804b0e7a257c4ca8983120225b42d991c907361db4426838e80f7282c20d89fc80b3176c4ca403f804e007401f80c706120c7c76b85bd0bd23b6c85f8258807f001401f805925f2005202cc0270b7a00fc002807b06820e5c343403f804e312c02c80c3013a2be40258c4b004e073c062863f007d031600e8e9f018a07a405682a8818b007432192e909d900fe01380050b7a13fc01f851f0aa22044247409d813a16f430c93850b7a14bc0498dd5004e012c7d040c3813a16f41a1802680b301643e2409d802a012c24680050a4219b404e40ad8b664af204ec5bd0c3219bc2f48e4b17b5024e702855280a3012c00285bd0aee154ca08853100a2) (ReplayFast.packedGroup 6 0x16cc03a8a6700c1012625a8024808b16a414880438f0e0042013c045004e000c58f4027896a00740139001178a400c3e487ab0c3e19040d785a900860e542158433085e27442e185e7082641946a24045804e12d4012804a804f13bc013801d036e027c4c080430c8a1f243c984b509d61f1c0228793255a01243d580c710260ae421581d2804f027c00e897d036e19143e4872509d612d401381cf01b644448a9409f89de19e2025c04b09ee13bc47c404b813e012c07184bb09ee27c2071c4f713b9012e04f865f01c614ac072804b0909039680084b5003a19040e8853881c7027c06dc00308fd027e80084b5003a036c31180e322ba41340908395074e0394073804300c2073c38d809f1ca601a2073c061039e00740d3865f1845039609a816681c7038c001839281c7400407140dba00212d406d8003081e038e32f8061023211f40e7852b0909036e82683a7026a078a06cc28909cd035e1b2803681ab0adc7ed91f4818f4f8c01b40c3803a1912039c529031207642c591f880bb0174039892b0a5600442d7853b006e10e42cb85470f321dbc061892300223d8c49084c30afa42141c583d481870174039892b0a5616bc00880370b2e10e42a387990ede14ec0f389231ec624842619085072224a2039c01100ba248c03989290af616241df8037013b14ec0ec81e71cb901ce02e8617002218d48428d5f096a24ac49085b1087212245d3881c80bb185c02e83b909fe14ec261809c80bb00dc29d8011075e0e742df81d90b2e06ec4178e59045e095c84f8bdb277e03a2028c1d90596072416a872a8023257400885c30ffe01cc48f8011006e031c29d81d703d625842e2895b0c6a01447c88933056e035ca4e4051818e004429d81eb12c217144ad9085096a247c01b81d701360352008c011018e185c5d084eb0646000c2df895914c2030c91c4011800625640f58961006e031c48f805100223e4449982b700ba52744ad863501af357c1934011806e000c028891f12b216c40f58961128a004449980d5063a255c06184ef2471035601b8945053606e45ca88f281a3076401b40c792be034406381b903d625644b080d38b621502063cc4b018d0346001895f12b2514401b40c791e6257c00e80c712c207ac846895b0c42105c32240c791e6007420b9002804b059401240c580060276153860b1abd00de04e80c7006e000c48984c3210a031448a40c7818e00da04ec037013a031e279890c813b000c04e8912806f031c01b890d01a2246425c890e81a3000c4898037089224342db8bbb0006244c2db80c7096a48ac48d86550fb200dc4868477210a3dd448a86370a524d1448340378006244c01b809d923202740b089150b0e173c006942e813b2464001803f826a244a01bc0c7096a000c4899085122a0274262803f121e48ac3058907006e52bc20c82b70b9e04bc92b800d072a527448b409d8006244c06384b5210a2454485878d0f221de448784ff013a245c44e891101aa147a04ec0c7096a027201bc003006e244a063c0d1018e0484069813915e1034e068861700061d9c48940d19232000c48985b7225e246c9f381cf00c200342e7844925f60f3c48a40c7818e24640688003122616dc0699085122a035c485803f2456241c18c891a81af10d43c685f722d1034e26180d18006244c2db890d08922eea04ec003122602748428914818f000c48985b7245902764878a89006f245c01b85291236185c2e2809d018e29841908908806f16dc48d88eb0c5a14a429d85bf122e241400685c502820fac04e890d121600dc2638024818b14ec27584f309ee13bc48688eb122211a426184dd209a04841ca9163120a003499f80c4818f23ac27b86550b6e10d43ec890b1e2e131c3f8852316c2241a008c62b002103162dc853c817b186c2b740458b620112057c517046d00be31d802e814f0cac103407f85b2180a03dc0c904f501e600181e680eb073c2a6407380062562035c00303d501a600990028003083400040638b6647a202ec58b204a45ec159405b9b660fd46cf405192b2075c48f404b839e018201fc637098900ee1ce85b70b2e07649618188804b00948264037a2de130c02d402b8e7a04d49184021a6621154329400784ae178a001c6190b7a000c53084f9006e459c2929001005650542978dd50f1e1014010860b000e1602010c021000613e401b8f050c3216f4530900100561e3c6ea83a3189650548b3906700ba02bc29785210a1e0bcc18f8f81107e21e43a59189061a3eac48c83070732250403f82ce806f0c7c00184f90b7a00ec2718511000616f427c8619006e007c5b68c9517423e8a01bc00309f216f401d831f09c6143c1e8803f0a263e040108ffb0bd23e4c63194151baa017401b8305082900fe00184f90c322e842de8003007600aca0a8811231d00ae00184f90b7a00ac290403b88d20e12010c00309f218642de9229000613e42de80210aa20ccc75485310c1e375494984e30057143c7c94021804e18642de800314c2008412b91668043009c02e8641000613e42de81e51c0200ac0de85e122ce148480082f30afe407c287874b157e0054184933c800b0cf41a580148007012c00285bd007e01ec0018093006e008427f84c30a3d00862de803f000601ec025940d0ffa01cc30c93a7012601a401d8021072a)) (q (ReplayFast.packedGroup 6 0xd6c00a801d0122022c3c9875700c60e544158545086e207c29384ef0c7a0d3446540638ef6018c3ab8793005e01342db8025003a02440458e1111521e341ce881f0c8e04c44204063809a0234048845f08d2032c465404d805e009400e804d22b500be017800311a900be012801d005e01363d687cb00e100be012800506b60054017804d103e18f432b808d0122023c03188db00d216cc3e485ab0ef6149c2fc8f1f11920aec28e82651169018e012800506b6005431e801d0122022c04786190a5e505410282bb00c610b475182551a81018e2de852f01263754a0a8619004a00141ad80150c7a00740448091011e0aec1c38471173606fc751404d8122023c29685b30b5500be001802f103e02943e487ab004a00141ad80150122023c46a852d069e28fc2d6402f804a00141ad912700290016012800500060074017804d25aa2202017c025003a02a4002802f004601bc034806311c902a60018025005e02a401188810c4a001406140a981520132031c57500c50136012800500d2004c001802f009a236a054c1d903b600940028069005e217452d884480c74bfc40f404f802601c2026c575004e489440f4005805e1f2400180630e1e022c0478005009e02a4434944f009a092a054c7ab0e1e022c047915b018900163d586e1000a456c05440b18122022c2db915881530094011808d0116509c42086f7117100160128089011a0244045808f116a1bdc41e84f309fa05940589229176e1ab43038bd917aa114c8e38d09000a094c37c40638f921dec3d5802500c602a40114063811a023c46488d51e3e17e403140a9804a007405487ab22b60b7c35c886e818b1adc43740a981660092017c025002a000c448802f106200940468091112a03548ad885f0f5a1ec42e787cb0f02222c034911901510296012801d00e3009c324406fa55a45ac8ad402f804a05bc0018135112100960178025100101360ea8852805f000c06f4025905200942758617174100964148617016211e4046809100e21b8c36f8f6f0ef20294414806f0c66013430b8025107222cc09491f5064621fc1a8848327620d3c97c82bb005e350c23580bd0ada084a038c0250ff201c440440a5a232135423288b080df20b4052804d11a20234048808f00de1ec43c080db0006031427885b30d9d03160268091011e232427b913480df20a402680c501b6000c03740db811a02444658e69117d01be0468091011e456c93388c9103e446431a806e818b01344148025011a0244045808f0f061e043738003018a456c93388c9103e13c431a817b1abe48c2062c04d1196235427885b70fbd029601280a50efe1ebc420915b000620f2052c04d004a20e404680911cd220da037cd5f11690136414861703410096012804d0e1a1ea400180c4809b00940378871009a2264045800311ae485442c406f811a022c071816500de2edc1dc406f804a013407188e101b61ebc3f7900111ce0c8c44c8089014a028c03785050a1e144c3dd80e1110608d49bb40e3804a2334071877f0f5e238406dc02522b6036a071c025011a02444618465019713bc26a40bd8c6e1262012c50122c600942808f04804b02f41928ab501620094001808d011613cc27783af10c222d445088b303b60e740b28df11a52341a012c0250006032c277889d1191032e29d889d0116023c35b87110f2a13bc45193ff10a1009601284ef10c902f61928ab50986140405880e309de0524459404d809a01142618809008a12d405e80cb0ff1038e27980b081bf208c06a881881970ca427980b1156902f627a80710dc63dbc3b5812922ad01c6046808b0ded013606d804d11c2456c3d8807110e2032c05e88ba80e3456c3d987170b6201c442c404d809a037c42140718116023c03840df89ee02c2065c04d1086023404586e50ded013606f80cb0a0216fc156804d0146487c14585e481bf21c447080d501b7000c46b40d58116023c8ad914d0d6d032e819800b052e0234048808b011e21c442c81d5048a04fc38685fd056a1de48e388cd161e135a062c8d722b62382054c88f2002227a04fc3ad09560fd41f1404b979219ba022ca67008a13fc06580c4808b299c8428137019600dc0258f8d013e32c479e83d7008a3e941ea80cd003e02a406a8011080607d4a18857281ab047c1288011127a25a415b839b096e479204fc0cb01aa394404f801081ab032c00881970a4a021441786690cda13e4291836f053a1792065d22b0a4a032c27c94b10a4641b40ad8f37003e42cc20640cb8a4652c428640c7842a4c5a05dc8491ef9012e025803680af09a4993404ba10a02ec00180c703ce299c3ee8057009623dc09482f512c60ea424e40bb92ea3e3400180c7039e24dc0f392df0e521e844b980bb0549031e001805714ce23dc4ba89730b161acc164892280af299c06380571b76510406580cd0405031e7e1841300973cd47c6895512ea24dc31781f501be0354063804b09b23e94201404b9f1a3cd449b89750c5e07d406f80d5018e2554071804b0ee2036a063c32d018d038e7c6893701be47d4394879712ea0e542a4800312e5037e53388f7024204a409c896281b735e46bd83f11ae9031e78681c71461027e3dc8fa507ed01d600183ae8097136c2b583f907da3a02022c3d507ae00cc06f4027808a195c01384b5003a) (ReplayFast.packedGroup 6 0x26140018aeb224e2e2a026c02f00d60132009c06b005e005401780130926029a009c013007700ac01d4013805e000c556804f0f921e4c009853b270e4ab4059406b800600ac010850117420894017403b87720086053806b005e23e40208985014a24e401085b903b613dc4764021807601ac017802100b90296035802f066e0292056c07d0a5214240bc81fc814b01ac01786370082261432a88f912ca133c998805c81230e7c008406b814a01544c2800300d611640488b8c80d702b402780a500aa261405d87c90caa048c5ae80d309d600ac02787c900aa261432a8493024601aa05dc003015a013c3e480a500aa261432a89f7024e277a056c0030159029609a80a48163004ca1740a5814a000c27f802b015a018427b81cf00e22e8410040a980562e82035cba1153500160358004807702a401d80b1005e013c3e4872500c2073c16282b5064245fc0df8e01047102ce5588493171902c67c8803a8153030401dc003015200ec04789fd15de2e3c1b18b5e8077000c01d80ad826a2bac00e81528077000c0548b8f01522bbc534803b008502a602284c30146004425a80a915c227ac5a682b700060e3c1cf8b6e8153011405184b5015223e449c82b7000605a44be81db00b902a602284c312c9029e001897c814b000c4fb40a3898e0112048c01d015901361668014805700ac17b404b845e0f42015c04b0056186430b882f176600740ae81e709662ea2025c61b005618641d7802b0022185c30d81af0992300c1fd8c08805700ac33386071d4900ae052802b003a2ff2015c02b014a012c30b86010c0e199c184830506ce004c5f1804d05f6414c0518498809b185c184836717fe0c14166861905c205345f7801b1f5209f47ab8be9176603b4874402b8c36029430b83db0cca199c3318bdf00560c141b38013009e2f8c3e78701009a04dc27d809103521482048c617060a0b3414b86010c0e2f4c17d8f3903e208a401b404d97be1994026402b8c36199430c866706da068c0158091288d029630b802e814719941e686cb26a5012e15880fd0c2e0a5c30c861b061222f45fe802f006e01540098595044224ec4c690a7129900ae33286190cce185c30d8663026e00ac02540058f4619843f5800480d7198439687a30fd61cc431385290d3a4b5c8fa833105a61eec81385850212172c2e484a900d5026e32f888d03b24a0203cc02701350156014809f009e1f2403c8355164a029481080030a020cac05383b904ee0574070805501460a7a03cc0790026000c8008027289e13cc3d1820b0742515203cc013000640043c98671012a01e43d186590be62d64460801680f3118c16f84728053018403c809f03da16fc04f8355014a408459290010fc217942e8806123820d3c01440a58c6618ec017809f811e005204ec46f0cb601ca029c4bd00a5024e802804e811f000c04740919f5202ca047c1ef044902362d98af48117195c2d992c0800b4b5c3dd844f06620adc3a3872d0d360d7c1b093251eca03cc0c9800481131fc417f4071802601c2043c4eb213e211a03ec1db00c501ee0f3806080e315342f585f71f29001600287f680d7001437540698a2a1692031c5b90579010629d8671002e0f6c034806303ce01ac9c3804080d71cd4903806b05ba51ba020c07d14ca01a403e8a190b72018c0438671152a3934722801700e20a5c1ed86330a76185c294807b22fa28a43cd83550e2e318c123822b092e010404f83b508da0afa03ec0870ce201a400b807101120f6c03e809c811319c400b83db092d021e031894b00d24e1c338801701121624043853b03ce390c1ed84971cba0efc52b829b15490226043808900c601a429d8b19155e076c0f38a650536390a044c671002e01c4043c5d10bcd01ee2dc81db23f24c92031c0690ce2005c1ed86330a76079c9c3807b00e2018c06780c901ba0d2443390af24ea0f6c72e807d9cbe20bc1f48c7280c719c403e82b100c649d203ec341194a02ea03dc67100c61cd2038c5970b122992037c1a3034a460a034c67100d2482400b83db0a760bfc037873505ba01aa037c5bf07b618cc24b83db0bd2357c41783d880d718cc91385d117b901a6338903300c70d044c240238986011200bc985002e000c0f59333005d005e0318641002e0ca48f88501243e0dac8398515208607e200bc061039e000c00e801700461c6c575406380c601ac001801500260d3c39a944f00d251545c58621200e1e1c231406980260862031c0150c820c2412640599abe1154185404d86520cfc0af807d030a061c8da8c5c802f2c948218345243a2eb431d832122fe0aec38a801700f62cda017c9950006262c02685bf005e260c277841b260501364ca802f1306196449685b5115601643308717009a2404001892d131612cc91c932b07fd013601788ab132a24b42da89830cb2000c4c584b30a561d6c04d8da5206e06544b6402f805e40044cc402f800619544c585b7005e24b41918049120213dc3de876b075629f44b64049864613f40b283cb14fa511a017c98b0caa076c01782cb0242262c0ed85b70caa265417284f912da49ec2349467010e2402017c5b70e5a3dbc85b808712da240430d80490ecd00960eb85b905361d1c38b835f230a091a002c02f009a02943e48757000a02c445c4005805e01342db8025000a))) (q (q (ReplayFast.packedGroup 6 0x7c005802d002d002e00f81e70046009409b80370016028402d8d6e8017079c0118025026e002c6b8401f802a007c0f38023004a04dc17e804500d2020c7da8825007e35c4a18923100ae207201fc01500ee007c0118025026e00dc17e80a1007e088c8048d688107008c0128137006e35ac0508e5880ef008c0128137006e30940508c7280d30054012801f05fa011425a8077002e02d46f04025802a007c19485010146019c012800b006e0bf40118003075e079c00680491ad6396463492e3015201a410d82ef0a6e38ca00bc023002d007e00a809f014602aa008ce51010a020c6c28d8b019a007c00883d31b0d01460488050815f28542dc8a4e815702ac011800b026e00a2055c0150006008c05583af240e0ca41b9882f243e42bc01d40ab8146005203ccc2b00f2361a054c023286900fe063803e8143017c03dc003246101ae7d2807b194601ec0358ed28027004c8e2409fa40e0052037cfa51d7201bc75f406b80d63b4204bd0850029010e2db80432845021e277802e80f7021c034807b194d021e0438caa811f023c65080791d89023e008806f1945012602483348053363c0148d851f4a361c03d8d8a8053016c6c5400b8016008c014808e812700b48eb408f83de002c0118af1000648c402f80b903ce48c41d780431cb100a6051802880170ca40908ec7243e023c1b9800b23e2024c05087db1ef1024e19481211d8e00942808185243e02ac06681a500620a52047ca67056200947638fc321ee02ac06280148047008c00a408780f23b6a040c4c90b82193a03ec65500f900461ee801080f70f9c008407987d20042038c3ed002101be1fa801080d71004008406987de0042032c3f9002101862c8801080bf165c008405b87e6004202ac3df0021014e1df8010809f132c28c401382ca004a026c4f90025012e3178f7e809314ec193404789d602a2021c39d002100fe612821b1acd00c600c8014804f009c009402f8092004a004c009010d00a6004873c804f13e4054401d8b12004200ac02f0013000c004801500f50026014801500120074013803116fa188c32187c9140a514c5cf40098b7e0054018800914060074801803f16c613d4191809f057602cc141403f802a002402185bf0062280c00e805303b9002605484eb0012073c04f85b300e100ce0928012802b00540258012802b007401990030f8e3c5c28080a902ca089400a8047025500ce28080a90052007401980311572012c009802716fa188c32187d30e8e00fc018812b284e0cb4a008b20809700c4014804d0b5e2cac2778093013d011e196914b068d00fe11280148053023c02a80290b9e027c320830900c900ce001803f013e000c192803114da195c02787cb0b661ef405f84f30026293c53e82bb047d00c62a18031039e02c2018c031014a0182018c0790a7601ea016c39b002100ae25b8010804b1404015401ba4f6004a00cd22b098e0044034801b01d200b400d922b004a131c00c90a90066007c1c592090c66079406b853500d63df2016c01b00d2009491584c7002203a4018802d215100c606c80250a2e145407080fb003601a491584c70022130c00c80e9215e42a40198031003e4b8c0258181008e07949d5401b804a145428b922b098e020400d80d918c5006e91584c7247a01a401285150022130c00c90011d3a017c02d80830ee2006c00f804b084a060440e857280bf48ac2638cb080b701bc02d83f307ba34fc72e82431d69016e02f805b07ce34dc1218e5880df01bc04b83e11d5e395c1218d34812f3adc72f82431a8901be69d8eb30486396a023c1e7026e011c9188af10172165c72f8c7307ea3962012c0250c661a1c904920306ce01ba012d3350c661a1c91584c70022009403480e9105e01be0a2852080d348ac26384c300e9009631993bf24120b5c012405b9caa090c699404ba00201bc8f782a302d900669158019098e3a74263805b092e09fc85191f30032131c02d849704fe012a02dc4c3098e004400183d88033016c157922b00b618cc00c851b0d0e4084334866d058203641a980e08033006428a85208033131c00884c300d20064016808107a20ec4074406981b241cc07040218b7e008202dc63300b6098405d80970a42400428b8068812f48ac04b805b01fd025e02d80bb00824004263808300b602ec3b880c9125e006c0b686330cd649dc9d8920280bf3ac41f38eac80b7025c06186690cda098c0609085008a3ccc02d91d50c66017c17f405b815e148a023c05b0c52011c61a405b80b630ea062c4c70022007c85480e881871494060c4c7002248f42618633000616fc1d79483099a03a205dc6690c9900ae0159282816700ac53040a780561d9a052c02b077101ae0158e6a809b00ac5d34041805644da012c02b21e10086015866e802f2bb40be4013802e252c0098045096a00840128011098624e44b28971056e18c427984611302122c053403b89020042012c0131f22005c4a540218026131c79a8013098e011404440058caa001200bc013002e029c01d89250b761954009802103b600dc14d90a712720c9415d80250f3642dc44693ff12ca25fc8438010802f261402080a68027000c4be804d0026005c01786210b1a19143e487930f1901360108013130a00bc02a85cf002e01342c9816127b62aba026c04d0026) (ReplayFast.packedGroup 5 0xa84529401d8032009403380071532289403482bb001e01d400e400f8b6e001c00781f309de00ca015c019005200c44b74029806e07642c584f30b6e003a010c00703ea0cc496b82d10fda17ec17140018646000200bc4f308c200ac04940158032002c00b4007806e004400185c50ab619542e1805900c226240ec801512ee014c72e800709d6010a003c00303ce16fc0038020802b0f5c2bd85e70b7e01da000c0150001008e03f8000803701a40084017800a26da008c0170001002e000801700b2000400b8023003600dc14d80110016000c0ea82cb0e521e5c01488fb00aa0244906402983aa0b2c394871307fd006e00080110016019c01b805b09ea007c00d805500a1007e02b80008037000c032401180fa2bc4008807b00e602840ea900b0b6a195c19d82bc802309445788031000622149188655005a162c03688f4800300e404f8029003e01c4018800109b20f5c041806f193d000600f803f00360044a188251005201c401e8ebb000207d45784011803e00fc00d813700e2004400f803f003604dc0148d83006201c404183d700f20102014c01f007e006c09b8071006200a44429431066201f200dc501003e01c4022806b003e01c4020803b010a0c942808031243e006c0c28457034a013a035c01f007e01c4040806a810b007c01f807125c6021400f807106710216047809f07a9005605e801480bb017400a400b80161152041c00b0aad01f6005844280ef002c7224075a6620052039d4b1002901c6263801480d318dc00a40678016251a032c00b1299016e00588f080b31fc400a40578016022400a4055802a4cc402f404d800a2782025c005138d012625a8f750029011e00a84b5250d011619280668083005432980411db2011c0228ed0808f011c02484d9194d012602380411db201947d28ec8808f00540209084808b01c402a8ca71ca23b22020c00300823b2401f8048808301d401fc4c3002900e609e8014803f3cd400a40198016016400a401780160bfa002c0150032001452a80150016008c00c800515be258c4a380030072259c5b38073013a089c2d78465154601340204005800a000c4b34005803e008c002800b002a00e401f40058016251c00f8017016e001201fc00b128e0cc40c487230e5e012c4b4401f802a002c4a38023144a000c01c8ad715b2162c0168a79008e16dc00f402d8b1619540564023804600960188a550caa000c19d896315e2009452780af15da3692012c03114aa009c23285071e56294a011c01506761fc400a80030032259c4b7805d00be01f200fc00b128e195400282e91449005e2d88a528017005405181ef0006)) (q (ReplayFast.packedGroup 3 0xc8c013800909ca16cc5014001800200c4001800f1319000600c816f000a04a427a800f0caa000439287691d0e469c16385fd090e011c001808c8003001c31387eb0cee00342ad8011065a0002006c00f0006249c00c800b001e003401880031319003601b800300220054007801d065a003c006892705360c9415d80130aaa0c5a00ec00701320a6c493401580060194007c0190a7600a40158655003a162c0ec8021012a0ba404d82b5001e0052010c0190052019c0158007003a07642c580210ab6009402580690646008c2db803503e500962db802b003a162c32a808705d1007600c80290056009400e8aed005e) (q (ReplayFast.packedGroup 2 0x1a005c0a5000900260008097096a0032000c001001200c4000800b132600dc068865500be01742798062801b029c002400b8002261a004c01912d1001e00c8966800b001400c800b00b9001600c9231072601340008987012e262425a808a80030064001801b0002003400780a52462012400c85bf009a) (ReplayFast.packedGroup 0 0x7c001800100620024005944f1656005c4b940018002001404b84b5014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31210 : (runProg 6 (evenMask 217) (s31210,get4 s31210 0) p31210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3983 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5042,Z943,Z943⟩,⟨Z1837,(R Z6610 u104 104),Z1837,Z1837⟩,⟨(R u121 Z2949 121),Z7367,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4347,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5218 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,Z6812,Z2151,Z2151⟩,⟨Z3257,Z7605,Z3257,Z3257⟩⟩,⟨⟨Z387,(R (R Z4749 u12 12) u76 76),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),Z5588,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6919,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3512,(R Z7830 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z4879 u12 12) u76 76) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5809 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),(R Z7116 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4032 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z986,(R Z5072 u84 84),Z986,Z986⟩,⟨(R (R Z1921 u102 102) u117 117),Z6732,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7454 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z284,Z4475,Z284,Z284⟩,⟨(R Z1206 u56 56),Z5275,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,(R Z6840 u28 28),Z2188,Z2188⟩,⟨Z3352,(R Z7671 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z440,(R (R Z4774 u12 12) u76 76),Z440,Z440⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5642,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6957 u116 116),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,Z3551⟩,⟨⟨(R u71 Z742 71),(R Z4909 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1729 38),(R Z5864 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2692 u56 56),Z7152,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4107 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5130 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6754 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),(R Z4614 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5312,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2279 112),Z6863,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3413,(R Z7737 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4811 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1583 93),Z5685,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2576,(R Z7025 u116 116),Z2576,Z2576⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R Z4933 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6070,Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R (R Z7200 u80 80) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3837⟩⟩,⟨⟨⟨Z88,Z4215,Z88,Z88⟩,⟨Z1123,(R (R Z5164 u84 84) u107 107),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z6787 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7564 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4715 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,(R Z5473 u107 107),Z1375,Z1375⟩,⟨Z2336,Z6889,Z2336,Z2336⟩,⟨Z3452,(R (R Z7768 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4848 u12 12) u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5767,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R Z7076 u80 80),Z2623,Z2623⟩,Z3692⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨Z1821,(R Z6322 u80 80),Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z7285 u104 104) u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4011 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z5050,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1853,(R Z6694 u116 116),Z1853,Z1853⟩,⟨(R u121 Z2955 121),(R Z7408 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,Z4430,Z194,Z194⟩,⟨(R u71 Z1165 71),Z5248,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),(R Z6816 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7613 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5596,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),Z6925,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3521,(R Z7842 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5816 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z7131 u28 28),Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4043 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z995 u28 28),(R Z5094 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u38 Z1928 38),Z6736,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3030 57),(R (R Z7472 u80 80) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4499 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u120 Z1217 120),(R Z5283 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2202,(R Z6844 u28 28),Z2202,Z2202⟩,⟨Z3359,(R (R Z7695 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4779 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1542 126),Z5666,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩,⟨⟨(R u71 Z749 71),(R Z4915 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5974,Z1753,Z1753⟩,⟨Z2741,(R Z7158 u104 104),Z2741,Z2741⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4131 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1100 u30 30),(R Z5137 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7524 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4627,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5445 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6868,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3424,(R (R Z7743 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z531,(R (R (R Z4829 u12 12) u76 76) u107 107),Z531,Z531⟩,⟨Z1589,(R Z5704 u117 117),Z1589,Z1589⟩,⟨(R Z2584 u58 58),(R Z7051 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R Z4957 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z6130 u28 28),Z1791,Z1791⟩,⟨Z2842,(R Z7217 u28 28),Z2842,Z2842⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R Z5170 u84 84),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z6798,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z7582,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4732,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,(R Z5480 u107 107),Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6893,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z7799,Z3469,Z3469⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4863 u12 12) u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1643,(R Z5784 u117 117),Z1643,Z1643⟩,⟨Z2635,Z7084,Z2635,Z2635⟩,Z3708⟩,⟨⟨(R Z913 u84 84),Z5020,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,(R Z6394 u116 116),Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z7297 u28 28) u80 80),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R Z5058 u84 84),Z971,Z971⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6716 u80 80),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R Z7417 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4447,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5253,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z6823,Z2166,Z2166⟩,⟨Z3321,Z7622,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1485 93),Z5616,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u112 Z2430 112),(R Z6934 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3530⟩,⟨⟨(R u7 Z713 7),(R (R Z4896 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5828 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2676,Z7138,Z2676,Z2676⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5115 u84 84),Z1046,Z1046⟩,⟨(R u38 Z1937 38),Z6741,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3034 57),(R Z7491 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4555 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1228 120),(R Z5288 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2210,Z6849,Z2210,Z2210⟩,⟨Z3378,(R Z7710 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z484,(R (R Z4800 u12 12) u76 76),Z484,Z484⟩,⟨Z1560,Z5671,Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z7002,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4920 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1760 u102 102),Z6002,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2777 62),(R Z7164 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4159 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6767,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),(R Z7530 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4647,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5453,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R (R Z6876 u104 104) u116 116),Z2318,Z2318⟩,⟨Z3430,(R (R Z7749 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4836 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1594 93),(R Z5756 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2607 u116 116),Z7061,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3647⟩,⟨⟨(R u26 Z866 26),Z4985,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1813 u107 107),(R Z6194 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2856 120),(R (R Z7255 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5186 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4738 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,Z5487,Z1388,Z1388⟩,⟨(R u62 Z2358 62),Z6897,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3475,(R (R Z7810 u104 104) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z653,(R (R (R Z4868 u12 12) u76 76) u107 107),Z653,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5791 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2655,(R Z7093 u116 116),Z2655,Z2655⟩,Z3715⟩,⟨⟨Z917,(R (R Z5025 u107 107) u117 117),Z917,Z917⟩,⟨Z1829,(R Z6454 u28 28),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z7312,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4027 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,(R Z5065 u84 84),Z977,Z977⟩,⟨(R u38 Z1877 38),Z6724,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4463,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R Z5268 u107 107),Z1187,Z1187⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5627,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2453 u107 107),(R Z6943 u80 80),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3545⟩,⟨⟨(R u7 Z720 7),(R (R Z4903 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1718 38),Z5837,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2686,Z7146,Z2686,Z2686⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5122 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1950 38),Z6745,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z3055 121),(R Z7502 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4575 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5302,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2245,(R Z6858 u104 104),Z2245,Z2245⟩,⟨Z3386,(R Z7733 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4805 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),(R Z5679 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2556 u117 117),Z7016,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),(R Z4928 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),(R Z6042 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2790 62),Z7181,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4183 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5159 u84 84) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z6776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7544 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨Z2325,Z6885,Z2325,Z2325⟩,⟨Z3446,(R (R Z7759 u28 28) u104 104),Z3446,Z3446⟩⟩,⟨⟨Z621,(R (R Z4843 u12 12) u76 76),Z621,Z621⟩,⟨Z1604,Z5762,Z1604,Z1604⟩,⟨(R Z2612 u116 116),(R Z7069 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3675⟩,⟨⟨(R u26 Z879 26),Z4996,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1817 u107 107),Z6270,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2860 120),(R Z7273 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3873⟩⟩,⟨⟨⟨Z164,Z4322,Z164,Z164⟩,⟨(R u7 Z1143 7),Z5212,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,(R Z6808 u28 28),Z2141,Z2141⟩,⟨(R Z3234 u64 64),(R Z7594 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4743 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,Z5502,Z1392,Z1392⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6902 u80 80),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨Z667,(R (R (R Z4874 u12 12) u76 76) u107 107),Z667,Z667⟩,⟨(R u1 Z1668 1),(R Z5802 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2659,(R Z7102 u104 104),Z2659,Z2659⟩,Z3733⟩,⟨⟨Z935,Z5031,Z935,Z935⟩,⟨Z1833,(R Z6543 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z7332,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3990 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5043 u117 117),Z958,Z958⟩,⟨Z1838,Z6614,Z1838,Z1838⟩,⟨(R u121 Z2951 121),(R Z7378 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4363,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,(R Z6813 u104 104),Z2154,Z2154⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7607 u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4750 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5589 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),Z6920,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3515,(R Z7832 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4881 u12 12) u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5810 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),(R Z7128 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5090 u84 84),Z989,Z989⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z6733 u80 80),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z3021 57),(R Z7461 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,Z4483,Z287,Z287⟩,⟨(R Z1207 u56 56),Z5276,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2194,(R Z6841 u28 28),Z2194,Z2194⟩,⟨Z3353,(R Z7676 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5648 u117 117),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6961 u28 28),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,Z3563⟩,⟨⟨(R u71 Z745 71),(R Z4911 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5865 u117 117),Z1741,Z1741⟩,⟨Z2729,(R Z7153 u104 104),Z2729,Z2729⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R Z5132 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6757,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7520 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4615 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5431,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2280 112),(R Z6864 u104 104),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3415,(R (R Z7739 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4812 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1585,Z5697,Z1585,Z1585⟩,⟨Z2579,Z7026,Z2579,Z2579⟩,Z3616⟩,⟨⟨(R u65 Z847 65),Z4936,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨Z2825,(R Z7205 u28 28),Z2825,Z2825⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R Z5166 u84 84),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z334,Z334⟩,⟨Z1376,(R Z5475 u107 107),Z1376,Z1376⟩,⟨(R Z2342 u125 125),Z6890,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,(R Z7777 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z632,(R (R (R Z4859 u12 12) u76 76) u107 107),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5775 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R (R Z7080 u80 80) u116 116),Z2625,Z2625⟩,Z3694⟩,⟨⟨Z909,Z5016,Z909,Z909⟩,⟨Z1822,(R (R Z6342 u80 80) u116 116),Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7290 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4012 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5052 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1859,Z6713,Z1859,Z1859⟩,⟨(R u121 Z2956 121),(R (R Z7409 u80 80) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5249 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u58 58),Z6817,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3317,Z7614,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1475 93),(R Z5608 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2426 u48 48),Z6926,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3524,(R (R Z7844 u104 104) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z705,(R (R Z4892 u12 12) u76 76),Z705,Z705⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,(R (R Z7132 u28 28) u104 104),Z2670,Z2670⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4046 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1929 38),(R Z6738 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3031 57),(R (R Z7477 u80 80) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4506,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1222,(R Z5284 u107 107),Z1222,Z1222⟩,⟨Z2204,(R (R Z6846 u28 28) u116 116),Z2204,Z2204⟩,⟨Z3372,Z7698,Z3372,Z3372⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u126 Z1546 126),Z5667,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z6995 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩,⟨⟨(R u71 Z751 71),(R Z4916 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R Z5990 u28 28),Z1754,Z1754⟩,⟨Z2744,Z7160,Z2744,Z2744⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4138 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R Z5148 u84 84) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6762 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3107,(R Z7525 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),(R Z4635 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5446,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6871,Z2295,Z2295⟩,⟨Z3425,(R Z7744 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4830 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1590 93),Z5707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2585 u58 58),Z7055,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3642⟩,⟨⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z6138,Z1794,Z1794⟩,⟨Z2843,(R Z7225 u116 116),Z2843,Z2843⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R Z5178 u84 84),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z6799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3208 126),(R Z7586 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,⟨Z3470,Z7800,Z3470,Z3470⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1654 u128 128),(R Z5785 u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2637,Z7087,Z2637,Z2637⟩,Z3710⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5021 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,(R Z6410 u28 28),Z1826,Z1826⟩,⟨(R u57 Z2938 57),(R Z7300 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4017 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z5061 u84 84),Z973,Z973⟩,⟨(R (R Z1870 u104 104) u116 116),Z6718,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2963 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5254 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6826,Z2171,Z2171⟩,⟨Z3322,(R Z7623 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1487 93),(R Z5619 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u112 Z2431 112),(R (R Z6936 u28 28) u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩,⟨⟨(R u7 Z714 7),(R (R Z4897 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5830,Z1706,Z1706⟩,⟨Z2680,Z7139,Z2680,Z2680⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),(R Z5117 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z1942 38),Z6742,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u121 Z3045 121),Z7494,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4559,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),Z5290,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,Z6850,Z2212,Z2212⟩,⟨Z3382,(R Z7713 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4801 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1563,(R Z5672 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2542 121),Z7009,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3575⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4922,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1761 u102 102),(R Z6022 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7165 u104 104) u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4167 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5153 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7532,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4676,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5464 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,(R Z6879 u116 116),Z2319,Z2319⟩,⟨Z3441,(R (R Z7752 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4839 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1595 93),(R (R Z5757 u107 107) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2608 u116 116),Z7062,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩,⟨⟨(R u26 Z873 26),Z4992,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1814,(R Z6226 u116 116),Z1814,Z1814⟩,⟨(R u120 Z2857 120),Z7262,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u7 Z1137 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R Z6804 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3231,(R Z7591 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4739 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,Z5494,Z1389,Z1389⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6898,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3495,(R Z7813 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z654,(R (R (R Z4870 u12 12) u76 76) u107 107),Z654,Z654⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5792 u107 107) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2656,(R Z7097 u28 28),Z2656,Z2656⟩,Z3716⟩,⟨⟨Z924,(R Z5027 u107 107),Z924,Z924⟩,⟨Z1830,(R Z6534 u28 28),Z1830,Z1830⟩,⟨(R u57 Z2942 57),Z7314,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4028 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5067 u84 84),Z980,Z980⟩,⟨(R u38 Z1879 38),Z6725,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7447 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨Z1193,Z5269,Z1193,Z1193⟩,⟨Z2185,Z6836,Z2185,Z2185⟩,⟨Z3339,(R Z7646 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5628 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u112 Z2481 112),(R Z6949 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3546⟩,⟨⟨(R u7 Z722 7),(R Z4904 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1723 38),Z5856,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2688 u56 56),(R Z7147 u104 104),(R Z2688 u56 56),(R Z2688 u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R Z5123 u84 84) u117 117),Z1076,Z1076⟩,⟨Z1977,(R Z6746 u116 116),Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z7506,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4583,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5303 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2250,Z6859,Z2250,Z2250⟩,⟨Z3388,(R Z7734 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4807 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1580 93),Z5681,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2560,(R Z7017 u104 104),Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6046,Z1765,Z1765⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7185,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R (R Z5160 u84 84) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z6780 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),(R Z7547 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z5469 u117 117),Z1370,Z1370⟩,⟨Z2330,(R Z6886 u80 80),Z2330,Z2330⟩,⟨Z3447,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4844 u12 12) u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z5763,Z1606,Z1606⟩,⟨Z2613,(R Z7070 u80 80),Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u26 Z882 26),Z4997,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1818,(R Z6294 u80 80),Z1818,Z1818⟩,⟨Z2868,Z7275,Z2868,Z2868⟩,Z3874⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4323,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5213 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2143,Z6809,Z2143,Z2143⟩,⟨Z3254,(R (R Z7595 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4745 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5504 u117 117),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6907 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7823 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5803 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z7103,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3735⟩,⟨⟨Z938,(R Z5032 u117 117),Z938,Z938⟩,⟨Z1834,(R Z6547 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z7335,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z5046,Z961,Z961⟩,⟨Z1846,(R Z6622 u116 116),Z1846,Z1846⟩,⟨(R u121 Z2952 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4364,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5221,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2157 u58 58),Z6814,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7608,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5592,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,⟨Z3517,(R Z7833 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4882 u12 12) u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1694 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7129 u28 28),Z2665,Z2665⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z991 u28 28),(R Z5092 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1923 u117 117),Z6734,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),(R Z7468 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z290,Z4484,Z290,Z290⟩,⟨Z1210,(R Z5277 u107 107),Z1210,Z1210⟩,⟨Z2196,(R Z6842 u28 28),Z2196,Z2196⟩,⟨Z3355,(R Z7691 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4776 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5663 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),Z6965,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,Z3564⟩,⟨⟨(R u71 Z746 71),(R (R Z4912 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z5868,Z1746,Z1746⟩,⟨Z2735,Z7154,Z2735,Z2735⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4123 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),(R Z5133 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z6758,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7522 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4616 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5433,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2282,Z6865,Z2282,Z2282⟩,⟨Z3417,(R Z7741 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4826 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1586,(R Z5698 u117 117),Z1586,Z1586⟩,⟨(R Z2581 u58 58),(R (R Z7029 u104 104) u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3617⟩,⟨⟨(R u65 Z849 65),Z4954,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z6082 u104 104),Z1789,Z1789⟩,⟨Z2836,Z7208,Z2836,Z2836⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z5167 u84 84),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7578 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4719 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z5476 u107 107),Z1378,Z1378⟩,⟨(R Z2344 u125 125),(R Z6891 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,(R Z7780 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4860 u12 12) u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1634,(R Z5779 u117 117),Z1634,Z1634⟩,⟨Z2632,(R Z7081 u80 80),Z2632,Z2632⟩,Z3696⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5017 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z6362 u28 28),Z1823,Z1823⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7294 u80 80),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z5053 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6714,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5250,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u58 58),(R Z6819 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3318,(R Z7616 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1476 93),Z5609,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,Z3527⟩,⟨⟨(R u7 Z707 7),(R (R Z4893 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5824 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,(R Z7133 u28 28),Z2674,Z2674⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4047 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1030,(R (R Z5098 u84 84) u117 117),Z1030,Z1030⟩,⟨(R u38 Z1931 38),Z6739,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3032 57),(R (R Z7486 u80 80) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4508,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1223 120),Z5286,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2207,(R Z6847 u28 28),Z2207,Z2207⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4782 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R Z5668 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6998 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R Z754 u80 80),(R (R Z4917 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,(R Z5991 u28 28),Z1758,Z1758⟩,⟨Z2745,(R Z7161 u116 116),Z2745,Z2745⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4144 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R Z5149 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6764 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7526 u28 28) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4643,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨Z2310,(R Z6872 u116 116),Z2310,Z2310⟩,⟨Z3427,(R (R Z7746 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4832 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1591 93),(R Z5753 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2586 u58 58),Z7056,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3644⟩,⟨⟨(R u65 Z856 65),Z4961,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R Z6150 u104 104),Z1797,Z1797⟩,⟨(R Z2848 u56 56),(R Z7250 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4236,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R (R Z5179 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R Z7588 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4734 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,(R Z5484 u117 117),Z1386,Z1386⟩,⟨(R u62 Z2354 62),Z6895,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3471,(R Z7801 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z647,(R (R Z4866 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1655 u80 80) u128 128),Z5788,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2651,Z7088,Z2651,Z2651⟩,Z3712⟩,⟨⟨(R Z915 u90 90),(R Z5023 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,(R Z6411 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z7301 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,(R Z5063 u84 84),Z974,Z974⟩,⟨Z1871,Z6720,Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7427 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5256,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,(R Z6829 u28 28),Z2177,Z2177⟩,⟨Z3323,(R Z7630 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1490 93),(R (R Z5621 u107 107) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u112 Z2435 112),(R Z6939 u80 80),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3533⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R Z5833 u117 117),Z1712,Z1712⟩,⟨Z2681,(R Z7143 u116 116),Z2681,Z2681⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1051 93),(R (R Z5118 u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u38 Z1945 38),(R Z6743 u104 104),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z3046 121),Z7495,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4567,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨Z2242,Z6856,Z2242,Z2242⟩,⟨Z3384,(R Z7716 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4803 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u29 29),(R Z5674 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2547 121),(R Z7011 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3579⟩,⟨⟨Z811,Z4925,Z811,Z811⟩,⟨Z1762,Z6030,Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z7170 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1110,(R Z5156 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7539,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4679 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z5465,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,(R Z6881 u116 116),Z2320,Z2320⟩,⟨Z3443,(R Z7753 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R (R Z4840 u12 12) u76 76) u107 107),Z599,Z599⟩,⟨Z1597,(R Z5759 u107 107),Z1597,Z1597⟩,⟨(R Z2610 u116 116),(R Z7066 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3651⟩,⟨⟨(R u26 Z875 26),(R Z4993 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1815 u107 107),Z6246,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2858 120),(R Z7270 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4318,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1139 7),(R (R Z5189 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6806,Z2136,Z2136⟩,⟨(R Z3232 u64 64),(R (R Z7592 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4741 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,(R Z5495 u117 117),Z1390,Z1390⟩,⟨(R u62 Z2367 62),(R Z6899 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,(R Z7815 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z657,(R (R (R Z4871 u12 12) u76 76) u107 107),Z657,Z657⟩,⟨Z1659,(R Z5794 u107 107),Z1659,Z1659⟩,⟨Z2657,Z7099,Z2657,Z2657⟩,Z3722⟩,⟨⟨Z926,(R Z5028 u107 107),Z926,Z926⟩,⟨Z1831,(R Z6538 u28 28),Z1831,Z1831⟩,⟨(R u57 Z2943 57),(R Z7322 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R Z5069 u84 84) u117 117),Z982,Z982⟩,⟨Z1885,Z6728,Z1885,Z1885⟩,⟨Z3018,(R (R Z7449 u28 28) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u38 Z267 38),Z4466,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1203,Z5271,Z1203,Z1203⟩,⟨Z2186,(R Z6837 u116 116),Z2186,Z2186⟩,⟨Z3341,(R (R Z7650 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4769 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5630,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6952,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3547⟩,⟨⟨(R u7 Z723 7),(R Z4906 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1724 38),(R Z5858 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2689 u56 56),Z7148,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5128 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6751,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7512 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4584,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),(R Z5308 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6860,Z2256,Z2256⟩,⟨Z3390,(R Z7735 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4808 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1581 93),Z5682,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2567,Z7019,Z2567,Z2567⟩,Z3611⟩,⟨⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z6062 u28 28),Z1771,Z1771⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7188 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4187 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1118,Z1118⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6782 u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 Z3182 62),(R Z7550 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4696 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨Z2332,Z6887,Z2332,Z2332⟩,⟨Z3449,(R (R Z7764 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z626,(R (R (R Z4845 u12 12) u76 76) u117 117),Z626,Z626⟩,⟨Z1614,(R Z5764 u117 117),Z1614,Z1614⟩,⟨Z2619,(R (R Z7072 u28 28) u80 80),Z2619,Z2619⟩,Z3689⟩,⟨⟨(R u26 Z884 26),(R Z4998 u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1819,(R (R Z6310 u28 28) u80 80),Z1819,Z1819⟩,⟨(R Z2877 u117 117),(R Z7276 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4332,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5214,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,Z6810,Z2147,Z2147⟩,⟨Z3255,(R Z7596 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4746 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R Z5505 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2384 126),Z6910,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R (R Z7825 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z4877 u12 12) u76 76),Z683,Z683⟩,⟨(R u1 Z1674 1),(R Z5806 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2661 u116 116),Z7106,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3737⟩,⟨⟨Z940,Z5034,Z940,Z940⟩,⟨Z1835,(R (R Z6562 u28 28) u116 116),Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z7336,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4010 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z5047 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R Z6647 u116 116),Z1848,Z1848⟩,⟨(R u121 Z2953 121),(R Z7404 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4422,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5241,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2159 u58 58),Z6815,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7612,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5594 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2413,Z6924,Z2413,Z2413⟩,⟨Z3519,(R Z7840 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4889 u12 12) u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5813 u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z7130 u28 28),Z2668,Z2668⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4042 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z992 u28 28),(R (R Z5093 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u38 Z1925 38),Z6735,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3029 57),(R Z7471 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,Z4494,Z294,Z294⟩,⟨(R u120 Z1212 120),(R (R Z5281 u107 107) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2198,(R (R Z6843 u28 28) u104 104),Z2198,Z2198⟩,⟨Z3357,(R Z7693 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4778 u12 12) u76 76),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u126 Z1541 126),Z5664,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u71 Z748 71),(R Z4913 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z5871 u117 117),Z1752,Z1752⟩,⟨Z2740,(R Z7156 u116 116),Z2740,Z2740⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),(R (R Z5134 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6759 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7523 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4617 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5444,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2285 112),(R Z6867 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3422,(R Z7742 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z519,(R (R Z4828 u12 12) u76 76),Z519,Z519⟩,⟨Z1588,(R Z5703 u117 117),Z1588,Z1588⟩,⟨(R Z2582 u58 58),(R Z7034 u116 116),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3619⟩,⟨⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6090,Z1790,Z1790⟩,⟨Z2839,(R Z7213 u116 116),Z2839,Z2839⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4230,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R Z5168 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u57 Z2099 57),(R Z6796 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z7581,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4731,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R Z2345 u125 125),Z6892,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,(R Z7798 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4862 u12 12) u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1637,Z5782,Z1637,Z1637⟩,⟨Z2634,Z7082,Z2634,Z2634⟩,Z3707⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5019,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R Z6363 u28 28),Z1824,Z1824⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7295 u80 80),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4015 u12 12) u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5056,Z969,Z969⟩,⟨(R (R Z1867 u104 104) u116 116),Z6715,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2961 121),(R Z7416 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4439,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5252,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z6822,Z2164,Z2164⟩,⟨Z3319,(R Z7621 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1484 93),(R Z5613 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u112 Z2429 112),(R Z6933 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3528⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5826,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,(R (R Z7135 u28 28) u116 116),Z2675,Z2675⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R Z5101 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z1935 38),Z6740,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4510,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1224 120),Z5287,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2209,Z6848,Z2209,Z2209⟩,⟨Z3376,(R Z7707 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R Z4783 u12 12) u76 76),Z473,Z473⟩,⟨Z1558,Z5670,Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨(R Z779 u12 12),(R Z4919 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u102 102),Z5998,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2772,Z7162,Z2772,Z2772⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7529 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5450 u117 117),Z1358,Z1358⟩,⟨Z2316,(R Z6874 u104 104),Z2316,Z2316⟩,⟨Z3428,(R Z7748 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4833 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1592 93),(R Z5755 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2596,(R Z7058 u28 28),Z2596,Z2596⟩,Z3645⟩,⟨⟨Z864,(R Z4962 u117 117),Z864,Z864⟩,⟨Z1803,(R Z6162 u116 116),Z1803,Z1803⟩,⟨(R Z2850 u56 56),(R Z7253 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4239 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5182 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6801 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4736 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6896 u104 104),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3472,(R Z7808 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z652,(R (R Z4867 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5790 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2652,(R Z7090 u104 104),Z2652,Z2652⟩,Z3713⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5024 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,(R Z6442 u116 116),Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7308,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4026 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5064 u84 84) u107 107),Z976,Z976⟩,⟨(R u38 Z1874 38),Z6722,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7437 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨Z2180,Z6832,Z2180,Z2180⟩,⟨Z3326,Z7636,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5623 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u112 Z2437 112),(R Z6940 u80 80),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3534⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1713 38),(R Z5834 u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2682,Z7145,Z2682,Z2682⟩,Z3780⟩⟩,⟨⟨⟨Z35,(R Z4087 u107 107),Z35,Z35⟩,⟨(R u93 Z1054 93),(R Z5121 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1949 38),Z6744,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z3048 121),(R Z7499 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4568,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5299 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2244,Z6857,Z2244,Z2244⟩,⟨Z3385,(R (R Z7725 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4804 u12 12) u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1578,(R (R Z5676 u107 107) u117 117),Z1578,Z1578⟩,⟨(R u121 Z2548 121),(R Z7014 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3606⟩,⟨⟨(R u1 Z814 1),Z4927,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z6038,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7179,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z5157 u84 84) u107 107),Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z6774 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7541 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4687,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨Z2321,Z6884,Z2321,Z2321⟩,⟨Z3445,(R (R Z7757 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4841 u12 12) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1598,(R Z5760 u107 107),Z1598,Z1598⟩,⟨Z2611,Z7067,Z2611,Z2611⟩,Z3672⟩,⟨⟨Z877,Z4994,Z877,Z877⟩,⟨(R Z1816 u107 107),(R Z6254 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2859 120),Z7272,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4321,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1141 7),Z5210,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z6807,Z2140,Z2140⟩,⟨(R Z3233 u64 64),(R Z7593 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6900,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z663,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5795 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7101,Z2658,Z2658⟩,Z3725⟩,⟨⟨Z930,Z5030,Z930,Z930⟩,⟨Z1832,(R Z6542 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2944 57),Z7326,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R Z5071 u84 84),Z983,Z983⟩,⟨(R (R Z1920 u102 102) u117 117),Z6731,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3019 57),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,Z4467,Z268,Z268⟩,⟨(R Z1205 u56 56),(R Z5273 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2187,(R Z6839 u28 28),Z2187,Z2187⟩,⟨Z3351,(R Z7668 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z436,(R (R Z4772 u12 12) u76 76),Z436,Z436⟩,⟨(R (R u93 Z1499 93) u125 125),Z5638,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6953,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R Z4908 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5859 u117 117),Z1726,Z1726⟩,⟨(R Z2691 u56 56),(R Z7150 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5129 u84 84) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6752,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u107 107),Z7515,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4607 u107 107) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5309 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6861 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3412,(R (R Z7736 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R (R Z4809 u12 12) u76 76) u117 117),Z493,Z493⟩,⟨(R u93 Z1582 93),(R Z5683 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2572,(R Z7020 u116 116),Z2572,Z2572⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z6063 u28 28),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7195 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3835⟩⟩,⟨⟨⟨Z87,Z4203,Z87,Z87⟩,⟨Z1121,(R (R Z5163 u84 84) u107 107),Z1121,Z1121⟩,⟨Z2083,(R Z6786 u80 80),Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R (R Z7559 u104 104) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z5472,Z1373,Z1373⟩,⟨Z2334,Z6888,Z2334,Z2334⟩,⟨Z3451,(R (R Z7766 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4847 u12 12) u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z7075 u80 80),Z2620,Z2620⟩,Z3691⟩,⟨⟨Z887,Z5013,Z887,Z887⟩,⟨Z1820,(R Z6318 u80 80),Z1820,Z1820⟩,⟨(R u120 Z2908 120),(R Z7281 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3876⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4339,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z6811,Z2149,Z2149⟩,⟨Z3256,Z7599,Z3256,Z3256⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5508,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6915 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3506,(R Z7828 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z686,(R (R Z4878 u12 12) u76 76),Z686,Z686⟩,⟨(R u1 Z1675 1),(R (R Z5807 u107 107) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2662 u116 116),Z7111,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3738⟩,⟨⟨Z942,Z5035,Z942,Z942⟩,⟨Z1836,(R Z6594 u116 116),Z1836,Z1836⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7338 u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31210 ok31210)
