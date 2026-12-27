import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295912) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 8486529196882861523002) (lf 57727649128485) (lf 57727649128485)) (node (lf 1843405) (lf 137999044771866) (lf 1843405) (lf 1843405)) (node (lf 140754200461496) (lf 107762877792324) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 112159850864772) (lf 15301640232) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040452267) (lf 125357748158536) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961242) (lf 134701583630378) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391773)) (node (node (lf 87421443301523) (lf 900819985864507444) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751532957909034) (lf 9150621011627589025888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 693629115311538184) (lf 57731139018789) (lf 57731139018789)) (lf 3244383)) (node (node (lf 12819095707) (lf 7527172402059630149686) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 134702523580428) (lf 117111478853765) (lf 117111478853765)) (node (lf 1648378493358686254) (lf 999887088139354132) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1008889885857480728))) (node (node (node (lf 1089541) (lf 1026920777309929512) (lf 1089541) (lf 1089541)) (node (lf 837765199746654370) (lf 1008918473160097856) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728707) (lf 104464343064638) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 828759099599880230) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 7527091331768779194412) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 761947) (lf 134702926594110) (lf 761947) (lf 761947)) (lf 3260715)) (node (node (lf 88520954929301) (lf 119852807749684) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 138001460928574) (lf 1564735) (lf 1564735)) (node (lf 65427989127207) (lf 855758701897170952) (lf 65427989127207) (lf 65427989127207)) (lf 3342697)) (node (node (lf 2885984291) (lf 8412670160794827784246) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1103472078591655956) (lf 1646665) (lf 1646665)) (node (lf 1007667) (lf 7010456384819777716246) (lf 1007667) (lf 1007667)) (lf 819738702179123224))) (node (node (node (lf 13221601413) (lf 524328) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 1117015860944044096) (lf 103915728511147) (lf 103915728511147)) (node (lf 1098999269653364884) (lf 1103478676735262756) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3318163) (lf 855785096081817648) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 11543248940) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8486484175180238897236) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393756454942) (lf 1130525565012131902) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359035)) (node (node (lf 1269787) (lf 1117004865827602484) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1130496974085505032) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500738633) (lf 8191020978444014092300) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 55528894308389) (lf 126456051843126) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1071939182068957206) (lf 2056371) (lf 2056371)) (lf 7822338305145354944536))) (node (node (node (lf 83572548509828) (lf 1026937269984591912) (lf 83572548509828) (lf 83572548509828)) (node (lf 3288719403) (lf 8265096218100487585864) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 134702523793446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 130854232637544) (lf 3244303) (lf 3244303))) (node (node (lf 83418980840614172431630340) (lf 9150539918246993887276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 14227947604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 138003608223832) (lf 17248821409) (lf 17248821409)) (lf 3162443)) (node (node (lf 156136825372692) (lf 1117019159478976564) (lf 156136825372692) (lf 156136825372692)) (node (lf 46734412161093) (lf 1130534357481406472) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742821) (lf 101164465717260) (lf 7315742821) (lf 7315742821)) (lf 102258474123275)) (node (node (lf 88859811120685952352403462) (lf 109963645616186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153036) (lf 137998776467478) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798647) (lf 90170691616804) (lf 7986798647) (lf 7986798647)) (lf 8486511163792654336024)))) (node (node (node (node (lf 286731) (lf 109955995041832) (lf 286731) (lf 286731)) (node (lf 10920940892388331929636) (lf 1116994970223198266) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1646737) (lf 134701181567012) (lf 1646737) (lf 1646737)) (node (lf 1007675) (lf 828753601907441700) (lf 1007675) (lf 1007675))) (node (node (lf 253969) (lf 868392) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 13422641224) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245066907) (lf 1130534359763107882) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 10671562903) (lf 1026920777309929524) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678058756990325784612) (lf 87970057748488) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342687)) (node (node (lf 14966841503) (lf 8412616117599299239990) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958065) (lf 828753600833699860) (lf 1958065) (lf 1958065)) (lf 10200875032))) (node (node (node (lf 4630585349) (lf 900822184887795752) (lf 4630585349) (lf 4630585349)) (node (lf 102266259726498) (lf 13690830912) (lf 102266259726498) (lf 102266259726498)) (node (lf 1744981) (lf 134703731703882) (lf 1744981) (lf 1744981)) (node (lf 2007229) (lf 101166210547750) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 819749697295401004) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9150593979034708475980) (lf 12282388643) (lf 12282388643)) (node (lf 6241820749) (lf 134703731900490) (lf 6241820749) (lf 6241820749)) (lf 3211569)) (node (node (lf 101715631349911) (lf 524340) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732417495893667069982) (lf 1103458883646619656) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16040911075) (lf 5534689831825006821388) (lf 16040911075) (lf 16040911075)) (lf 3506539)) (node (node (lf 12013838499) (lf 8265123229802647207990) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 134702523645972) (lf 57730333745161) (lf 57730333745161)) (node (lf 111830139851395718072385586) (lf 87970997272598) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7527109335172172431384))) (node (node (node (lf 73735) (lf 1035937872303685672) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 1117018059967332416) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827027) (lf 1130507971080994852) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 999895880608448560) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 900814490588217388) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 8486511196778003169364) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321375) (lf 1130514570298343492) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 6107127827) (lf 1026937269984591924) (lf 6107127827) (lf 6107127827)) (node (lf 5570650179) (lf 138001058430984) (lf 5570650179) (lf 5570650179)) (node (lf 13282196222757233557544) (lf 6051225687487578062860) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3187075)) (node (node (lf 125905692565637) (lf 900822184887844922) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860459299010) (lf 1130493676490096662) (lf 119860459299010) (lf 119860459299010)) (node (lf 9224480056518695862450) (lf 828753601236353050) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112160387203096))) (node (node (node (lf 109961364504713) (lf 14227767336) (lf 109961364504713) (lf 109961364504713)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 1130514568285077542) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 999910174259609674) (lf 3162391) (lf 3162391))) (node (node (lf 954846693886673028) (lf 119858310889516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 1302559) (lf 837769590544482358) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 1130484879725854732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 999876089399148556) (lf 7315693613) (lf 7315693613)) (lf 13422362635)) (node (node (lf 100067236438178) (lf 918836585679126586) (lf 100067236438178) (lf 100067236438178)) (node (lf 15906480331) (lf 1103472078994309146) (lf 15906480331) (lf 15906480331)) (node (lf 2023655) (lf 91270203375654) (lf 2023655) (lf 2023655)) (lf 9150611964845915668504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036878888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 954873077803057216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 134701584220202) (lf 6107603027) (lf 6107603027)) (node (lf 893021) (lf 792723700276658212) (lf 893021) (lf 893021))) (node (node (lf 647199) (lf 900814488306352172) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 8486457149184428113996) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956933029675162) (lf 1130511270421233712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 12282224791) (lf 102258876825652) (lf 12282224791) (lf 12282224791)) (node (lf 105015911211163) (lf 1117018059967381604) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099008066820260036) (lf 828753600028393480) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3514795)) (node (node (lf 88521290481808) (lf 7822338321638029361206) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 134699570495500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958563) (lf 855785094202769428) (lf 958563) (lf 958563)) (lf 9150359763266782461976))) (node (node (node (lf 4630683653) (lf 1035930175722176552) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 116555346772032) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933972254741) (lf 134705073881182) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445858999802391134396) (lf 909818390100131878) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1187977) (lf 8043618180232095678508) (lf 1187977) (lf 1187977)) (node (lf 837769598262853778) (lf 9150611993433217990732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853205) (lf 16443179112) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 101715094446217) (lf 1026930672914726964) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015844192430) (lf 1130485978969063432) (lf 105015844192430) (lf 105015844192430)) (node (lf 16577781927) (lf 6124985642184786214924) (lf 16577781927) (lf 16577781927)) (lf 3342703)) (node (node (lf 15235080355) (lf 8486511180285328752694) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103492969312894996) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 792716003695263766) (lf 2007251) (lf 2007251)) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 954875276826345512) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 868416) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716375) (lf 1103503965503078436) (lf 16577716375) (lf 16577716375)) (node (lf 3260681) (lf 1071961177267748926) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 8265060173910305767468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 8486529211176512684116) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401457348696) (lf 1103512763743715396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408193)) (node (node (lf 120409073901723) (lf 1008926169741606964) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1103492968507588616) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 101165808320524) (lf 61030076801067) (lf 61030076801067)) (lf 3416479)) (node (node (lf 125355399856260) (lf 1026922976333267002) (lf 125355399856260) (lf 125355399856260)) (node (lf 14631395522) (lf 1130500273559961622) (lf 14631395522) (lf 14631395522)) (node (lf 958549) (lf 101165405241370) (lf 958549) (lf 958549)) (lf 8486457120597125791768))) (node (node (node (lf 614411) (lf 14630469672) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189259) (lf 134701315325990) (lf 52233044189259) (lf 52233044189259)) (lf 3293463)) (node (node (lf 116558434312324) (lf 123156845821996) (lf 116558434312324) (lf 116558434312324)) (node (lf 16644513974) (lf 9150621008329054142554) (lf 16644513974) (lf 16644513974)) (node (lf 15369789603) (lf 828739306377019400) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 4228112407) (lf 8412553067204515938358) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 134700912967692) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941677) (lf 675621313871790100) (lf 1941677) (lf 1941677)) (lf 15033171979)) (node (node (lf 1035927981531652258) (lf 954865382698156090) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832738445) (lf 1130500273828397082) (lf 14832738445) (lf 14832738445)) (node (lf 66528440295513) (lf 96767761514544) (lf 66528440295513) (lf 66528440295513)) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 426024) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 109958276907072) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698586323) (lf 16443179168) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 909817290588504100) (lf 2056413) (lf 2056413))) (node (node (lf 1433759) (lf 94565113954348) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 8265123241897275113548) (lf 11879686289) (lf 11879686289)) (node (lf 1810525) (lf 1130525564072607792) (lf 1810525) (lf 1810525)) (lf 3457321)) (node (node (lf 48929945346069) (lf 1116994970222805044) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224218816401005428890) (lf 136354877866086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099008066820014244) (lf 855785093397463048) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457381)) (node (node (lf 1008894837821472912) (lf 918834386655871030) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646787) (lf 1103466581033435156) (lf 1646787) (lf 1646787)) (node (lf 974931) (lf 855765298966937620) (lf 974931) (lf 974931)) (lf 981868287690702872))) (node (node (node (lf 11074084997) (lf 119852807749672) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 119853881704512) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400518164) (lf 134706147623022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3195139) (lf 855777393594843178) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 900814488306450476) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 13691076684) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832804045) (lf 1130511271360757822) (lf 14832804045) (lf 14832804045)) (lf 3522869)) (node (node (lf 828750302635278484) (lf 1008918473160097844) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 860289795624386718) (lf 1103472077786349576) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731273498665) (lf 7010429357724455305228) (lf 57731273498665) (lf 57731273498665)) (lf 3252619)) (node (node (lf 29139809902627) (lf 1026920777712959542) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829979623499) (lf 1130525562193559572) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 855766398478565398) (lf 2023635) (lf 2023635)) (lf 8043681219631762702360))) (node (node (node (lf 79791760605869319544422404) (lf 112157300195368) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 8412634141893413404744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 1130534359360454692) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 111063023288394) (lf 3195149) (lf 3195149))) (node (node (lf 5704458261) (lf 9150503889449974857772) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091735) (lf 1035944469642133588) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321437) (lf 134703731245130) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 119859250970779) (lf 15033172020) (lf 119859250970779) (lf 119859250970779)) (node (lf 1859779) (lf 1130525561388253192) (lf 1859779) (lf 1859779)) (node (lf 109412288176133265261609002) (lf 747674509863337996) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325)) (node (node (lf 56628540153895) (lf 12482773050) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 1130514567211335702) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 909811793030365210) (lf 2007253) (lf 2007253)) (lf 8265123213309972791320))) (node (node (node (lf 81000834017446539126980612) (lf 15033172008) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 1130507971483648042) (lf 52232909905947) (lf 52232909905947)) (lf 3244315)) (node (node (lf 10256524826167014998022) (lf 126455380754476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16644513944) (lf 8486529217773582450784) (lf 16644513944) (lf 16644513944)) (node (lf 1876069) (lf 666607517547266056) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 10805829783) (lf 102266795671606) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 1130494775330652172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 101165808386068) (lf 1957999) (lf 1957999)) (lf 16643981323)) (node (node (lf 26940786663433) (lf 981886980462428218) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1103489671180615706) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988130267224) (lf 12349341784) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 918828887084204072))))) (node (node (node (node (node (lf 155653) (lf 11543085096) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 125356808634426) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101173905) (lf 1130525562596212762) (lf 15101173905) (lf 15101173905)) (node (lf 2056315) (lf 111061412544586) (lf 2056315) (lf 2056315))) (node (node (lf 918828891648401540) (lf 1117019159478976552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 9150620998433449492552) (lf 12819226791) (lf 12819226791)) (node (lf 104576584816600607743361050) (lf 138000118513706) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440925)) (node (node (lf 100615582834835) (lf 918834384642424884) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 747685508200841224) (lf 59930162274341) (lf 59930162274341)) (lf 3277151)) (node (node (lf 14966579355) (lf 7822320307239519846454) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 1130507969470382092) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911023) (lf 1071944682177413140) (lf 16040911023) (lf 16040911023)) (lf 1026904284635398168))) (node (node (node (lf 872488965) (lf 1116992771199516712) (lf 872488965) (lf 872488965)) (node (lf 95669055742114) (lf 1026932871938015296) (lf 95669055742114) (lf 95669055742114)) (node (lf 1728659) (lf 138001461280830) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 855785095410728998) (lf 2105533) (lf 2105533))) (node (node (lf 3288473609) (lf 8043600165833586163756) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 8412724216084984234060) (lf 3557187603) (lf 3557187603)) (node (lf 6510321749) (lf 104465953677374) (lf 6510321749) (lf 6510321749)) (lf 3309867)) (node (node (lf 84122774184073) (lf 125351036977204) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244535) (lf 138002266234954) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 882780299661443080) (lf 61029808365607) (lf 61029808365607)) (lf 3391851)) (node (node (lf 2886000675) (lf 954863183674900534) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 1103475377126588436) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 693636811892932630) (lf 811091) (lf 811091)) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 918844280247222312) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 15033172032) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 1130500274499485732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326211) (lf 101166881636400) (lf 3326211) (lf 3326211))) (node (node (lf 12013707411) (lf 7527172396562072010796) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 9150566961834990714964) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576312652513787934) (lf 134702925938750) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3391803)) (node (node (lf 3959676955) (lf 13690830900) (lf 3959676955) (lf 3959676955)) (node (lf 21475369008) (lf 1103478674856214536) (lf 21475369008) (lf 21475369008)) (node (lf 66527500738601) (lf 666609717644263436) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)) (node (node (lf 55528894341157) (lf 1116992771199942710) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 134700913049622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 738678310154043418) (lf 1859795) (lf 1859795)) (lf 8043699234030272217112))) (node (node (node (lf 900803498022609028) (lf 1035944469373550632) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719399) (lf 8412670170690432434248) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 138001058676774) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 909831584239665214) (lf 3260687) (lf 3260687))) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 136353669906516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 16442523736) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195211)) (node (node (lf 156136825372684) (lf 15435874356) (lf 156136825372684) (lf 156136825372684)) (node (lf 55530505183301) (lf 666609718516678668) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742797) (lf 101164465848332) (lf 7315742797) (lf 7315742797)) (lf 119852807651339)) (node (node (lf 100617059360931) (lf 7822338323837052616762) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939107644646129676) (lf 1130534358420930582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712130791) (lf 792724804620124198) (lf 16712130791) (lf 16712130791)) (lf 9150593950447406153752)))) (node (node (node (node (lf 286739) (lf 116553870114856) (lf 286739) (lf 286739)) (node (lf 10920940892388331929608) (lf 12483117114) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1843345) (lf 137999716450340) (lf 1843345) (lf 1843345)) (node (lf 2056411) (lf 828755800930730020) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 16643981352) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 1103486374122078256) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 12282175639) (lf 1035927976698888244) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 1035953265735155812) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 87970057879560) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 900819988146356278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 134699570364428) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941681) (lf 828755799856988180) (lf 1941681) (lf 1941681)) (lf 774702702281457688))) (node (node (node (lf 2483134469) (lf 981886979388424232) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 981901273039798336) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 138002266587210) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941725) (lf 999900283486847014) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 9150404810258172526636) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 138002266783818) (lf 761941) (lf 761941)) (lf 3244337)) (node (node (lf 101715094462601) (lf 918844280247222324) (lf 101715094462601) (lf 101715094462601)) (node (lf 11732412989545260630046) (lf 1130480481410842632) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007335) (lf 5682263784414951669772) (lf 15504007335) (lf 15504007335)) (lf 3162479)) (node (node (lf 15235063971) (lf 9150566945342316298294) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 1103486372243030036) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 738672808166719510) (lf 2023669) (lf 2023669)) (lf 7822257240352062128152))) (node (node (node (lf 188423) (lf 109958276907048) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 15301640256) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728663) (lf 1103492970386636836) (lf 1728663) (lf 1728663)) (node (lf 3178761) (lf 909831590682116158) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 9150485875051465343020) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1008922871877861460) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967070879) (lf 134703328460868) (lf 14967070879) (lf 14967070879)) (lf 3309887)) (node (node (lf 6107389979) (lf 1035944469373550644) (lf 6107389979) (lf 6107389979)) (node (lf 6644392003) (lf 1103486371437723656) (lf 6644392003) (lf 6644392003)) (node (lf 61030211084331) (lf 6272586616372495335436) (lf 61030211084331) (lf 61030211084331)) (lf 3219847)) (node (node (lf 94569074278532) (lf 918836583665762362) (lf 94569074278532) (lf 94569074278532)) (node (lf 13691871426) (lf 1130494776001740822) (lf 13691871426) (lf 13691871426)) (node (lf 2007157) (lf 747682206444732442) (lf 2007157) (lf 2007157)) (lf 8043735262827291246616))) (node (node (node (lf 106507) (lf 1008926169741606952) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 8265123239698251857992) (lf 4228243499) (lf 4228243499)) (node (lf 12691792317210304249880) (lf 134701315194918) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211543) (lf 1071967769371279434) (lf 3211543) (lf 3211543))) (node (node (lf 116558434312338) (lf 8412724198492798189612) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653868811560468630) (lf 1026940568922259546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181492323) (lf 134706147213416) (lf 7181492323) (lf 7181492323)) (lf 3342675)) (node (node (lf 2080595991) (lf 7379535399074901999670) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1130485979237498892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 1071933684510818316) (lf 7315497005) (lf 7315497005)) (lf 1008918473160097803)) (node (node (lf 126455515504802) (lf 9150503897146556252218) (lf 126455515504802) (lf 126455515504802)) (node (lf 13758980237) (lf 1130493676758532122) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 93469226500138) (lf 16577781943) (lf 16577781943)) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 126450682724392) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 981894675969933376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 138000119103530) (lf 6107586627) (lf 6107586627)) (node (lf 1711434936395595868) (lf 909828290805055524) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81605370723245044590002182) (lf 918828887084269612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 954875278302806092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029609626) (lf 1130514568956166192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 819742003801809042) (lf 954865381221548084) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9224227824150620029098) (lf 15301689444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099008066820260004) (lf 828755799051681800) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539297)) (node (node (lf 1008894837821472912) (lf 8043699250522946633782) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670170696942895236) (lf 1103512759985618956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 958547) (lf 909828289731313684) (lf 958547) (lf 958547)) (lf 837753097467363352))) (node (node (node (lf 4630814725) (lf 102261695397928) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1117009263874179136) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 138003608764510) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105593) (lf 999890383050309670) (lf 2105593) (lf 2105593))) (node (node (lf 11879587985) (lf 837764095804915756) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703204) (lf 125358016593996) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 16845832296) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 101715631349897) (lf 1117002666804314164) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844192414) (lf 1130488177992351752) (lf 105015844192414) (lf 105015844192414)) (node (lf 1108016365720846502) (lf 6272559594774731063308) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 12013887651) (lf 1008906379203444790) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1130514567077117972) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 855785094336987158) (lf 2007219) (lf 2007219)) (lf 954846689523925016))) (node (node (node (lf 79790579942186610048679940) (lf 1008918473160097832) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 16643981376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2023575) (lf 1130525563267301412) (lf 2023575) (lf 2023575)) (node (lf 3293449) (lf 107764488273988) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 8412634126500250615852) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1026937270387376212) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348696) (lf 138002265997386) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440961)) (node (node (lf 120409073868947) (lf 14630469684) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1130514566271811592) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 87970326183948) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 1035930175722225722) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 134702523662358) (lf 1679437) (lf 1679437)) (node (lf 958517) (lf 101165405372442) (lf 958517) (lf 958517)) (lf 954846691000483864))) (node (node (node (lf 1155085) (lf 1026943867054456872) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8412724213885960978504) (lf 7449600047) (lf 7449600047)) (node (lf 52233044189211) (lf 1130534359494672422) (lf 52233044189211) (lf 52233044189211)) (lf 3326231)) (node (node (lf 1237015) (lf 1026915280154820652) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 126458467762266) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504007363) (lf 630578720528236552) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 6375596055) (lf 8486340043499488362550) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 137999447851020) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 720660612706942996) (lf 15906676941) (lf 15906676941)) (lf 15301640203)) (node (node (lf 26940786663461) (lf 9150539925943575281722) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480269) (lf 134702523695130) (lf 15906480269) (lf 15906480269)) (node (lf 13872496543863466164312) (lf 104465953980478) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 837764092583575592)))) (node (node (node (node (lf 1597587) (lf 837769590141796392) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 1117002666804314176) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 12349341819) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 999889283538681892) (lf 2056381) (lf 2056381))) (node (node (lf 11678236816) (lf 1116987273641361452) (lf 11678236816) (lf 11678236816)) (node (lf 97318457409680) (lf 8412697194487219961932) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321755) (lf 134701986414640) (lf 6510321755) (lf 6510321755)) (lf 3162411)) (node (node (lf 48929945346057) (lf 12482723892) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227823600260169882) (lf 16643981418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 101164197281800) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 123156108083344) (lf 9150503894947532996662) (lf 123156108083344) (lf 123156108083344)) (node (lf 1892553) (lf 1130488178797658132) (lf 1892553) (lf 1892553)) (node (lf 974899) (lf 882786896731209748) (lf 974899) (lf 974899)) (lf 1026904284635496472))) (node (node (node (lf 13221568645) (lf 125351036977192) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 1117012562409111616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 117112149942421) (lf 138004682506350) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 909820589123387434) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 1026915279751872556) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 136353133035596) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130514569895690302) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 828746454143238280) (lf 1026932871938015284) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028272) (lf 1103473177297993736) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755017) (lf 7231790286609372577804) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 55528894275619) (lf 9150611981338590085174) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979639883) (lf 134700107366420) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 8191210135125922136086) (lf 2023603) (lf 2023603)) (lf 8265042148516679974936))) (node (node (node (lf 79791760605869320014209030) (lf 1117004865827602472) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 918844282260521032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 1130496976098770982) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 122058139484248) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 112161729380396) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 9150621005030519259220) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 138002266128458) (lf 17248821471) (lf 17248821471)) (lf 3178821)) (node (node (lf 119859250946194) (lf 125351439925300) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161633475) (lf 134699302060040) (lf 14161633475) (lf 14161633475)) (node (lf 109412288167125515646877738) (lf 828755799320117260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 7527172404258653405242) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 134700241453078) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 999883785980543002) (lf 2023543) (lf 2023543)) (lf 9150566928849641881624))) (node (node (node (lf 112711552868493) (lf 1035953265466703912) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8486529204579442917448) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 1103489672254357546) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10256632912558071889926) (lf 1116987273641803820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 1026943867457142880) (lf 1531963) (lf 1531963)) (node (lf 59930430972003) (lf 828744803935240200) (lf 59930430972003) (lf 59930430972003)) (lf 3391835)) (node (node (lf 12819112095) (lf 900819985864589366) (lf 12819112095) (lf 12819112095)) (node (lf 125907840344261) (lf 1103475376589717516) (lf 125907840344261) (lf 125907840344261)) (node (lf 1648378493627318318) (lf 855771900063236116) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 837753097467265048)) (node (node (lf 57727649128487) (lf 9150566947541339553850) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (node (lf 140754200477940) (lf 12349341800) (lf 140754200477940) (lf 140754200477940)) (lf 954857684640038952))))) (node (node (node (node (node (lf 286725) (lf 102258474123304) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 1035930175990972474) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679505) (lf 137999044902938) (lf 1679505) (lf 1679505)) (node (lf 1007723) (lf 10738270296) (lf 1007723) (lf 1007723))) (node (node (lf 112161729937549) (lf 15435874344) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350171) (lf 1130525563669954602) (lf 122610379350171) (lf 122610379350171)) (lf 3490077)) (node (node (lf 10268893331) (lf 954863182198259764) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 1117015860944126048) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 792721504474628104) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293535)) (node (node (lf 12819095703) (lf 8043681236124437119030) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 1103489670241091596) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040902830) (lf 828752501322055700) (lf 16040902830) (lf 16040902830)) (lf 1035911484024356888))) (node (node (node (lf 1409359877) (lf 12214255656) (lf 1409359877) (lf 1409359877)) (node (lf 102266259734699) (lf 112157300195392) (lf 102266259734699) (lf 102266259734699)) (node (lf 14698569923) (lf 134703329050692) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 882806693175001126) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 8264961094718503436332) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8486511192379956658252) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 138001461477438) (lf 6510321741) (lf 6510321741)) (lf 3457325)) (node (node (lf 101715094462613) (lf 7114063924) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244527) (lf 138003608412254) (lf 35738356244527) (lf 35738356244527)) (node (lf 65428391780391) (lf 909801897425715208) (lf 65428391780391) (lf 65428391780391)) (lf 3441003)) (node (node (lf 11208532131) (lf 9150539923744552026166) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1103478675661520916) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 8191048005539336503318) (lf 811059) (lf 811059)) (lf 837753097870065688))) (node (node (node (lf 13221666949) (lf 954873077803057192) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 1035953265466703936) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 134702523777060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 101166881767472) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 7822320301741961707564) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 119860995244116) (lf 65425170161703) (lf 65425170161703)) (node (lf 1576312102422429726) (lf 138001460822078) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211583)) (node (node (lf 6107160603) (lf 981901273039798324) (lf 6107160603) (lf 6107160603)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 57731139051561) (lf 8781316788803793485836) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 12214681654) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 137999447932950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 101165808435226) (lf 1859763) (lf 1859763)) (lf 8412634115505134338072))) (node (node (node (lf 109960827576452) (lf 116555346772008) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 954873079279550536) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 1130507971215212582) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 999903577189843006) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235077) (lf 8265123224305089069100) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 8486511200076538052698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859683) (lf 138004682096728) (lf 1859683) (lf 1859683)) (lf 3391821)) (node (node (lf 1279072873453092876) (lf 868404) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55531042054213) (lf 1103463281961631756) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742765) (lf 909804096448970764) (lf 7315742765) (lf 7315742765)) (lf 837769590141796359)) (node (node (lf 127005875298467) (lf 8265060181606887161914) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285601103884) (lf 134700913082394) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2040055) (lf 101166211137574) (lf 2040055) (lf 2040055)) (lf 123155503644696)))) (node (node (node (node (lf 548883) (lf 119852807651368) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (node (lf 123158994157712) (lf 134701315784742) (lf 123158994157712) (lf 123158994157712)) (node (lf 2056379) (lf 765702102512386084) (lf 2056379) (lf 2056379))) (node (node (lf 647185) (lf 819749693805723692) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 8265096220299510841420) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410684874907) (lf 1130507971886301232) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 10671546515) (lf 1116992771199516724) (lf 10671546515) (lf 10671546515)) (node (lf 103916399583387) (lf 9150621013826612281444) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304034852) (lf 828752500516749320) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440993)) (node (node (lf 123705863954585) (lf 9150485880549023481910) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 1103503963892465676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2105521) (lf 765693306419363860) (lf 2105521) (lf 2105521)) (lf 7527046284777389129752))) (node (node (node (lf 4630618117) (lf 1008908577555300392) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1008922871206674496) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076869) (lf 16442982488) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941693) (lf 101166210678822) (lf 1941693) (lf 1941693))) (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 761933) (lf 16443179096) (lf 761933) (lf 761933)) (lf 3309873)) (node (node (lf 88520954912905) (lf 954873077803057204) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911309487) (lf 1103463281693196296) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577847527) (lf 720657313635139596) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 1130507970007253012) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 828753600967917590) (lf 2056437) (lf 2056437)) (lf 8412553050711841521688))) (node (node (node (lf 319495) (lf 1117002666804314152) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 15435874368) (lf 97318390243469) (lf 97318390243469)) (node (lf 2023647) (lf 1130514568150859812) (lf 2023647) (lf 2023647)) (node (lf 3211529) (lf 104465953390654) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 109962706092076) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 9150593983432754987092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 1130525565414785092) (lf 123160269373598) (lf 123160269373598)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1614019) (lf 1130507969201946632) (lf 1614019) (lf 1614019)) (node (lf 59930565173291) (lf 693631314334793740) (lf 59930565173291) (lf 59930565173291)) (lf 3375485)) (node (node (lf 125355869642914) (lf 954865381221597242) (lf 125355869642914) (lf 125355869642914)) (node (lf 14631403723) (lf 1130496975025029142) (lf 14631403723) (lf 14631403723)) (node (lf 991349) (lf 765696604954247194) (lf 991349) (lf 991349)) (lf 8265096191712208519192))) (node (node (node (lf 221195) (lf 119853881704488) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8412697192288196706376) (lf 7449468971) (lf 7449468971)) (node (lf 12691900407449987383320) (lf 137999850078246) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227927) (lf 1071978764487606360) (lf 3227927) (lf 3227927))) (node (node (lf 954846693886673028) (lf 1008900881645305900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 9150612001129799385178) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 4228112411) (lf 8043618185729653817398) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 1103466580496564236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 720658413683654676) (lf 1941733) (lf 1941733)) (lf 14227767307)) (node (node (lf 126456052375714) (lf 112162668904506) (lf 126456052375714) (lf 126456052375714)) (node (lf 15906480325) (lf 1130494776270176282) (lf 15906480325) (lf 15906480325)) (node (lf 2023607) (lf 101166882226224) (lf 2023607) (lf 2023607)) (lf 1116976278525526040)))) (node (node (node (node (lf 1335429) (lf 7113965608) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 1008916274136809536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12470404363979179180050) (lf 134701986873392) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2105595) (lf 101166076461092) (lf 2105595) (lf 2105595))) (node (node (lf 1302673) (lf 954857684640104492) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 9150539935839179931724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224362949183415074970) (lf 134701986283568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 1253401) (lf 981886979388424244) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 136354743648356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099004218327990436) (lf 765686709349597192) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391845)) (node (node (lf 123156108132504) (lf 8265060179407863906358) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670172895966150788) (lf 1130534357749841932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007735) (lf 101165002588180) (lf 1007735) (lf 1007735)) (lf 83567179104280))) (node (node (node (lf 9463472261) (lf 1116994970222805032) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 14227767360) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726248130400632852) (lf 16442982504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018081) (lf 792726998811541546) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319057) (lf 9150422824656682041388) (lf 1319057) (lf 1319057)) (node (lf 1387172460461703188) (lf 1035940071595622476) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305045) (lf 138004682702958) (lf 15101305045) (lf 15101305045)) (lf 3473717)) (node (node (lf 6789122479188201341064) (lf 13422362676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015844126878) (lf 134700912934920) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045)) (lf 3359091)) (node (node (lf 15235113123) (lf 9150593966940080570422) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 134700107235348) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 909828289865531414) (lf 2056439) (lf 2056439)) (lf 10201071640))) (node (node (node (lf 79791760533807327459983364) (lf 1026932871938015272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 8043699260418551283784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135254830104726) (lf 134701181108260) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326217) (lf 107764488405060) (lf 3326217) (lf 3326217))) (node (node (lf 3556941843) (lf 8486421102795223040044) (lf 3556941843) (lf 3556941843)) (node (lf 101717107957911) (lf 9150611997831264501844) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520556818524) (lf 1103503968053215306) (lf 193520556818524) (lf 193520556818524)) (lf 3506497)) (node (node (lf 102265185853586) (lf 1026943867054456884) (lf 102265185853586) (lf 102265185853586)) (node (lf 1663171) (lf 134699301928968) (lf 1663171) (lf 1663171)) (node (lf 58830516477995) (lf 738667310608580620) (lf 58830516477995) (lf 58830516477995)) (lf 3473789)) (node (node (lf 125355869642884) (lf 102261695447098) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710789) (lf 1130507970141470742) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040053) (lf 855768597501820954) (lf 2040053) (lf 2040053)) (lf 9150539907251877609496))) (node (node (node (lf 24740152582149) (lf 1035951066443415592) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702699) (lf 1008916274808094792) (lf 11879702699) (lf 11879702699)) (node (lf 51133398212635) (lf 1130500274902138922) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 30238650343447) (lf 9150611975841031946284) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 14630600794) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504007331) (lf 720657313366704136) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 6375858207) (lf 837769593363054646) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 1103472078054785036) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 693635712381304852) (lf 15906676909) (lf 15906676909)) (lf 15435874315)) (node (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 138001058578458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583272) (lf 107764488863812) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94562295316520)))) (node (node (node (node (lf 1597603) (lf 954863182198259752) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 13422362688) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 16845832352) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 90166933520420) (lf 2105589) (lf 2105589))) (node (node (lf 1187857) (lf 11543150636) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 981896876067078220) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 138000521297968) (lf 6241869909) (lf 6241869909)) (lf 3195179)) (node (node (lf 48929945329673) (lf 109955995140148) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 137999045009434) (lf 12685107373) (lf 12685107373)) (node (lf 57731273482279) (lf 101164197412872) (lf 57731273482279) (lf 57731273482279)) (lf 3539301)) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 1892547) (lf 134700913033236) (lf 1892547) (lf 1892547)) (node (lf 1007715) (lf 909808494495481876) (lf 1007715) (lf 1007715)) (lf 1116976278525083672))) (node (node (node (lf 10000375941) (lf 126450682822696) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 14630469696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330671253) (lf 1103475378200330276) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 909820590197129258) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 94565114052652) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8265123246295321624660) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756454942) (lf 134702925807678) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 828750302635278472) (lf 1035940071326974004) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 175926223028272) (lf 1130494775062216712) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500754985) (lf 7453151215494289850380) (lf 66527500754985) (lf 66527500754985)) (lf 3408249)) (node (node (lf 29140078370853) (lf 125356540198966) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607107) (lf 137998642249748) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 909809594007109654) (lf 2056419) (lf 2056419)) (lf 9150485864056349065240))) (node (node (node (lf 84122371432581) (lf 981901273039798312) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 9150503904843137646664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 1103478676869480486) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 12348883032) (lf 3162383) (lf 3162383))) (node (node (lf 3556941829) (lf 8412670155297269645356) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321377) (lf 1103512764146368586) (lf 15101321377) (lf 15101321377)) (lf 3195205)) (node (node (lf 981886983952621714) (lf 1117018059967332404) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15235375299) (lf 137997836943368) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176132714901618730) (lf 765688908372852748) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 10200743947)) (node (node (lf 88859811084653856798556166) (lf 8412616119798322495546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1130525562327777302) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 792723705108496420) (lf 8121147495) (lf 8121147495)) (lf 119856968712216))) (node (node (node (lf 112711552835717) (lf 125351439925288) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1026930673317609544) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1103492970789290026) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 10256632915856673923078) (lf 11543593004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576050203) (lf 9150612004428334268512) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930430971973) (lf 675614716802023432) (lf 59930430971973) (lf 59930430971973)) (lf 3473755)) (node (node (lf 14966595743) (lf 1116992771199598646) (lf 14966595743) (lf 14966595743)) (node (lf 112713432342661) (lf 1130496974353940492) (lf 112713432342661) (lf 112713432342661)) (node (lf 13503516619794991923246) (lf 909815095591780372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900803493189976088)) (node (node (lf 57727112241161) (lf 119859250413626) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101173961) (lf 1130514567479771162) (lf 15101173961) (lf 15101173961)) (node (lf 1153058410315284664) (lf 104464342777918) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981879282806915112))))) (node (node (node (node (node (lf 155659) (lf 4295393320) (lf 155659) (lf 155659)) (node (lf 10920688686960707141640) (lf 126456320278586) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1843401) (lf 1130534358689366042) (lf 1843401) (lf 1843401)) (node (lf 1007707) (lf 130852622024792) (lf 1007707) (lf 1007707))) (node (node (lf 112161729912964) (lf 136347495776296) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040583343) (lf 1117002666804592712) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066955) (lf 138000118644778) (lf 122610245066955) (lf 122610245066955)) (lf 3522845)) (node (node (lf 100615985504407) (lf 1008906378532012084) (lf 100615985504407) (lf 100615985504407)) (node (lf 105016045559979) (lf 15033253984) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076773038304280612) (lf 101165808287752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3318163)) (node (node (lf 14966579351) (lf 8265042165009354391606) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1103492968776024076) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105583) (lf 738671708655091732) (lf 2105583) (lf 2105583)) (lf 83569997578264))) (node (node (node (lf 2483101701) (lf 102258876825640) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508770) (lf 1117004865827602496) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 138001863934020) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 909828290939273254) (lf 2007261) (lf 2007261))) (node (node (lf 10805715085) (lf 8412535047308448284716) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1008918473831350348) (lf 12550856883) (lf 12550856883)) (node (lf 794717) (lf 134703329247300) (lf 794717) (lf 794717)) (lf 3178801)) (node (node (lf 88520954929289) (lf 136347495432244) (lf 88520954929289) (lf 88520954929289)) (node (lf 96111964126363120197550110) (lf 16442679400) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238713586335782) (lf 999873890375893000) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457387)) (node (node (lf 11476967587) (lf 116560447045686) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1130500273425743892) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 101165808402454) (lf 679987) (lf 679987)) (lf 7379535382582227583000))) (node (node (node (lf 13221798021) (lf 1026930672914726952) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 125351439925312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653250196) (lf 1103486373316771876) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3514795) (lf 909823887658270768) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 8265042159511796252716) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 8412724220483030745172) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101321435) (lf 1130534361105285182) (lf 15101321435) (lf 15101321435)) (lf 3244351)) (node (node (lf 3959644179) (lf 1008922871206674484) (lf 3959644179) (lf 3959644179)) (node (lf 5570601027) (lf 134702523547656) (lf 5570601027) (lf 5570601027)) (node (lf 66527500509225) (lf 675616915825278988) (lf 66527500509225) (lf 66527500509225)) (lf 3539321)) (node (node (lf 125905692565667) (lf 136351656640566) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1103472078725873686) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 87971265708058) (lf 1728691) (lf 1728691)) (lf 9150503878454858579992))) (node (node (node (lf 109961364447364) (lf 1117009263874179112) (lf 109961364447364) (lf 109961364447364)) (node (lf 7449485359) (lf 9150539933640156676168) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 1103489671985922086) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 999906875724726340) (lf 3195157) (lf 3195157))) (node (node (lf 83572884127876) (lf 981879283881033772) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076626847213796245654) (lf 9150593986731289870426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 138003608305758) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 156136825323532) (lf 16643981364) (lf 156136825323532) (lf 156136825323532)) (node (lf 55531042086981) (lf 666609718919331852) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693645) (lf 909804097522712588) (lf 7315693645) (lf 7315693645)) (lf 12482723847)) (node (node (lf 127005875364007) (lf 8412634134196832010298) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 137999447965722) (lf 13758980293) (lf 13758980293)) (node (lf 16712130743) (lf 91270203244582) (lf 16712130743) (lf 16712130743)) (lf 8486529178191163850776)))) (node (node (node (node (lf 548899) (lf 123151745187880) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 918844280247222336) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 137999850668070) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 828759099465662500) (lf 1007725) (lf 1007725))) (node (node (lf 385055) (lf 837764092583641132) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 8412670172889455689804) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029675210) (lf 1103489672657010736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 12282159251) (lf 12214255668) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909316706469) (lf 738665111585325064) (lf 125909316706469) (lf 125909316706469)) (lf 3490145)) (node (node (lf 123705863905425) (lf 109963377180726) (lf 123705863905425) (lf 123705863905425)) (node (lf 7822338331541218279556) (lf 1130525561656688652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140753462198448) (lf 792714904183635988) (lf 140753462198448) (lf 140753462198448)) (lf 7822194189957278826520))) (node (node (node (lf 2483200005) (lf 1026922976333217832) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 1026937269984591936) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076821) (lf 16845635672) (lf 51133264076821) (lf 51133264076821)) (node (lf 1810621) (lf 1071957877524906022) (lf 1810621) (lf 1810621))) (node (node (lf 11879456905) (lf 7527109346167288709164) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1026932872340865100) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 138003608961118) (lf 15101305051) (lf 15101305051)) (lf 3375413)) (node (node (lf 101715631349909) (lf 1008916274136809524) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911309471) (lf 1103464381204840456) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015)) (lf 3309935)) (node (node (lf 12013854883) (lf 8412724203990356328502) (lf 12013854883) (lf 12013854883)) (node (lf 1646729) (lf 1103489670777962516) (lf 1646729) (lf 1646729)) (node (lf 2007267) (lf 765694405930991638) (lf 2007267) (lf 2007267)) (lf 8486340027006813945880))) (node (node (node (lf 1122313) (lf 13422362664) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 136347495776320) (lf 103915728511117) (lf 103915728511117)) (node (lf 1826967) (lf 134701180977188) (lf 1826967) (lf 1826967)) (node (lf 3227913) (lf 104465953521726) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 7822338316140471222316) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 123159530176596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 134703328591940) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 102815008776339) (lf 14227767348) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1103489669972656136) (lf 13624713411) (lf 13624713411)) (node (lf 59930564976683) (lf 738678309214519308) (lf 59930564976683) (lf 59930564976683)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 981886979388473402) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 1103478675795738646) (lf 119860459299010) (lf 119860459299010)) (node (lf 958565) (lf 792718202718519322) (lf 958565) (lf 958565)) (lf 8412670144302153367576))) (node (node (node (lf 352267) (lf 1117012562409111592) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 9150566955237920948296) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 1130525563401519142) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 116558232961156) (lf 9150593961442522431532) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416630936) (lf 125358956118106) (lf 12416630936) (lf 12416630936)) (node (lf 15369789635) (lf 720652915320127496) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 6375596059) (lf 8264979114614571089974) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 1130488178260787212) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941709) (lf 828744804740546580) (lf 1941709) (lf 1941709)) (lf 14630469639)) (node (node (lf 126456052433063) (lf 8043735281518988918842) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758931085) (lf 1130496975293464602) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 96767761383472) (lf 2039929) (lf 2039929)) (lf 10201415704)))) (node (node (node (node (lf 1597573) (lf 136347495333928) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1026930672914726976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1745107) (lf 138000521756720) (lf 1745107) (lf 1745107)) (node (lf 2056429) (lf 1071957877390688292) (lf 2056429) (lf 2056429))) (node (node (lf 1433745) (lf 1026915279751774252) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 116561923440716) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956382669815962) (lf 138000521166896) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408169)) (node (node (lf 13745439023113) (lf 102261695397940) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 15435907174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 828759097586614280) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424613)) (node (node (lf 123156108132496) (lf 8412634131997808754742) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172896167501956) (lf 1103464382010146836) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 1071957876316946452) (lf 974947) (lf 974947)) (lf 918817891967991832))) (node (node (node (lf 10000343173) (lf 12482723880) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1008926169741606976) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726246480931749908) (lf 16845635688) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105569) (lf 101166479114282) (lf 2105569) (lf 2105569))) (node (node (lf 1450129) (lf 102266124582956) (lf 1450129) (lf 1450129)) (node (lf 11363716796102272647188) (lf 1117004865827848268) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 1103489673596534846) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 720660063086346376) (lf 954875276826345524) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015575691422) (lf 137999447818248) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273498697) (lf 828743704692031500) (lf 57731273498697) (lf 57731273498697)) (lf 3391859)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1103503964429336596) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 101165136805910) (lf 2023651) (lf 2023651)) (lf 7822320290746845429784))) (node (node (node (lf 79791760605864921497911300) (lf 1035940071326973992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 8265060189303468556360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 1103512761596231716) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 111063023157322) (lf 3178765) (lf 3178765))) (node (node (lf 3556974613) (lf 918828889097732140) (lf 3556974613) (lf 3556974613)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556802136) (lf 1130525565817438282) (lf 193520556802136) (lf 193520556802136)) (lf 3522881)) (node (node (lf 119857371898002) (lf 1117015860944044084) (lf 119857371898002) (lf 119857371898002)) (node (lf 1728707) (lf 137997836812296) (lf 1728707) (lf 1728707)) (node (lf 109412288176133265261609034) (lf 828753600296828940) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557)) (node (node (lf 1368103) (lf 1116994970222854202) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1103489670912180246) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 8191210137324945391642) (lf 2007269) (lf 2007269)) (lf 116558433779736))) (node (node (node (lf 5167751181) (lf 1117015860944044072) (lf 5167751181) (lf 5167751181)) (node (lf 11879702695) (lf 9150593976835685220424) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 138001058709546) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 125355869110316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136351858475160) (lf 136354072559706) (lf 136351858475160) (lf 136351858475160)) (node (lf 1035953273856082082) (lf 828743704423596040) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342681)) (node (node (lf 10805829787) (lf 9150422830154240180278) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 1130493675819008012) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 738678309751390228) (lf 15906480301) (lf 15906480301)) (lf 868363)) (node (node (lf 57727112241189) (lf 8265123232001670463546) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989323) (lf 1130507970409906202) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583256) (lf 111063023747146) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900814488306286632)))) (node (node (node (node (lf 106663500726404) (lf 1008906378532012072) (lf 106663500726404) (lf 106663500726404)) (node (lf 102816082649251) (lf 954875276826345536) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794259) (lf 134702926397502) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 828755801064947750) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 7379517379178834346028) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 6241869901) (lf 1130534360165761072) (lf 6241869901) (lf 6241869901)) (lf 3244331)) (node (node (lf 1261056275853246472) (lf 116553870213172) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685099180) (lf 16442982523) (lf 12685099180) (lf 12685099180)) (node (lf 61029942616103) (lf 1071957875511640072) (lf 61029942616103) (lf 61029942616103)) (lf 3457383)) (node (node (lf 2617548835) (lf 8265096208204882935862) (lf 2617548835) (lf 2617548835)) (node (lf 15436677314) (lf 137999447916564) (lf 15436677314) (lf 15436677314)) (node (lf 1007699) (lf 999880487445659668) (lf 1007699) (lf 1007699)) (lf 10200973336))) (node (node (node (lf 11074117765) (lf 136347495432232) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 123152416636992) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364932) (lf 1130496975964553252) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293443) (lf 999892582073565226) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 1116987273641459756) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 8412697198885266473044) (lf 34638307680279) (lf 34638307680279)) (node (lf 1576312652513886238) (lf 138001460691006) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3424567)) (node (node (lf 828750302635262088) (lf 112157300195380) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 21475369022) (lf 1103475376321282056) (lf 21475369022) (lf 21475369022)) (node (lf 57731273269289) (lf 666609716570521612) (lf 57731273269289) (lf 57731273269289)) (lf 3424633)) (node (node (lf 55528357437477) (lf 1035927976967716918) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 1103512760522489876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 999881586957287446) (lf 2056403) (lf 2056403)) (lf 109961363914776))) (node (node (node (lf 110511187370117) (lf 1008922871206674472) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 48933972287513) (lf 1130500274633703462) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 130854232637528) (lf 3211535) (lf 3211535))) (node (node (lf 5704687637) (lf 954857686116761644) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669463) (lf 1117009263874359380) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304993) (lf 1130534361910591562) (lf 15101304993) (lf 15101304993)) (lf 3342661)) (node (node (lf 1812111373) (lf 15301640244) (lf 1812111373) (lf 1812111373)) (node (lf 1613893) (lf 1103512759717183496) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 792710506137124876) (lf 1941613) (lf 1941613)) (lf 837764092583575559)) (node (node (lf 88859811120685952419553286) (lf 900822187169611834) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285601153092) (lf 134700241584150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8121147447) (lf 101166076919844) (lf 8121147447) (lf 8121147447)) (lf 8412724187497681911832))) (node (node (node (lf 94567664820356) (lf 1117018059967332392) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819226795) (lf 9150611991234194735176) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961290) (lf 1130514568553513002) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375389)) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 125359358771296) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930430971941) (lf 720660611901636616) (lf 59930430971941) (lf 59930430971941)) (lf 3490139)) (node (node (lf 10671579287) (lf 12214337590) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 1130500272888872972) (lf 125908377215173) (lf 125908377215173)) (node (lf 1648378493627121710) (lf 87970863054868) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 954846689523728408)) (node (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679561) (lf 134700509888538) (lf 1679561) (lf 1679561)) (node (lf 136905708437688) (lf 107762877661252) (lf 136905708437688) (lf 136905708437688)) (lf 1026915279751708712))))))
set_option maxRecDepth 524288 in
private def p29260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c5fe4e979d2e2cca7dec60b1d193eee1fb8fa69f7308146024ee78ba63b9a7dbc0b100c130fe61f82870c1a0cd40c481851e253b9e1508ee69f3b3e745e24fb581ee02f405d8b9a9ea3024c7a8869c9f331d2434d4c3f85163e625bbcc3f16ee2df27d9c0a500c13ec63058f059d8a31fa31dc04d04ce024c330863b0d1e18347824faf8e721a3a7d6c0bd0d593e5e05180a1165530fe11b822f187d3cae5b98b9f02be2f9a327c7390c9d3c963058ec516a53c0e02681f91f2d3c067928f5d1e063cac3058bcb1e0205cc6078e8d18dd3c0e306806d00de2fb462d81811e053cae04e8f2b181d3c067ae8bcb1e0207547d482670c1a0cc415d86ac9f57012c07c4fa98c160fe47d3cec518d11ab602586ac9e57028c0508b3d1e562de2780c0b9017a3c02773c2b31dce0c0a7d2c75b0d813c067808bec9f47182c7624fa181462cda7cfc5d305663bcc2fa46a987fa066232cc6a90cb13e760b58be69f371a74354c6a905253e6630b86150b1d2dde1168b769d6f00dc75b4f97804a014a7cac74b0cb13c7678e82929d0716a43098e830e693e4e0558f3e9f231d2c34e4f8f809a3e127c6c65d0e92195a7c5c0a1046e0a4a7c4c66101253e1e0ce82289f0b068c0ee4f838c163cba7c0c60d0b8216d417383309e073c0c13f801904513dfe30583f91efb3b146494f7b8c160fec7468c849ebb3cc47ae4f799d8a2ff27bbc053000603da7bac0b501353dce32c86a98e961aa27aecf5d02f630727b8c7390cd93d761418f5c8d5b024c330863b0cda03fa320c6410d593dbe036806f17dd3db601f81ca9ed71d243344f69806a01fa7a1c04b1e853c6e02980931e36192a7b0c28305ae07a233dc72d0cf53d7e23d8c329e930eac1c84f318c1a0b5c1984cb584fe0cd20eac1d51ebe327a0eaccb503aa186c30b828b04aa09fc7a44cb59e6232d2782cf2105760cc277fc283066932d677f8f23180e3d840ea8247191232d47928be302d63c12799cf330d153bfe7b081d5049a327c01f8eff18e607e45b08cb51d4230ea77fc283034a3bfc0f44f6782d603da7b2c28305cd3d8e3a4868a9ec307547ac8f5f9e9e30ea7aec60d06693d6e3a586769eb3186c30b860d04b2097413f8f549eaf09747aac1a704513d4e04986771ea31d2c32f4f4f82f63d363068f4b84f20cd20eac1d51e9330ec7a3c60d1e8b05ec19a4f43817a3d0604986610c7619b407c4f0183023c0a0eacf0103aa322404b8279193e08b41178c59172a3cfe01f807e9e7b02fc0894f3b8262018279cc66f0e5a1a4279bc0f700a63cd63348f338e92192a333c74b0ccd3c06798860d066a200c780828304f231cc64f81f3039a3162798c17b1875075630681d49e5f0fac1e64f059e5e02e405e8f049e5f012c3068331066a0aec12f828301fe31cc33881a303b63cb632086929e5704cc794c03500c11c8e3a887229e4f1a4c04986410cc93c7e306860b1e3d075613f8224839b073400a81d49e4b183416c83309e47183430581589e43068c0ed4f1f818e057278ec0930d4e3c6e3a4865c9e3300f403f4f178c160fdc78acec519bd3c0678083329e2716fc74c4f11834a07a2787c2831e1b06940f54f0b8c1a0194784c095012e0cd2783c017003a072a747c03b1d1d3c167818c068e9b1d343094f038c1a182c0ae4f019dfe185c2de85b50b5a14442998e929dff0b5c65a4efd85b21152199c60d06630ccc04c83309df717641bc84b9087d3b9e77386c09df317642fe41b1835e06c42e444d3894e134a77bc10b05cd3bd60a581609de71cf4358c7510d61191639f86450da60cf2778c0b5032d3bbe47a8eed8bda3bae2ea86330bf53ba6757801e8c931924367833e859b0cfc16686cf0d771d6c35d46b38d660cfc32286d29dcf1d6c3574ee5856a3ac63098eb10d6517de2e685f68ddf1a0c33ac7410ddd191e3238674839f010c0e746f98eb61be2771c0b305353b862ea85fa9dbf183418a8317055a088a76ec6831db71d043594ed98032006c27b422184fe088276bc27d04451c3639f87410e193b562eb85110c5610fa769c01300360e3a768c1a9034e3af2767c1a71d9b09fc1114245834e09141104ecb815e0182764c0c301cd3b1e1aa83c89d8b0d541e84ec390a22a542a18a8e9d83039c00c81d09d7f0a4c34587490d4d0c66306831d06313af630683189d7702542664eb98bca17fa75bc0ad025a018a75ac72d0cdd3ace30987171d631d043a94eaf835206ac2e44ead8bd20e7a755c5e50bf53aa60568179024e0642753c5b70b861152752c5e30bfd3a8e0568179024e064a750c0ad026601820cdc121017e03a20cac19b012a065245fc8bf063a275a300c5d50c013a7e04c81969d3b18345054e9b815e019274cc5b508a9138627084df0c61136e26d84d90c613a5e5a9847b16b13a5622a85e91d253a1e1a78e869d270eac748c34d073d3a3e05883b100c93a360be84dd09993a2e1d7839e9d1302c41d880629d0f0f9c1e44e858c260cf43a787510da111fe24f86070772158c23f86130df23a0e3ad874c9d030a041124e7f8b9a17d42838e7d8e7a1c563a887148d4b184c35287330ea939ee25b86309cf3181c24f83b9090539de06781569ceb17342ef85f69ce7106c20e801e9ce317342fb859b05650c0630482a506460c02737c1ad04fa07c22f9c5cd0be5) (q (ReplayFast.packedGroup 6 0x5e40c2860b1d8a20e2162c2c5057a3a0a41cc60b0c1a20e46114b21858205e40c2834b173e0264305860d0146027c5f38c23186630ec60b8b731ff23e0c609883998560ca617e855308f627e2160c34b05822e7c0b48099009218345e08bcb17ba01b4194900510722f3411481a7179207d45908be304e23e9c79380a3013e2dac5e84fa78a3e2f82590c2c1173e2f041a58bdd0c1a026441c8bcd04522f2c0d38bc903ea4014194806d02d201242c2851b1f9e3c9c1378b209e4f3c9c0ee483985820d2c5ee900517960ca45cf8bc100da05a404c804904d23e9c5f185850a3620e40ee86930e0e19940498fcf814616245e84fa785820d2c5ee8b9f1782182c7d18bd91f4311ec7c3c55315e92c865ea8f47178920e60fe8be086970b040c3817d17890ca604c860d033a068c1148bcc858317042da80f31f4e0b041a5832105d60b0c41c8b21065130de30583f9201d2c863069031029625a2194c26f173e05a404c8fcf0d1e1ce43638328907307f461b817d205a40e21a5cfa70696402c5cf834b17ee026419d903b0582182c7628cbb08f620e231fc2710092028c804434b81323e9c5cf8f4717ce40d47c343498452304a160cb9f013240dc19d82c117ee3d1c5f3433b82fa062461142c1a06e3e9c04c82c103fa33147a38c3685830264079903720763e9c7c3903f0582098c138902120010b261cf83a100ad0b0681f82c905823f4405e80490692077434987071f4632ec1fb833a8693026428d8585198e147c662433b964201b40b480490c06199431f809301463e8419d80110da20d241a587378ea21cdc2d4503f9fa202f40b48049207e40f40ed503f84c609c464690218b12331a7c3cfa7013218347a3833105763e1c13182712042305a7c3c049017a05a47c3903d8d261c1c33880fea07733047a38c32a06f3e9c0798b9f0b8216d419082c305d640b48199037104a40e60fe8ce6a06f0b0c137817d017a05a402480ff0cde1cb43488f87206b07f461b5033980605f45f3502d897603cc7894fa781e62e7c04c860b0b8216d45f68c0f1e8e05f41758c6518de40b47d390118c161834808832313f940b6607817d18de02645cf8bed0c1618348168c5b045200741e88c6908f640c63058a3ca05b303c0be8c6f01323d1c6328b9f17da182c30682fd139e3e9e23d8fa6a04f000c07c502383f232760fe8c9ca02f01240fa802700a5401e17e8326a007193c3554fa1812a0084011802917063e8465c4fd1813218340ce81a31fa13e861f78080973f400c04c8e99205a3e848138b9e9f43182c03780711e092e7e74c8177182605dc78f8b9f1f42405c803818102d20264024860b0c1a056c00c80b901ee19bc3968663012609ac13681eb0a5e331a7d0c177009e3e8404f9023182d40be13582611919408e0a08c0502ee2dcc7c19023185540b60bb8183186540ae04c83f9202a33a280bd0172007400c0bb8c0ea053012401483a700a93eee3058fbaa04f0fec80a8f16a04b09cc64450238aa640862c48c3aa037185430b852f0b1d405e80b901aa03f182c80ecec51975406e15d81770132182c0f4801d07a230aa80bce99028230140bb90170aa6304a80cc0991e21405e0bb80991876405629785849f0f02643068f2103b63dde7c38c129e6f01247bb87070d26076c00580051e6d3dde02486530ce23dda809c3fb1e2d400e80990031e3e06042e085b503ae0bac412501383fa05dc61b50118c1626b2807cec51855403639686c8a007400c803500b83fa3312804c0930cba1d243538294a00f3c7c0bb8bc496d73fe45b550058c160fdc7628bd8a00705dc0c082c31845400664682c317a13ffe33282110d471c1c3514ffd8c1a310c7aa8c749ff73fec6034ff3834e3fca7fdc2fd19113fe6306824304493e367c680929fef00fc12381a703953fd663a82fd19193fce306823f044d3f560d28f60985f3f546174ff182be2e0a7f7c64f0cb53fb605e80f69fd70bf41084fe98c1a3f8e0c08f4a9f9b01bc1084fc3851a0d0a602c6691f8630127e0c61b0c2e18347dcc25d04b63ed613a82289d3318347f24c058cd2013c6028f1f1f8204da361c7510d85301633487ef1e3e2e7e5e281171f822e7a5cdc17d032d1f4e054824d053519a63348b9b0b5a16d430a85fb17ea0be40978be68cd33a6415d888901a61f4c08a8bf517ce04a40998bc11666300402580251fc62fdc7e681711f6a19a43a4864b1f722fc4059827705363fa402a809f16de09345f5820318093fa61d48c049fc70b5c7a78fe29e7f02a41268f3e9fcf1cfc36947d392ca034c30c85ad0b7e11043e94fe5835a09f41144fe397da07e45f847d381ae037c3e94fe18d460044383863e9fbf09dc0f44fdd8bea3f6e309873d0ea21d3a34cc7330d313f565e2811b166d3a667e583331faa2fdc305860d02b203cc2df81831d313c067808c5e8df71d4437d4fd98bbe17d416581fb06791b067b8869e8c931924360473f8e821cfa7ebc66501253f565fb8f1f17a91bb63a886ec9fa7174c15082b49fa308a463c4fcb9f963a727e7c04d0c1a3c840ed8f8717dd3f365f68bf70b8216d43068bc105d60b0c4ba8fcb938a0c8c5284fc985420aca7e3ccbb07f2331a19cc18106713f161d3802900ad3f0e0bb8f229e3f05fc78f4fc18c161834060815a9e33029c78c4fbf97de) (ReplayFast.packedGroup 6 0x403c65581290f62044c05f8cd3023a2eca028c321009217042da860d12f20cac17582e30d8e04a439c87b10d1e01440ed42c588f631a430682fd141615442a58b2308e611e40b786030cc61cb436482c5065530760948190973f08c4809806d02de2dbc12f804908f609d464980a31d3231a466f86650a3e336a332c0930cca1c1c397858096df11ec5cf469b81463074615468b98d2324c0fc863a8463182c7628231029601b466b868b04be09ec1428287050232646378cc1190a028c0d181f902da1a6c1dd8e9c8d3701240498f270cba146c3a48e930c9633347e28ce68d1708c40458f7518651486306808b066905260a4801084632dbc143903716de11cc23c847b029601b43058ec504611476051809f16fd08c6140828504f6097c0248603164631fc6498c690146068c0fc858319b63a4c6648029074e015c32587490d161a6c7c281db0422148428e82bd04610b1e1638092983b3d3c6494b6f88f6022c5b78b9f8116026c05a8c2a96df182c41c83cc8783186c30b860d044a08a404d81a7078120e6202809a878302ac12e42c78cc2193c02b408b973e0b1c051809f01162fc45b78f830b124062045c08b058305f40bc8f1281170b0460e82c7013e2dcc7c18c2b05823a6460983c11876154c305860d1846022c17e834513f2309c1db83ef13d1022e163809f16e63e0c61582c11d32304c1e08c3b0aa6028c60b808b173e3dbc611883905fa30cc0c38bc5017a3c1460581a5049a3db2782c049004e06847f0821687833ff4163c2c10132182c1638ec5202a4062163c2c7173e0b0474c8f6f02d2026402483c1204a05e40bd817d1e0a40ac049865f0cc61d2c39686770d3a1b8c38190150c163b1481d9039205a02f40a682fd1f0e32ea81ccbe32072331a81dcfb11f9e321281cc0bd05fa0532816cbd517b2003600683c4a04b0b041e08e99183a304c61190218c1618347d0c2fd13f90f061638b9f05823a647b781690132012430583c102f205ec0be90371e0a40d481580930cc61cb43648fa11d8a3c5480782fd0c06128478b8cd7164611e474e902106553c5e17e860d1e2d403e5ee847b17b13c56674847b1e293f465f183f917b13c16782826b04da40546634f059d3231e480a8fd087830f0481c8f0518750f06807818905823a6481c83c11fa240b21e0d00f2072052c5cf82c11d323dbc0b480950092182c049865f0e9619dc34e86e3204a3b1461d833b185600342a983c1042a0f4c03b822b010a2dca807cc330c1611ec807502b8c161624809902b16d53c563058f14a0730b0404c9014a06f182c6608ec508f632ea81acfb108f63212816cc7904da331a60ecf31183940961608e99182540862a58551057d407e05f80eea0330b0474c8b9f200b30147dfcfbf180d0f162a983c49fa309ac8124fa18b120b1a7bdcf31195d0b1e1638f7b191a05ec60b4f7b85823a641638c75173e2fc417e80990c1618347628c93202a327c78bc5531415003613582fd001a003c0a683bd042d0b1e1608099202a0b1a782c3f91ef50b1e1608e991eba0b245cf8f6f02d201243058fa1058e301c61d8ffb02f205f45f18ce9017a3c5c049865f0e9619dc0a6847b1e290b1e0248b9f05823d7474c82c91f42182c8028f050a96154c2a88f7b058e3de27bdc60b186e0fec7e842c785fa183430589fd173e0b0474c8f6f02d2012430180930cc61cb4364832b05763dec80c817902fa0b1c25082bf08f22daa80cce990c36185c30690191816095480ec22d116d0b1e7d18bd8857f0b1c15f8e829ef716b430585bd0c2e18342e78b23140640641e683d106ea145a782cf6f02d2182c6098bef1ef605f40498c850cc61cb43818fcf1e0940167b781690cd23f2c15d900518263dec0bc8fad9f5a2f32802c2fd1d393f460be8b6a9f433a64305833b17ee331c63c8cc11f42407a590c47b15e908c61188e828697197404942c9a05e099463c42c1858205e460782c102f20d2c61982c102f22e7c1648be68693182c1fb8f7885933f4459080990592161428d82c102f205a4024860b00da0d247fe8f2707ee403a7fec0a30b12305a1a4c0990c1a06740d183489fa30b040bc90349eef182c1fb901c96430b040bc8185164209bc6114b21858205e460742c985820614164863f8c7e09c41398c648c7f31cc1378cc685930b040bc8c3b16420b040c2834b173e182c31f8c6f1982300c1648c8505fa3ddc7d3c3f916d53dde1648c8503462e7c601806d02d2012430580930cbe1d2c34e82170aa62dae7628cd685932e7c601806d02d20264024860b0c1a08a400e819d034e0f446298cd703ea009c1fc82c88c7f2c8416081791fa22dac8028fa7181e02647bb863f03f207d47fe4f7782f202643068f768c7f0fec0b4804900da024c33087390d1e19743a486a7030a05e40ed82bb204218fc615847b2021408604c860d18f23234112900984560a4a31fc06d07f6182c51e863f08f6324a802c2c102f22e7c5f34b6b858205e45cf8b6b17cd3f461fd8b21173e182c7e88c0517da40147628fbea00b2e7c0b48099009218341148ff91fe600740ce8b6f17d601ac01181f50593024c793865d0a361d2432582c89fa30fec59082c102f205a4024806d0126198c396870316d63e9c6158fcf88f613127d3c0990c1618341d983d1003a08a47d84b6b8582))) (q (q (ReplayFast.packedGroup 6 0xaec16d8fac84cf1a2c001cb2500da0124001863f0126198c39687030cc21ce4336805119722e7c1334cb9801a0144641c60b03f221c25d9c19d044e08ac78e4003964a0034290806d0092000c81780930cba1d243258c6d18ca07e40d18bb31d2632e47e28cc498db014481040038a42022c001823118f1000e592800d0a4209947808003190e0ea46414b2582da31b4672400d8a420144045860b001a2c9464f8f5d18be3c141e0c3c118ea154c64e886c878309fc1e04b25998e0036290805100da0124646816d1e26327c13980930cbe1984331874b0e721cb433b869d0dc619b43818f05164a3a640068c74964b32340b6805118be2c942628c989e271484028808b0c1618341188ff513f93c163058f7c88f307e423c4b25889e2c92780c08b0461000e03680490126198439c868f0cbe1d2c33b865d0e921a9c325805118b631e40fc8057000600140a681db06460a5274ed021191914862908277011611ca672c16d02de3302290c08b0c1a3d2c2904cdf84d23c82664cc6d1981148666480b700a2022c3058589058a3b1465d809b04ea1482664c0510116182c2e085b51992337c5918ec5089e0bac7e88ce51f52339e16189ac99cb182c2a54cdf8c1616248098fa719d133260b6806d011601246648b230c7e024c33087390cda2e7c664808b164618fc30581491d1a335e2278bc4999305b403680490b1218fc04986630e5a1c0c028860b0c1a3e840458cc9140a3212664c16d00a2131265fc74b0dc530be13a809a97ab02cc0c84b7984ea2de25e8c049012619743a4864b00ae00147934b798c1a089431dc299013514867c38c7884cf131463740f998b60edc5bc40518116183402880f904ce028c6368f4b17a1099e045860d04ce3bfc65f42678c1601440a0804f199215e45ea8cd704ce3a342278f9d1f0230bc7808c3700da0124049865d0cc21d2439c864b0cda148413f8bd103f218ec02990271799335e23a8bd5999215e407c860b17aa334e7628fc6999303e465f82c5198f0a1c2904cbf80a203e46364bd58c7e014407c806d0092113c5ea8cbf017a05ac08d8f4098db182c7468c2298a702dc2914bcb8c160f42133c26704e2317a07cc0510116182c2e085b50c1a0c8407c809d0146027c5e88bcb05fa148c7d18e8d1856303c2278b2305d62f1461d8c278586154c4ba4bd18c163a3460b4bcb8c163a3460983b716e503e602880f90c16022c26684010799152e7468c3a81f3014430580f90a9511f6161897881f3014423e80f90c16022c26682fd0c1a0ed41dd840113d12f2622782eb1f952c8e13d847281f311f4135816d00a201b402480930cc21ce43368b231e2e113c5ec80bd01f2046c6694b2388fa09ac036816d0092024c33087390cda01445918bcb173e2f240a4844f17b12f2e14285851796406a591c049164602f407c811b19c92f2e13b90149793182c028808b099a11f4135806d02da012404986610e7219b432f874b0d3a0bf43068b9f0346085c1dc840113d92ece024851b20463c9a591c44f17c505260b6806d029111f63058ec508f91b267468c1288fb014430586c908fa0fe42a5ce8d185511f6364827302da014403680490126198439c866d08fa3a642278bcd017a03e408d8c8288fb1b24028847d164601440b6827300da012404986610e7219b42a58b9f8092113c5e580bd01f2046c636454b84e6012404986610e7219b432e87490d4e0c84306844f164a07e42a58b6fa012089a2a5c6610e721a3c32e87490c96012400e819d034e07740ed851b05860e7c5e483a10a952c960249001192e2f4408d80fc9647022c502c27508e511f6139806d02da316c227847c8d93014432b83210b8216d43068c8919be3a6463986c90776113c1758be30586052c4ba46c999123a6463983210c7e05b4036844f02922f8a32bc6570d170a1480a4657811605b42c48525089e08c462d8c8318ea2f3408d81f90aa30b0c79b452584ca09bc62f447d82922f32118c2810781052605e82c30d5901463058ec504620144674808b19ae052404e80a3013e30cc64c8b8f1e9e33041db8c850aa60bf423e852384ee026a23ecce918de11f428f8ce688fb16f42da860d0a6628121dbc2751ff10526118805119d2335c0a48cc1076e32142a9847d1ef631ba23ec05108ea32640fc888888eb022c7a643b78116183465a41498462014467481491d323c5c64241498462014467483f900da05b402482730126197c3a5869d18de0524642855305fa068c10b414980a231bc1188ce907f201b40b6804904e6024c23a847d029232640fc82730126198439c868f164a180c3068f1d0456089c0ce81a71e4e076c62985250a460af411c8e828293197c3a586390cba1d2432b805100da012430682751ff208941148b8f0456067401182bf076e05222a5c02700ad11e67808c6288e702dc04d42c583aa331a028c60b1d8a014215fc02300f1014623d8231202605bc0368cdf16de2e7c63f805119760a0c13c869b0d15014623d8b9f18fe2dbc12f80970462337c591847308f2404c0b7806d01160124301860d05fa282c2a5855100a209dc64980a30126198c39686c90e060cac6158cab057e403c0948199099e130a028c23108f6337c5cf8c7f05fa2dbc12f901302de01b404580490c1a31a40d182c5012630ac02882bb0586) (ReplayFast.packedGroup 6 0x22c43af88b308f60eec637809303463ffa1e1c0030c16183474b83c31655197617e80b50c163a34001861b0c2e18342df8b45193211ec19d813308e2095462188b104662dfc01a80831e32018c7448efb174e324464b843113dd180e3058e8d0a4a05b40018b4118ea316c642804d07ee11ec19d8603006a3a82301c003168204cc3058e8d190a02d40368b7d0142152e04986630e5a1c0c0c984cf09790b26607800d0a4a182c3068555099a152c0558c1305fa19841a486030cd20b2432e8291106d19a62e085b507762f22330c00d182d197630689d5077210044e542c983460bf4026816d00da0b222a5c04d02da01b430d86170c1a096460982fd0346305c2a58b73045e0284459821107763d4232bc6630125155600683490aaa18fe7af8603806a17042da833b173e0bac0958fb28aab186c30b825918260bf460b8f5f0a97182c30688b10a4308bc5b9451d9d420cea164c2c9012511f630d861704b2182c3068b7f171e11ec4588b77067611c601c8ea0867717042da82e3173d0b2632f874b0d3a08440eac22b1ed10146053807e801b16d42df8051001a40cc5f384bb02f21152006c00d00a217042da81d505d60cec0018b4d0316329409982ee801b17042da847118d20b241758bd9058611f40068cda88fb183417e8978859311c4164805088e3162402880990b7a16d4306847102fa11f4114801d0a420d2223ec05108e205f423e858908ef17042da82eb1826147461d44718b8216d423e82eb0b12014404c85bd0c1a11c4114801d08ee14862998e8a88ef000c3058b3d16623a5c673447188e20bf42a5847688e3316c5e682c308e111f602880990c1a05e40c38349075e148400a822908f9148604a806488fb304c7af902088ef182c306897512da154c78a400d801a07dc41240f9858602f4137804d034603e2164c179185507560bc8c2280a3281402840759f1a01e2028c075164a01445fb40759ede000c1648b2308ea11dc03a8b4d194a07546114479806e00d479541d5815e04cc0c840758b8216d4175860d05fa01d4634847d17b103e681e81e080eb17042da82eb01f20bf423c80af00ea148416181d51f95152e5cf83bd88f6403c1618c6e80eb0bf4305860d0eca25b44ba83bb03aa154c1de80bd18e6068c0a480ff0cde1cb431e86a1002208440108075045601fc5ca452198e614762a98fca88f3000c3068b3d1662309c5b04477964611d42e085b505920bac3058c7918b62f3416186c908e3182c81a89ac85930b242c4847508e23aa41648589184611d461d8c2b05fa113c305860d0aa63d7c4fc44759f7e19a2238c0030c1618345a68b5316c20bf42a989f9089e3a5a1e2c47b0006182c3068fa116990f06057809a8693000c59b42c99826000c5a08127015e0b161d78068857b198c3968703057a113c64242bd98fe32241fc8fcf17dd08c6091806081f303e4135826918c903e607c8c78811732ac23d8cae810b084400581a3029a31a423d8c6e8007182c76282c90006022c3068cb50006022c30680850589000e001823105922fda118c60b1d8a08c415e82310c7e0f041648003180e0b145f88bfd17da01c41fc834900a305c4028844f17810d260fc80a30006012430680930cba198433187490e721cb432586a70d1e1c0c1a48bc105862ecc0ed434983f2028c306834900322dba1a4c00300920d2480b805317d6008401481a7003e0d345fd43498006022c2278c030092045408982bb03b6130c600800508ca015a15ece9905920b120eac1d517c508c634583c101163c8c292800317e22ff45f680a303f208c42278bc1180205c4161811b1e6d08c6001808b04622fbc0d18c050a9e15540388bf103f2028c58e80490c16180c306805118060d2479380930cc21ce43478f1d1e42083c2f082bd13fa11dc2388e828783182c762858901163c8c0458b7905890b260458f22858b000c80241d58aa62f3207cc26f18b501460b8817517ba3c7c601400d98fe3fcc62640038116182c02880030146003407c851d182e3e0c34d826703aa3d741e08c5e84cf0a1c7a340f988ea003600180a300a203e474e808b0006027429180f900a2000c04f800d0c16099c5c182c518ca3e0c65d8553201621b2133cc6d01f3014400180a30c1603e463a8e9918be099c43840f98116314c001809f01f2022c028809d0c16026c13a887103fa321a006c00301460274028808b0c1618342c4800d191a0bf404d828518be20ac133c00301463272001c0510a42000c13383c503aa3d741648c831f510f16663826780a2182c30682671f42000c1e2860b19a50f163458003078a3ddc66443c580a217042da83c5173e113c17543c5878a1834305805104ce0bf47898c6f03f220aa1e2c0031e263eec0fc826705fa1834028860b10550f0e11788b084cf000c305826720260f0c1fc83c51d1a30da1e2c60b16d50f0e305854b19d10b267bf8c9e84cf000c290808b046231e47d883f70cae3212006c23118e9000e2908051001a000c1338f5d08f2182c4384267998e000a042c2870669000e006852100a201b4024860b164a000c74c82c90126197c3a5869d0dc6099c3369021058a3b1465d8553078a0f0c00783d3042608ac1178b8301560212336c0031d3231dc0018e9918f22c940068521059201443368b9fa02240c2336ce9900da)) (q (ReplayFast.packedGroup 6 0x1d0438b466d8ea219b2372c7510dc91a063a886808d131ce4344434b8e920d2a370c7490e551b663a486e08daf1b6436b46b98db21ae2343c6d90d0d1ba6388870e8dcf1c4437f46e38e221bc236fc7110dd11a1638886848dbb1ccc39346cd8e661c7a365c7330dcd1b2639987188b531d6c2d444158d9a1052362c6cd0e611aa636687208d4f1b3438446a18d9a1bda34ec6cd0dbd1a6e383872e8d271cb4381468f8e5a1bd231cc74b0c7119de3a586dc8c271d64309466f8eae184a336c74f0c2519a63aa86128c871d4c30945a98e6a16a220ac6eb0829004632180108c7b18f400846398c720042331c2fd02da09ac1934661809a337a32fc0bd00963d9a32ec0a51e5118fe2e98fc88c07179477c45ff8baa3a922fec0431d91144e2eb8512862b183418a44418bb21102248c60b0921124e3058492892b182c24a448f8c16123a288c5d70a2114662eb85188a2b175c28a45178bae145a223c5d9088d110e2ec8442887f176421f44458bb211122fdc5d50bfd178e2ea85fc8637183418d43178c1a0c5a189c60d0625125e305849685130ecc14445ad80063c922aac5e31dd5152e01c8e9a8a4b000c5ab452180062d4a28ec003168913060018b5c88fb0a1c04d447982f2048479e447781463c0a1f9c3f309c111d62bb825488e305b402682c31fd90f0e33883bd06550f06266841f09290ef638386ca876f09bc0b682fd1e420cac34787390d8d0b2671382c31b690a260068fe9001a183419882c9051216d42e082e7001a061413c83c0876b00e47654231806e08c2164c093051300347a782790c1a0cd404a82890c1a003413c8335012a0b241da860d001a09e419a809505363d3c1de42c9801a3d3c1a44289876e0a2400a8349059201821dec61b0c2e096c01c8ecb059304c479542c180360e52144c60d1f69024e0018b48801b0034045cf1f0b6a16fc791818308a900360068e9901161a2c23a408b81163294045809300062d34056813300c200dc01a8ff11759022e049828905823aa42e085b505ca2e7c7de808a858316b42da8615026617ec17c42bd82f20b6c08942898126003474c860b1d1a0af2112c1790135024e1a480b108f20a3a042c0930512198a006c225010a00345f68bf517e2000c599861b0c2e11c41608beb17de09540f9822d100508965f38085801a182c0428cbb044a3a346328cc108f60b24652433b80763a22164cc8d00062d342388c4903e60b046468c490c36182c30b8c7904aa08b43fe4225810a308a0a4c2810b0903e601c8064810b182c0a48e8d02920034001808516a603e41608caa81f3000c5a982c908e232aa042c14901f2003400183bd044a021419d8b59195e0b06056860d026611c4160806086770fe4292816d0b8216d423d833b173e0bac0bc81291d5201b41e180a703210f0e305876f03aa3e5c04b854a85131cb438184c0810b003407c8149044a0ef430585c10b6a183415e8289190a0bf42a983c313f23f2c23b8084851305242e085b508f6408419d8b9f18b60a2423bc17905d50af60018b411d2e4082112cc99044a11ec15e833a877b14940b680030b8216d45b08c9f18e633a4056804d202611ec19d8b9f026611c415d82eb18b205e40cf81f30332076c26786930e0e1c1425e42c9989a324c30d86170c1a31fc12a82fd20390af6001860d168a02b40998471057a0b0600a80351f82089a15ec00300c22d12144c00d01f2052411282c102920fe415e80a701f20034144809a857b01340068149044a03e4292816d00da0ef41e18b7d01420af404942c18006186c30586170c1a2d846448ffb19d211c423d825518b208b445842258cba31d20a4cc2b0292026400680f90b8216d430682c1030e0bac23b822503aa091c6078c17178a302c16181f310490b061608554829330ac00680f900060b2460b82c102922cdc01a80a5051d05262928c0f187630dc5b980a10292335a160c00d058218fc1a442c183aa025c1a48c3308f60cec7958211806e3cea0eac61b0c2e18347ab822481f303e416081d481f3185c30d800d01f20a0430682250452069c12e81d5014e026a0eac00d01f20a043068229002a075404a828f0691075630b861b050218341128229034e09741a480a5013503e60b681d50132161428d821118d231fc615817901f22f62108c1d50b6a16fc10883c582f205f422a43bd801a0ef41e1865c877b186c30b82590b8216d417580030c162d0463a8c5b190a2f3423d82c30676228c2388b768423075404a821106920ed601a828f875e0192108c00d03aa02642c28555030e146c292806d18260bf460b8c0f009a068c1088f8503c207ec1618be08423068c34787390d3e148410841d5801a000c0ea8b5318fe0bf4615828f006a3a84655428f98fe324c30d86170c1a09645c4822f116d0756006860b05923a34301865d07860f1401a851d010b00d432e82fd016a182c746852502da01b430d86170c1a11ec637804d010a1d2c32f86c503aa024c1da828f195e11c412a88b6876b0bf405a860b1d1a05b430689d5200e0ee41de89cb024e1aa403141d58c163a3467086190b5a18342df83bb076a27a41d783ef1d6e33342228bb9086227c2042c06d0cee1a740ea8084878b182c7468003078a2d621e1c2fd001a14940b6806d0c36182c30b860d04b20f0c23e822f0142) (ReplayFast.packedGroup 6 0x37c601a80a500c537a66f881f91bd13d9e1a783c89ebf11ec0a6432b82ea09cc195470f82d61c3a7abc42106ba17227a8c01501cd3d3613481e081ff05c407f4f47814a01922abc6690dba155a37ec6dd0df91f3e7a380d701be1f3a7a3c79b01b225227a0c73d0e2a141279dc4171e6717b42e44f2b806e019a794c3651e4f13a42824f258bda115275fc5990b363afa791c17b197531961b28c649e4313b42884c738a2614440238c729e3f15ac03b86690d960f9278cc3710706007a160c01305813c5e02080869d97174c7654f159c3e389c2a98e2e96e72dcc02b4f138b9a118c2538be69e0b1b8c2194f03856a1ae43a385f69e03141c77cc6c90d693b9e14f80d705693b5614f82b48ccb0fe43324ecb9d6218fa764c4e90a0d303e25185cd08b219bc32186e3181d3b0620884349d7f10d415a86f38d721bca75cc02300a52eb65d6825a9d5719a436485049d4b1b742ac4ea189da17225fdcbfb0ab13a76304866c9d131ae47444e9b85423b9274bc41f09293a3601180551fde0afa166c5df054a0c8c1664c6d98da10ca744c7470be93a0e0af8d529cfb36546e8815f1ac139de13e81ad03d539ae1d382030a02211a725c2771e1906d6430885106c621120d9c1b3036a17226ebc5c9036a3af26ddc06f04c23f5a6dac3cb07a212cc6024da5823603f26d0c0b319d305ec04d4ce7816605f404d4ce58072018a670ce7d0be9337e210844d06b2172266dc4e90a15335e69f811b1a51334e2f282ef85de178a666c47b077d332602180ec998f14bc0f84cc58dd219ba660c5530afd32ee13f809a99730e94218846a995f02ec05e8d2a8c730d1431c864c99571b4419f4c9f80963d0264ec047003d32660d082331f99325e27985eb0b91196632c807899270c441104c919db61b4a646c4e70a0d322625a8630990f12d421f40f181820552075c0f1002603aa642c6810e15320e20c8efa98ff09fc19b4c7986aa0e7a63bc6eb0e490e5e2b68630871b0e3400b839698eb18cc31840838156020a639c34f071d31be14f86b9056531b6371866e98d312c420c844097bb15845ee4c658dda1c5428285a30865317e20c844498b70e142224c598bda0b92626c37f1893105c2214c438cd21b742ad43518b86144c288804706a20e3a61dc4b5186f105c2204c33870a145a615c5ed02160b92613c4bb0921308e342866e983b17b40858454982f0dfc76a4c1389e2007a607c73f086a16642fb4c0b89e213bc00f4c078832123a602c41f092118ee14b863a98070c743184bd9893a2f62600cfe7067d2ff606f816497f71b743344bf79f4a19fa5fac74d05423e941824bf19fb617ca5f7c2a106092fb61408beb834e088a5eec07100de2f725f3cfdb0bed2f8e253806d00d6058a5f0c40b01352f76274855a97b31044241433984fe0c4419c4bcd8026072a5e4c4b309292f16020808097732f140b58bb8978b2f146d081731bad2f160b8816d02ea36925e0c0b516792ee60b7816d1b752ece0be8f74975b175c0e84ba78052028c10283a700ad2e7e01a8080972b05fc06381548913122473b4b8f82e20b0c07b4b89883e12bc263848e970703040bb81548e9708b43a54b7f8a5214b42e44b7d89ee17225bcc09903212dde1ac835786ae17225b9cf3303b911c616184711e72076a164c2c91c952dbe1a9838e96d7105c21f4b619dd60be2360c6c1042d2d760cf90171e66076a5acceb1056d2d5e13c829a96a713740cc472180861c825a6c17918392d2624d8642968b04ac1da4b418d3e3dc4238458b8b1a162c3184b3d89ba065a59bc4b90c612cce13c818908e52cc60c4847c8e630684109873103892cae20b8efa964b011c1c74b1d830a11f24fcc353072525d673583fb1cd125b625c84409163192c7b5825691473ad431e482b81560fc404047fd869a0e3a3b7c1d30ecb00741c8475f84c6147c75f81dc85ff0bfc741475b9d5e074a3accf330cc11d5e2ea82f287e702041f9819684af05ac05e8faa84a7095c31682528eab0ebc07c4753807e029c128807e8ea33acc285474f869a0e4a3a5c26103423e6c10947498c261b5c19f435386a60d442e4474180a61ce679a865e8e6b0a1c19b47338c963dac7d547318d121a7a397c0ad0e5b04b4395c03700c1134633786e909a11c9e3488eb501fd1c8605f871f824a039a38cc0ab00fd1c5e2f682ea8e2317b417142e99ee203fa170c2e10b760ba2387c0bd01fd16061fd858080eb01ac03a4709809a3c9a383cead08a90ede02683b68e0b01bc7f544c587f61312381c5d51d711bfe0218ec0857f01ac15f46f78c123b9a37ac0430395015e024805680a7012402940598092016202ac04900a9016e024805a8abb18142ae455b8c0a156a2acc6050ab1155e30285568a13173c284450b8b9e142a0edc04d03b501e60358078842701bc109414d80da05320f0c04d03c1077602681dc83bf01340ef40ff809603fa07dc04b01f503f602580fc81ef012c07b43bf80e20efa15bc5d3056d0ad62e982b48573174c15c44398ba210e221bc5d1086d10d62e884348567174c159421780de085a2fac5cd0be9120e30384828903181c24043058c120c12181c609060517e62e685f888671744219421580de0852286c5cf0a1914162e785048a0f173c28346f18baa3aaa15ec12905791afe3a086be8dd7)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c1068313064212ac44e8163045e0d0215bc077056d1b2e2ee909e87c342c43658ae1091a431c365848d076625242e983e09293234c3028895126e252403b85cf21790f8630288d30cde1b7c54b88e300ee0f82860c29f056542ae1b385630ba219bc321902f0dbe1bac1f18233200d1b2e24690c7091a42ac86990c0856f17440e18367213a0f8c15b86cb0b4219a2869c8f311fa2ae406f85d11626070c1b3909d05713f267e48612a1830ecc7a090c7217542ae24690c72155406e3108623203542ae855848d2181434620781410921430686085d10c0a234c309868701be433c865c5d10c0a234c30986b92195430646983b311b623dc2e890c0a19f01dc0b350cda16e2bfa865cab32193070c15c48d38ac2234a855c48d2156431e1e58ff3803a005c7f950c58aca158c44950c186ce181433786df07bd42ae24690ab0c0a0ecc86090ab0c0a174433786df12860d9c1ef50c38b1e09dc05b829aa18317441d9893b112e42fe03b90bd8cde1b7c1f04c6f98de184a479c8f30ad2159c46b48f391e615ac55748d38aca158c4695039a072088a11dc6a5047542ee2e8889912b624fc2b58367217301dc33786df07c53fce1ae834f1fe542de22c9096951b12ac25384ad151942d601f8080a16312ac85850b3895a2a4a858c4ad152d42be1458254a15b116483450ab8ac6158449d50a98b4e10da853c5630ac22a8a852c5630ac22ac2851c0df1d7e3ea2838d07107954286039825ca13f14d42fa509d8d6e1ae437186130b3e10da84dc5671bd112362469092a13340c421b509781be41a284ac5d317cd41a675f9068a1270d541e550918ac219b2246cec5091a12cc18e901b02a218ec1f58258a11f18142748561211b3acc2834fa1853e3e822abc60509d215842ab508b89da42262f485c89807183460149719fa60ad414f897090f7151c29d887aa10f12e420b83e7087d3ea67d485f6a0fb12e483e5085887e0d3c00f80c10881420e06080e6a10317342e7895ca0ff2e0c271507d870a10fa83dc0b100c941e6210801ea0ef0a2c1a1501d85f2311274dc6090dfb174c74d45938dc61c6a2c8d01d0b22164c2ad86fd090540763a68c430df2407283ac14b1ba141ce1e8907186ba0d3c288503984ea40e2837c37b1e4141b61af8510a0d705fc0638156a0d317dc819c73d0d621bb481950678dd2135a832cfa10bf1418e3598ed49f7719b4321873d1db63eec2fa50619eae0f427d4cfa90e79417e00f82af20bb108c2e4505b8846034282cc04703a1415e76a905599220d0a246c48d1d893f9e1a18fe70be931d62ea8c74a0a7005c0e8470d8e1a135a828c63b04b91236259848d1809413e35c82b4a09b11648254fb59f6a39d2825cc011ce941261c490478392145a822cedb0569410e2e685d1129941060bb8190a07f05dc04d503581be0ad2621c6051885123681a848ca07b115c22c8a7ea06b101481a46f388721bcc15c503b8b9e40ba246cb95091a0f1c1ff8706a0730a042c74c8589ae32140b05037818203ba81ac21b02a2026a817c6050ac240ba819c4352063169c15a4bf58c122fd2817c4e918853f6e7ed85f8922f18243028916a05b05dc0cb502b85e232b2813c45708b224ca7a0c60512c93c7e2568f1e9bd314d47a04bad8c4a2eb26f1cde31bd1409620f8c1c88e309bc238475f83f61d7a811c0b3032d401e2b0900680f300ac03c4f5f82de3d7a794c5611e513cee2ec8f3a9b4309e46d0470584d61c12262c1750989336e2b08cda998f0a14663473583121cd2810c0ab01012f060be8bc0857f027c15f4f7980da182c0388f78848b09fc1224f47806a3d1a244c183091120ae01e882aa03b168c241501b8922171c75e50198502026a80bc0d30571405615382e2a027106464350118032004c0e8500f834a07b2805c18909993d360d18f4ca013010c0774e619cb239842a98e36a00f0d9c66d4e839d06371a802c4b50881400e49880df14c52e7e1b383651085048e79c80fc814b02945cf40e9806e02fc09180e881e3060c0784ef589423bd2800c5c906a63ffe27a801e9daf06b476b4ffd804a028c0294ffb802e039a7fcc185066d3d062ee84e71e8217d2344c4e70a6a17d439e87150e6e183c28241c58cb61a240e24433893a10442194ff58e16135a7dfc19f1f7d33160698c3a860f331426b4245860e09127f9c1cb0a2d3fc63a286e91fdb129c26b4feb8686135c37486d49fd302ec7d54fc583f2098c7e24fad82e23eb27f0c5c308893f5e25c844680f308dc03c4fd18e8617e27e7c4bd1f971a9c3394fc98d720ae2779c5f51de60ad27e3c1a30e113be62b481c305723be42864f8f84d23e3a5aec1f516b93f160b885509f7f07cc7b74521882e321a144c2890a413b0624e8ec09f7b12e45b54fbb8b360ad27dac73d0d623b527d9c4e90ac2141a7d8c4ed0a253eb613785509f531ac415c4fa7897230da1cbc5d7072d316e20b84b918b53e8e0978c369e8705ac7a14fa18e7a33fe35882b299df33bc0af8cfe9f3b15bc1e54f9b8ada14427cbc02900aa3e361b58f878cee19327c2cef905653e0e80182929f0317947754d059af2045c6d347278e4e0782681cd0303f634126f1c1fd040a378a7bfc6f31fa53df60fc81f51c1d2eb63148bac9ef73a2c7bbc5ed16ed3dbe13187089edb0a9c7b4c31d0629) (ReplayFast.packedGroup 6 0x445e8878312a22b177c2ee89c0a22717347ed493f8ad624fa888c315221f0ab4157801ea21b09bc5ae4ee58ba63b92885c6070c0a28e2884c3d107e9441e13a82228e9b1d3437c8e78a20b0e14881c34f079544062eb860d055a13c42e448dba202158c2b288daa20323f42b58ab8a06340c424050ffa1fe158c2b288d8a1ff23ec2b58ab6a0df15cc83750fd9d5e072a87dc60715e943e60de90c0a1ef19b487ac6d1068543ce2ef89c4a08b41142ca85a11e0533fe73f873d0b4a33fa878c59b1f0943be1908644a1db034c61b50eb8ae2300a874c5d30d061a1c76d86130b420ad2873c56d0a3143962538160990b129c64250d78c1a435a573c2770b1d2a7e54f849f09362aa254fcae7094a2a7a871c5eb09ea1722870c4b9087d437e0e181c11001437625384a115cd3b3675e8ecd0629254625384a112a141162e69044a1b70a7c78150c78b9a2f9a15bc2b7218e0f325f8c5cd17e1436625084a715d1435e1538f3aa1ab12c420c843f18d20d3c869c045072142560698ed4a08b4254321859b2089434620c84b1087d43362b68f20a19706dc289508589e2071c28942b7856e10642588491218e4212800c5e9200143260df880ea10b0f2c00e80172109431e84382b6a17f0a9c1968312a17b12b42538aa8a05f129c81750bb81a631a2855ceb11da9427625384ad144140be2568aa2a03717ac8004ff3894e12b45554fa1894e12b449c4f13895a24ea782c4b108323bbe023804308893ac606984409d4315b47f94c6f8ba631ba738cac5093e2a5a670c5630ac22a3a1f0c1c307c12af625084a71579191632285f498db0a9c18d4c138ac233847934c0f8ad219b238dc3651e4e3c1438d495b9d663c9a4a4c0df181d22e635c88b8924b12742548aa091d7011c1c948c18ac6158455948bb8a7a21aa45cc59b05650f8e0af83e2913f12ac86645e181b21e7a15bc2b71d89156e2b2889c860f158c4a142b7856e0c1c57043e1837a2182183c3e1056e0c1c30285d30ade157c1d9855b152e12b485f455b8ae2238a1f0c94f056f0c1c1d983e10ade15b42b8855f1626156c47e8ab901be12ac15b455b89563d0485d43e18bc20f842ad83070abe01dc06f84a90c0a1744337868502cd17861f0855b060e15bc2b6857101be12ac865455b860e0f842ad85e10ae2157c25486050ba219a436490070fbf070440145e18ade15c446d455b8ada15c447b448d802a3f7a1f0c3e1060e15c444e43e187660c1c2b7856d0c0a250c4af84a921550d0614f85e10b510c1e1f0840107c20c1c3ef8341146a0f841a0848d07fe0ecc2ad889e915b146428983891825156e2e98ae111c62b3c5718a690c0a159425384630c2619a43218f130dae1ae436e873f0b2e0d0c2ad822d1ce1227e1a0894e860f0f84200834107c212341834815894e28b2183c94f15c2238c56b8acf0ba618142b081c3094e423c33486c919b60ffc53483a3060d1f7e3198ee10b6e0f9c288434187c210041a087df1f02294a3efc7df091a0f84259834107fe0ecc06f84ab0ba2227c58388f10c0a159430986b91daa26dc1538814913f227c45684571f022a2a456c0df115a3e0458d48ad8956174430285650c2619bc34386e302c2434421a489f9f0223fa3efc48d07c20ffc7a084ab0ba222744ac8965126a159480d4341891a227c06f834114a2230452186050fbd0d06255834107c212341d9889f01be42dc834845d160e23c453c881506f61714288489f913e25942b285d11e8212ac4ac8459060d227e246889c912f17b475047f58ba231b22abcfa11ce90d061f0848d0682155c58988fd038615a406f82b901be12ac2e8909d06ca0ffc54445578c0a12341f0834101be12ac2e885570fea225c2b086431db6432406f8ed51159225e3fa860501be12ac2e888f70aca190c76d8ed513791fd630280df095617441d988970ac2190c76d86eb113e43241ff87f511721514794489f8c0a174425585610c8619d476d82a701be20541ff82b9056a07042d387f706ca10da44bc60501be12ac2e88897117615943218edb107606f415c4897854e0ecc77788158c0a174425585650c261a1c3218edb01be0ae415a85a518860834119822d17fa3a140a083210635155e302848d07c20d0406f84ab0ba2155c40a85610c863b6c3758ed5205e43241ff889e902b100440a4557891a0f841a0860501be12ac2e885570ac2190c76d873f0cea0ae415a85a70b3610dc28085f48aaf12341f083410802155a40ac60501be12ac2e8906908b226bc4758ed50aca3ac23efc565181d155e06f84ab216e41a423090250fbd0d067a083411132256c2b484ab0ba2184c36b89251f8620521a0cf4107660d0444b8557217a158425585d1218e190c37589490aaa249a4a4c3ff1291431e25585610ba2190c37583ff205e247285ec3b31246155e2ab895ea13f171c18d494992c624d429b8f28912f3d0431b8633095617444af85610c861cfc4b3895908b239d448743419e8212ac1a08897124615842e886430dd60ffc4a4891d0a8a201a817c5411e51225e1d988970aaf158425585d10aae184c2bc86d720ee163a80dc457060d25261ff85d1211e3ca44a481bf101125261ff8890912f12ac2e888970aca184c36b8fc310210d067a08929095617441d9895f0ac240bc309820d0dae1a1c80d81410c46)) (q (ReplayFast.packedGroup 6 0x81402d51fb804e01528fcc1ef03d60b740d851f78032039a38fc0bf008a1c7a8fac46f02ad47ce2768e92a3e307fc02951ef8ca21a3c23551ed804601523c8c0770f21365e0098d9686070a941815155830605526a5c06f00da352a0e9c50f03a5365e00d83909b27007400d91549b17362c6c985531b2d0a561308294a3d715d428851e9835a09f40f440ed806e03b28efcaf915a2116458642cf8096013416748a3859e477c02588a2a1e3042c09e4cff99fe165c8784cff99fe17d28f3c0df095641a28f2c0a31f06015a46ac63f115d1fe646a87f883a7011c0e948d59f02236429e854711aa0e6c46151e38c6a1bc28f0c5c3092a0d741e551df85960b3c0b88faaa3bb171c2dd8454a3b7128433651d9808e45ea752c5cf1d49475e88880c7003d2ade8528b110c7b159c55b4033868a00cc31e51d5889a11240d942c780920b1a8e9c1731fd1474613e809aa39f05e40948192a383470436851cd8146015a8e5c65100a9472625190aca38f0bc472651c5894a19b28e0c6c32381470e06f8ed4a3830a8418146ef88ce1bba8dfc37f1f3546f62e285b705cd46ee2b6837f1e4146e62978a60a273158489c4abd89562af2824c57720913c9e2b08f26986715cc6194079814201e2800c4af200142162ba9084a103174c84043f381560fca2c0c2730b013f662e68fd88d13173c344466580e219927a1c06d1e85415682a8fd2981f173c60751b7893e190a8dac0df1fa546ce022838e9e073bd476ecedd1fa5300660085f48ddf035c78144358942104406c84350dde3bd28d8cd951a36045c6db51af8076019a8d6c10f05cd46ae4779166a353042c60e91a78b8e31628d2c4ef06ee14428d1cf4f001946862e285b705c926960c483349307260c4d246b386461aca8cfc3cf001946760bb815c931b2634529519b8452466604b840ca32f0f34006519589e224fa8c9c2a717e90d5e2f68356a1df43bc38b5001898e3012682cd051a0d30fe20b90008a3b30fc28e51878c121814505505d8c0e18244fe49e98ad615944f44e358ad615945124e118bd24172706c1890629357e311858e9abb182c8c34d559aaa38d46af82331c2135566aa822d046e35726aacd55045e38328c8c51d187e00328c7c4a309ad4636171871705f1462e191890ea313151c29d8884a30f23bc799c41f1e65461675083caa30702542065181808e144289ac5c5035244d20bfc17f018e044a5e6c019179945fe7698510a2fb38c469281f91c8d45ee1a7801ea2f309fc1145119979600324c1d11908c6260a359c6b3056545de0c38136a087174c821517582162fd462c9173850607aa8b8c2870b0945be17582f0931b283419189c69307260c4c38459131945b62f68c7ea2d717ac47785c8a2d324d42ab898e9efb2a1429e884e9a2f345c6868f7d1c11459e2f6905c97cf173488a8be691df0aa48b348cb919623bc22b88e0a2c70bc409f4d17a2c6345a8b3c2ab003d298614281ea8f771eec3db846714c11eee23084590f7544ce25284d694ef14f444447e394ee1f8c8998acca2cb158c510445188a204da8b1c1ff03e634428b0c2f11cb9457e68e8e4503f238b28aecf1922b717b421182ab0b9145668ad9123a2b2448a88fc421073d3bde083813697eb17b477b4a4182160b8250dc5d317e9269688f89a49423284450d8a3308ae2902508ca1108ba116450a515b95162b8c22b8b08a2b3117422c8a78a2af0c8c3d84d179c423df468b515585620d4a8a9c0c3018a1722738ce711c4207f468b496f85420a7c4b74b0190ee07645805027a04e17d2738c1fb040a3442492c9251ce145462f485329c2f250c24f89529c27025c04a83369c170be41734a9d9c16385c2a98e12893b12742548a9ca29f17ac299514d8c0a2b828a5c35f1bd129761b3836514b9100e201809aa2930a7c8a384408e9b181424f874ca28f034c77250f1a1e2141a7ffc5e90b9213ce2798ffe8f0311843c0514586e611123b7c0470edd3f467e885068a171bac76d82b90566034c2d2850b0889450e023875aa2830c843a448fb8ad2158447d4fd18d923f4243ac5350a8621d2240c4810d5d43260e190c8a27f214c24f886a8fbf070c3ef513d855e3b323efc7df1139142e1af850aa27715bc63a513989d215626ebc60d1bae3b32847c2ed0bc5256e302895a9f0b115c1b2843291cf181c30288e69d933e147644aeb8c0e18145754ea58cd213a47524c91867e324415a4593886e164c79343df87720f7a479c54511891c6e22b871a91a7234c47950078b9e423a759c6050ba23acc8035137899a115289ac511008e072a899c46514cd120637c8480a26306f4438512f9e3214422fdc2ed0bf531fe75e8c7f062944b625284a3126d44ae22c84d0a253181458d5127853e3b92883c1a7220d14562768514a18b15b47d8493f8ada144a467c8cf0ad6158c46f48cf952615944674899a18a24fc44c471782161c5a44bc5d7112d43ee30290fa91a3449c2b1856511a1449e553856b11d929de53b87e2a24b116422e84610f7529de22d845f14ed448e567846314d1448656784670fad447e4da84571319447614f85df0595446e23c8e949423284451650278bba258a4abd0271266255c22b894ca04f446c81384631259446e497845d128d28462318a10a233267c22e89868fc71f8c3de84570fa9) (ReplayFast.packedGroup 6 0xbc45a340d1820203425afc06116a1015e2ea805500ae0454101901c964f16cc2d8881302f205dc0684813880e065a379d23710890f162eb86290bb2096c56d88ea820f041c1d085af0b56175414b8589078a0bc465392391d26005493143c5852e11cc1e2810707421bcc5a78b512472011456846f3852e11cc59383a902d20aec083811110262f6c37980fc967f0be462c4b27878a041c1d085d70c52176414b85710456333c5ad8b27071a48e493b858900920f4c1f380150042011c5c88ceb19b211cc12d809f07f208a40b48075065e09cc6614107820e0e941edc3a719c5041e08383c516b5041e2ea810705e20f145a3410785760a5c1e2858908e62cfc5a8810707b52d462ea82f9168d2cfe5af85d70baa090c1268b3f167214045948b510aa621f42a38b1096530fac8494b278baa496256dc01d002e2eb2409c5d5022a0be465646f3874208ac1d486f3171649dc66546f387523ad4328866b1f2a175c2ea85d9013e008c15f8053095a15142a3820312ba2b5456d86f287b704540b483c5102603f41ed8b91074e2ca2409cb2f074e2f7a1edc35f078a0e842eb85d50bb2172c14c822b0cd63e54409927907ba0f6c1b0836315aa06d42a38b2716b60e947ed5279857e2cd40c6840c902719ac7ca8627052e15c411583d307ea0afc1aa8b35176605dc6da43c587420a640328037007649e41e28baf1026332a1e2c29707420a64032803724f20e8c23983c5185949e65dd83e119c549de0209238998309b46604feb894e3faa8afd15f1c2a38b40fa8d1ca2bf457c0fe81f71a19457e70482031a210c6618c8181062539c60c684e29bc739c48af4d0b830612140ac4d039bc6340c68545e181be178293ad135039949ce066815499df04746775271934e27d41918a34a11f179c847526f815e49b601d8064a4d702bc0344c7398e60e32854c0df21523b923a6c5630e99422620b9088a463037c9185269877240ea741ce831afd499e2e690f6a4cb0dfc5b5526383d214ca930c0230a92482c35486549b87129c3a44d91822e36426bbc6230de1353e6a78dc302be35da92fc6211dc13f86253860921ed22b62b988ac986712e41c28fe11865413e3028563095a19b238ecf2718261c742cd904ea2ab006c2128bc922aa123a92ec611244b150c91249ef894212ac4f749f78942129c4fb5257803e054c88850478aea0e2c823525584b602a404042a389e2071c61940d58546035415a524d894e19b27f7cfef057d48a60bd8c5899ff06948dc43e1902632c492b924d07c20f1481147d58ace33fa1f0d24d0faa04cc1f09255022a204c2ea8b5b17be326c01280bb014601543258f6b245203ea8b7c5ab0b6617546d0852322dd0f8692a9257249a1f5440985af0b5618742ea85d90c4a0e844ab83c507c204cc5ad83a5199e02d47498f750b1e4146291853287c3034c3148625027602b47a3854b00ca311401d8ca7086241441f0525b8bbe3a24860525985e232c292bd255249a16ac2d884dd08a9495692687d50252204c658525392ba205c0df889aa4a3042c09b524f8b4a0aca914c2bb05e10f861f085d70bb248a43fd43e18bae17641f051efa3de0152926c8131869152e2eb803903a2069c0e686290c4a3d1c2a58258a453070446e47d5902630d43ea80ad078a06423eac813245204745ad479d8faa037c3ce52298f3e037c2ec87d6882b15a491443478b5616c4265811108a900461a38415002102ae055924b87de2f1256dc5d70baa2b6a7f4c1711fd149260c684c909c548d62ea85d9246a299a923c2b7091d256e2b0895a9803177c6004acd81be2b32922c3c50135490e2ea85d912ae175c46581c324832b5481e8afca47f175c2ea85d9247b29cc81e8a62a47700ec3a752398bae17643a743c58b5616c41e247d19592119c3e847e188b211843f04ad18b5616c4084845502fa04da4b0c5830a65204e431896115a2117443185d7246e037c408839b0a6a204a91bc0df10112b464b088630baa037c40b496195a2218c29c85430a8a48dc2ea839b01be258291bc5d5246b037c4994f758b063dd28efc58301352b4643185d70baa2b4422e8ada95a3218c2eb85d515a22b6e06f895c95a314f456d839b15a12b6e2eb85d920052b462eb85d50bb2101c8ef48638bae17542ec886315b62b5429e854715a12b6e2ea85d90a72150c2a28adb0736299a431c5d70baa176443088670a8214d4422839b10c52b462eb85d914c60e6c56852338bd60baa857c32306020cf410690aea46312ac77244878c123a121adc35b090e0f42917cbc9245b03c4247522b8366088a914c1c319fd1d9600a8764a44f00f40435213a42630da912c1c119fd488e2ba8f06a44315d428951aba356007a706c1831c19487e259848ea43b012405182610cad486e315862f04b1486688c834f00191c7e20b8c370e3e10fa90bc4171839485661d84b52427011421f5203a4063542908c5730a31483e06080c5092148361408f7483bf09bc0ef4f8d80520d141eb8f8d241508ce11983d70ff1482e04f8056a413482470a8e4503e638b2904d209040207dc71052099c1e07ec7045207816a138a2e8c5d1095619b25f2cbe502be2dc2902c01700c9480e0af8dc4a40321fc40b81c3100147fe0de81bf12b9071601c90fc805700ac11b81c500f147c601391f0a3fb))) (q (q (ReplayFast.packedGroup 6 0x9162458ec48443022428f81fb1f1e1a5436282210aa61d5469e42218a3e098c2bd419d84c601343848fbf1e3a06740d18d2f045634cc1228c9304420c3c766419f8a3e1f8c0cf475582d21d543afc0b51a591d5628f81fb197634cc0d18f8f0ebe3d8c116864b1a5e424c1f38d3b174e1d546764ad19a5229362278d408fc700040048b728aa334a466b85508f9b350c0fb8d2f168a34da3ddc7e30f76449423484630f9928ce51a89d9086a28f24e0d0c910e5218e0df8813837a257a3e9ca4d140e0c8c4e04741937a292c1918a028e731e8c8ab87b48de737e4683811b1b4d196e51a8a4308b2294a2e5c8ff11e2116447144fd823604746b6442d82b6062a1e2c5b108a90e5620f845486330c7418c434b9466037c49343298bc21f5a136c8ef18b10936084813a8207044479240eda40635e202bc05701da2d4459a8bad00ae2d1c076c0ed0baa040c17c8133173a08461f08c2c820732b459380ed8206176414c821101da04b460c4243964e32b2083c03701dd04065a8810b0201023e62783e11741015e02b85d5049a0be4083804f020617640478243051e04da121c1251739023e02b85d5049a0bc417c804f01a6494202bc5d5049a0be414c812900ae06348b74057849a175417c8129025e0bc415d81070486015c14c822b011e2ed45d18b970342408c816816902f62e646d28bab01ef19ac7c88704811f09342ea82f902520bc415d8115020e090c02b829904560f846408bdb034202ec04780f70cd63e44811902d02f62ffc3828cbc849b015c60c826d032a101c126426d98320a6414b82250bb2040c083828f009e04ea126c5d70bb21004658838d1cd6329a083c5d50bb2041c08a82f901d613f2083c1070baa176414c826d05f209340758b3884db041c2b8862900ae06dc12d81030bb20a64115826d01a60ca407780450696027c74684ad184a30d42eb85d50bb2080c2808e6b10fe21844088407215a21e21a5c5d70baa17645c28b9104061404735886110fe204420384ab216e21ca194c12f02423c8c2d585b305ca47a45e98b811942318404f82c3221909b6083805700920a6414b826d16ca1624035809f23da2eec5df864b04062e745e08bb707f60ca45cc816f069609cc6748baa865340b4203884e84db041c02785d505320934178826d1dee18ea136c299052e4912126cb811962057c1948c1917e605dc4094057849a10b411f8adb0bae17642b88057078a011c1ff839480af093402b8297020e09b42e5858917260fec5d98b8c8b97041c136808d0206015c21685cb049a08fc56d822b1d1a0f4c1e585891782196c66e83fb19a9196e1fc83d719a109b6126842d047e2b6c02b86270b620a5c136865b170e0f44239817702fa124232dc589172608fc5bd82970aa611cc31385b102ee05f45b6849116422e32136c103085a172c115809f04da3a322e5c5d50bb2045417c8cc909fb2ce408e8cac84db0934216823f00920a5c27e8b7b170a16240378029172609b42e5811500aa192c1a5816908e5172e2ea82f9170113f61e9824d085a08fc56d80570206175414c83cb09fa0f5c63d858919a2172c08a82f9194d172e01180550c961b8466044fd804601ac02485d918fa162466c8cdd04da13f408a80550c960d2c80481691762065c203832889fb175417c8ca8885b093402b80490c520a6414b857104b62dd4035809f0046041c216811500aa192c2c48bc118ae31441fd8225178e05cc1a582731e46311a216c5d520390ca62eb85d9246a400c2a186f2849b09341218c3d00ae189c2d986290b620a5c2c48c5708e62ca45d98da102ee0c64625848f18a2311c1948be880af0a5c02b809f18121f4c5b842c1808a03ba147c03d01dd015e024829700ae302461287d3047e00a456d8c11185a162461c826d16e230d46128b1f020e17542ec85cb05160a3c1608401142248fc43184fd085a43da160c3cb18520f5c2a98a5a851f162461c822b07fe0f2c31d8c2902d20fe41eb807480af175c2ec805707560e320cfc27103fa2f4202bc1070ae208ac1e983ff07de0f1411f8c5516ea008c15f865b0c9e015a081c5d70baa4044081819f05f204bc604801b0026175c2ec828f05820ffc1c9428f851e009c2ea819f05e20aec08182f9022a04bc06080bf0bae4044009829915a21ce43a08203199d2b4604f8b7101020ffc56847398baa067c17882bb05f20454081812f017e0a3c05c85d70bb21ce41d291fb0c963dac5af840701f62f7c101850110c221fc22c887296bf175c7358c348e7317540cf82f105760be408a8103018202fc1478bff020e2f6c39c91fa8e832fe43a08bd695a3175c6048c351cd630920cfc1030bb2067c08a80ea833f0a3c14b8019020602fc2eb9011188a03045f9819f1b4230620cfcbd30b5616cc1728ca103d231840fa819f08e1040e2ea810305f22b446564b5d838224ca081c11515a20a3c02785d7202202e4627802716be0aec081813b17b6023c07b8eb50ca2041c02c820319c5023e15d808f011205c45ae8cbd05ae31aa5afc5d520552b46147804f07c22ce4568863a9673175417c8ba8964f0f845d4428f85322c9c009828e964f0a640838b3516b604042eb90111672004c5af801b0bb22c9c1c98b4f0a022a02593c1030b5616cc6d082e5025e2c9a5d6c12f16aa0f8459641018baa) (ReplayFast.packedGroup 6 0x34c207ac1b103d5023602d8115011a335a065c005164502ce0588b26813b001405940919a5205c42a8408999da1c2469a82771a6207f413d8d450a3e09d46998f8f0d221a4c80682791a7234b40448adb011b00040028113089e0aec6a0832b098a0edc17d846f011902266948cd70e1234d413b8d3104f234e40fe827b1a8a147c0448122811b0574695404d800a4744699864b0dc2026c1428d4507f23302000cb2919da000428d80ff057601346948235012234c41618d39011a02240b580f51a5a34ac19c8da11a6634d40d181f903ba3d8c325809c811b0244698804d1a5203fc1618d39046a000428d808d165233b40658005033a11cc69a419d846a1c2404680010a362ca467681f90d8a34cc0268d2901fe0b0c69c82bb033a01b42bd40cb84f209fc69a8d330e1207e43624091965233b404680ff05760134694804b00323f7c8f481e91a8634d469982830e12081469c8171019636ec19186410529023616d804d0122335c046409181fe0aec00c80050122025c6a1820503fa34d40a6c5231a6102460f4814c811b0244046809d905a016a048c091009a34a405c87328003013469480b900360e7c1d78ced19ae0004048808d1f563cd410b400180360e7c1d78ced075634ec014804d19ae350c1d08d29017200140d78d4102e63eac0008eb5013a028c328809b1a6a016413b81fd1a6106be07f804d1a5200140d78d35166602dc69c8523058634c20d7c01b073e0ebc6768d43009a34a40028709040a00040b88d2d1a7202d459881e11a8905360d78d308003006c1cf83a1009a34a411a80b9029a3eac64f8eb50002472a0a6c04d19ad03fe00981f101fe41ec67640ff81fe34d4384804d1a7e335c0a68eb50ca2350c1d491fc83e301341d081f11d6a19445948ced01fe34d466b870923fa350a10bc3ab19ae350c8148d3a83e334b41628ced029b013469480b919ae03ea07fc04d1a5202e400d814d04f609dc13c82751a8a34c469c8d3301fe350c28f8f4d1e5a0ebc3388ced19ae2e3a07fc39f0a3603fc79c8f4c829b00140a640cb800a032c69a81f11a6202ce059852283e3013469482c303e10536059809a8197032c69580cf019a00645b48b65029a34c41398271009a34a40f8c171046a02e41e180fe829b01346948171046a02e40d182c305d21a7c3638fcd064e0a3433086911d6a03fa065c04d1a5205c405c80cb029a11bc16e80b9009a34a40b880cb029a08d4037846f03e234c416181a30d5a1c3c1dd86c083e301bc11a804d1a5205c40258141042e195c75a8dbb0d3600640f88d4508fa146c7628d3d0aa615f223ec04d1a5205c411a80b900321ab4138c2bb03d907c6142852f03e1085e0268019042e331c155905a842f35141fc82dc81970134694817100de012c11a801b0cf219ec3278657019634c423e82171d263a2c69d8ced174e350a10bc285150d07c60f882bb0e1d032e33e83bd0d4619e47d781a305861c140ed828d0cc5013611a80b90036031c695806d08fa1fcc0658d4504f60a1c14082851a6a34e46998d310e120bf4026844f1a8236d469e8f5f07ee3d4a065c47d019634d413a82771a6634c410b868d04e2146c7c787cd035e33b2138c47d019634d413b8d31018e34ac13c8d3904ea34cc17e80c90636350c28f8a06842f031c695847d019634d413c8d3904ea34cc17e82771a62068c3f982350172006c7c88f5b042e05342a9852a8197032c064801916d22d941388d3104e6043c0f64a05840a350a138c709089e35041fd82db0fe609c4416cd43104f0ea469f427184e2350a3f9c0c71a5605bc526452b88de0f4469e447d800a1d7c04d42dd9d8a34f2139c52b0a62172211ac2dd04be00640f482dd08fa3514139823488fb0b7412f80190a5e07aa238cf691dae0c6a16ecd31000a2812110c1f92399077e13d809a82470b0c09181de835f07f46a1400585b6350c0d78d3103fa34b40bc817702f634a46958d390586088416e84710ce23ad40028f2d0ca211f428d81de84e307f4138819e8ef706cc114470981460b6a32fc0a323e111f623e80588b033a4c69d42dd82f205dc694865f1a550b6e5948cec835f06bc0bc8d2c835f2ca40d742358e1234e20d7cd2919da0884696817b1a7205f46a081771a5602640d781eb03d246e428d82bb1a8a197c338869b0b0106be696817b1a7205dc69582db16c62d9c0d781a5035a34bc699831b05fa1dec0c6882d104e129c0b386870d0a184c36a82350fe641dc12942db965233b41108d4319da05a404c8b6916ca2cd410182051a8234bc69b8d351e220b6c16b82d305760b746948d391a5a05dc7718d2b195e08fc32f8d330cd60bf47ad8f5f029a34f42379060966b05f469642219a5a05e466b41e1813632ec14182791a6634c469a806f0346078405182211edd2ca669682c59a6e02b409982c4964f0ebc393d2051d1511f61d083a7073e0d3469d41e18a3e002623e8d44800f05c402582c3000e3e243568faf00160782003c00700121c9a582cbc11a592a1e6a283fb07f2350469e8d3f0736424c7628fa7098e15548ac4457950e2c1422b8ade964309841168292816702cc6964b1f80de09ac7c44adb825234da502c26304d234d45028d328fc70d4c64e475582f62f52246c48d00c91c2616b8d368d8b01bc7e3457b867234aa187c3e72205)) (q (ReplayFast.packedGroup 6 0x2d961e3915496c701bc90e4b5382fa2d4a5afc4ab17f92d462538162968f133c10741d3897245120d5c1ab03a52d1604f91ec9683008c9054b3984f23d1259ac11923a52ca62588c06964f01ac6a54b21882e4852582c60b1d8a003256dc5d9187d2b460d3919a8b23181c2c84a878ae23ee2177c63305dd1c6e251871a8b2715842c94a4d8ace3aca50ec4ab21451a262ee8688940b182c799487b8552438a416c4ab216d20a62a0887a904f07340e881a724351fce0538bc48fc30eac20647d180863ba23e6c27719cd1d7e07380eb008a43423a5cd53046e3782399c48b07a11c9e1a68f488e230d7c06984428e1321942a18ad28dc307ac72584f10a251b7625386428d8f03941c084428d8b087475e46c1a1a20c3c60346b58aee300a355d2171876105c2f38c86858b176416246a5870a4332351cf050eb51a6e06f84ab02c11a46747813682271c44089448d875e02c413b8727091a17a46d08bb3234e1152346c0df146908f603b84ad0d4a08f233ec37b1f3519ee1878b888bf72f3480445e7a236138a172c5e70bf503d617282e7050603d233ccef517ee0c0a332c5df0cc717347ee46578382174c33486130d921ae4329d24f0a0d190637882f08c07171415582a90b733c647cd459d844213dc76c8f508b030dec908457d82aa056c0c1848e836b15f40da88548aff025c5bc41b5836a15f41b088468afb2e7c0da457b864628721b6c2030a0201647c3836c8ab30fdc666455383462d0438245058c8616742824551818a41e2295c14922e20c4a28dc51109de4422284c6330c0513162b3847d8ac62c4a21cd22d1d2d0f0e01e902082ef03040bb8156876f029c1aec03d01010c9e427854315010bf60ca8df885d311645f842e38072019a16ec35d079d0b6e2b786371cf50b1631b8c88857b1584752423b8b3a39fa11ac0d720a9083e107859b0b2e2ba411a8aef12a621c42a181c105661ad436485090a0e08ec2b38a7107fe2a82138c1c110e108ee1b2823b04e10a56311862f249109d60218039027508d614a82750bbe26b42ee8af309da21c42eb85db073629c42a382351cba0a4c86642358bba2bcc1cd8a71073a177c4d685db08ba08d456280470526105c4778cb304e50a562ee90c515e509d62ee8af309da454211ac45d046a08ee20b8ac4846b117411d420f95d2254c2bc85dd15e62bd413a90c5219a011c0db84ed0bae177c4d6859b0bb6165c4388235080e29c42a382b30d6a1b74149839d11de0a5400f81c711d215942ac820f13fa183486b840116dd0a56087916724663c2c260429385a607947ea9219052508d643885dd15e608d42a3839b14e108d62ee8af315ea09d486290cd008e14bc11a4293a2ce1f8a13ece4f1c6e0bf46e942358bba2bcc2ef89ad073a23bc11a427592a62bbc43885610b36150c0e08ec884e30d7c1b2823b990e2b1211ac5dd15e60e6c53885df135a2fd43ee84691cb9088600d8ffa842f036406b894483e30a1404d41e18fc21f420efd1b103be35bc08e8cfa83bf046c08c8cf683bb105c83e41af8956037c7bf8438833f15ac85c419d8ad601dc256823a829b0de47eb41238aea145a07fc5b70b72305a065c25d06be06dc66d409d8c42187c38c83f4812317142db82e280a300fc028408d850e33a2044c0c102ad016e1f58083009b005c1e540098f763652003c2c303b500160d287e280031d7c0008089009a34c41318b2919da07e43848049000a001c6a1809b050234cc03780091f121b14327851b174e1602004c007000a026c1438008800f350c0038d3d1a8a0004044804d1a62098c5948ced03f21c2402480050a3e078433280099a7205c40ba8ad0800f35140008089009a34c41318b2919da07e438480091a72001c63c83a11a8602440cf844f02ea3502003c51b009a02246a280091a7200046988263165233b40fc8709000e34a42278d3f1a8205d46a183a9033d00260008b2919da02240268d3103f200140f08d42800302240268d3104c62ca467681f90e120014000809119ae34e465d8d330012016c6a28e931a7600a4029864b1a863d8c28f8f8e80b72a1c004c0091a8202240268d3104c61c245948ced03f200040488b311a710026044804d1a62098c3848b2919da07e400080911a7200141fd800880032ca46768089009a34c40fc8001000a2da45b2805b02260aec225844f1a7e35041fd83f71a8a34f46a1835501360ea41408d330cc23d8c3258221174e008469d88ef20363a4a02dcd37025234b2026c08d01122ca4676804d140a097c1428d4504fa34cc04e83a10e122ca46768001019603fc325805b1a6e34b415e8cd681ff1b842bf40cb850a35141fd8b051a8102762a98d3d07fe424a026c08d04fa34cc1428d4501121c245948ced1a8608140268d2f0e962c842a986ab1a7a193c1878ba71a750136044808d1a862ca4676820504fa34cc12f87090002069402691d91a760e9c5d38653013a19041498d2d041e20a45e082b6813b2ca46768205061e34ec1d3884a809b06940448b2919da000469e804d174e34ec023834d003d0236002809a811334d46a1809d0112001428f81df1a8902265948ced000a02240fe814c8113032c6a28b2919da001407f8d31185e026c699808904f23e3c69c86911ec64034349864b011a2ca44138cec81ff0014291409d813a) (ReplayFast.packedGroup 6 0x328c6108fa305e51a6e584896714a628344e384a70ba62e7a268c31d035e3e0424885e90bda13444ac89ff159e25bc304923089a32e1c82184d10c12267448d44d189a224a44a48a3489a3129c5f3874908b249c2248cf81063a06bc20f862f0d36124425d84d1170e410c38589591236253c253860922551c2e38589ff170a2b3a385c99d0c12129c336870b0e7a252451a89f509a63f84765915907362b7443485dd0f0f08042fa44d18c5e107c34d84911f020c740d78b990f0e107c63480d304421d7c05f80c30f6a173425d8afb12b2246c3cf84a70c12119c2684afb95f627fc3048fd305421ac477286d11fe60cfc595832106460e7c5b289b695f7129c82284671d361ec23daca4312521ed4253846720891e1e18e81af1f0218bc34d8e97083e12445cc84cb0c52186c61b80e301ca10fc069917b0f0e06cc7578afb148624a44ec84a71d352bee2e6831d15f6256448d890f094e2e7e30483230e912bee18e8afb13fe2d7c4db4afb894e43a40b3807315f52e665848967141a129c5c8c2a10c12451c6344787883e18bc21f834f0c52186c3c38b2b21252e360d887168d370c745c680f10d36129c2558c69159d1a6e18e8b8d01e23e0434d891b13fe31a44ce469b97220c745c680f1028206bc3048b9912521734337868518d21a6c51a4b99835e2e442e6831d0c1219b43858b8d01e212ec5cc895909a61164634894e973318240d78b911d9606dc0a08a1b041a1734337868502c6499c0398b938516094a5c8c31d171a03c40a08f81035e2c244b38a0d094e174c304866f0d0a31a434d8ae2971b0c745ca8394970f259c5068ae3170b182430049e5894e27925c0ccb504a52b66314861b15b12dee191830296f3129c5674b698c4618b45bc4815a4e20cfa3e4c5a71dc91bf62e280f48c0312ac06f86fc8afb12ac40a41af9f0218041cd8b8116f618045b4831d083e18bc0d7839917823a2c09b9093087106be5b484c7032a15f40758b8116f618040d783991d161f225c0c44f16d12dee1ff86008def2c1c4168ae088af49042b084568c030c7437b8b6909961804085862f16f63a5c63c83550c4618b41e5863b0b1e10148ef4b7b899617b420f86290c36188c316927316ee0e7c5b28b7f1fc6163a300c57d16d2131c31186011f020be2300c1950c021eec6fc4b798c76163a5bac95923ce2b3a5b9caab105a2a5a5b4c6f7083e18bc18e8c05172a3c925b2c6290c3609cc1754a51905a2182514cedd0d3526764fa882d1419244606f80d70f551bde2be81af063a08ac4ce86f712222da43178b651f020ffc48d829f13ea40d435c8747141a456473a49cd96e62592488c62f0c22272c4e6891116ca037c7c083ff117e284483446f7863a15f40d786f70c5e18445148b6512521a3451a8f8107fe294c8ac90688def2674528831d0c5e0cc42be81af0c5a0c8c5ba86f7098e2da41ff8f8122b2471a37bcc0502822e5437b8ea721952dd65ba81af12b210044a14b759f022674191857d12ce41344a7499d921e0c740d7857d133a269c4168f81138d26764ce862f16ca241c7c0899f01be18444da906913070ffc4c14b6596ca131c1fe83b096e7037c4f84a5196e6292c2b08a5096e70c742be8b730ac21d0456b895f137a037c8314b7396e615f42008965160e2b847c0882d16352dce18e81af0afa28a45b4ca97128627b44ce80df16bf0a7c1918c9095b309cc1734787883e30dc56c843910f631e22bec57d0c5e0c748438786956b01f407346cb832a1b2a3c3c41f245e3e9a365c3310e7237ca2bec57d18d2034c31186f10f0e06bc18e8abb13da06bc4a18ab31fa61ae43a381af0ac21b2c1cd8ab48afb1e1c18e862f21aa15f23e4c2f91a0a1f222bec41f087215f46cb844495f718ec12947878c5e0c74868838506ee107c3c38c6895bf0be407a4ad98d8230da0d7cafb035e0f4c634862d234a18bc18e841f0f0f0f2c21c43b1883e30145ca8706835f3e040d742d185a20cc20d7c1af15f6158c1e98ad90762131c8ac43b18c5e0c741d88b951d2e47841878f9a87632b6431784c7099618ec31686230b1e102404d8583050a2cc40cb831d076217142db91e105d603c405987868763188c20f862f063a18a449f8f9b03920dc41d8830f1aba10e43c3c6410272077c6f1878695b3107c18e862f180a2e5450ecea71d2a3e6a1eec2610e6106be5b48afb0ac60f740d78ad90c22425a1eec3dd07a6107c18e862f1da6440c2be43dd96d22bec2b181af143a2b641b883830c520f740db850f1aba155c4d14ad9863a433487389f115b206dc15088650a7a419250ecafb15be28748734adf95f60f7450ec1b714390f768628e92835f2da457d856307a60c743178a0915be0a8406f81af056a0d7c1ee86b71f361a148f0814116bd2da62b18964913f257c44f8ad695f72dcc2638b690ace158c6bb896515f62c444168ad296e70f4c20f862f16e3424c2474b698c4618bc18e8c6916e20f4c20f843921aa10fc5b984bb16d12dce317831d0c4630149078b9517061d7c81283ad0c8204f25b8d001098e41fa5b6c141184d2da618e8c6901a6159c3088a0315fe257c7e986b70dd213523bdc5bb0b6617042e3877a8afb15f424a40cd819a056a360c0e301ca007a355c4b50d5509be25886c0811b02d4046400784de001a5b3c5d92111))))) (q (q (q (ReplayFast.packedGroup 6 0x9046e68dd504d6093c5938d4d022a2f0409781290266376c6ba8da3177234047f4804b1d8a027c7b880f11bb102f618e81af00ea0a540ac8033017a373c6e880f704ca098c6ea82d71b9503de18e81af00ea0a540ac803301ee34040998dc681ef0c740d78075052a056401980bd0216368c15d8dcf022a028c07b8dd505ae372c0fc8dc71e6e2f040b98dda81ef0c740d78075052a056401980bd0216368c02585ed0576045419081711b8e03f40c78bc11ee2376c8ee82eb1d8a47446ec8dcd07ee2c7a05ec075063a06bc14a8159006602f46e840f187ee3e2205ec6230c8100ce03a862f0c4600cc27180bd01e204a4721862300ea18bc01984e301e204a408584790282093c73e40f1817a01d4311862f006639c49038115099e06bc76280f1052e026a078ce491c8e03c46d840bd80ea188c31780331ce2138c9038115099e06bc18e80bd028e03dc7628e691b7a05bc12b86730d4e0cd414389750985051e085833081ef045479180f702da36fc0b783f7028e1a4c5b182d082db045479180f704c208ac0b582570cd619cc75a8f910d4e051c0b6821516c6349c0998e5a842b0eec0a5821482db05b41fc808d1cd905b612b866b197e3ad40b582611e862d8c0508d271ad2029405583d31cce0d141df40f79c7e36bc078c16f08ed02f603a862f0c4600cc2718115099e06bc11580bd1e5e092412880f102da08d407b8491086a38fc23b8dae8923386c6d5847788f60fdc7e78256886b04540d087050d3e193c7b8865f04ae0b4667e81331b6d03de71d8e191b7a068407b8256846b04a40938e5704ca05b468d80490146396c036847b07ee0212078ce651cc638e40b7847b07ee12f438086931ee22d8c12b8d211d5236e205ec0750c4618bc01984e3022a133c0d780bd1cca05bc0788db904ae3b143398e630d4e051e23d83f7097903c60948e4c817b01d4311862f006639c427192070282045405e80a101e246a40a382d1046a36da168c2651e860fdc72d414781e2051a11ac4791cf9051e0d78ec51cad03c6050826502da0a2c03a86230c5e00cc73884e3240e045426781af025e04a409980f1046a051c762917d1b7a34947d68e30846b36fc6938fc51c6503c6050826502da0a2c8e88253034a46e476280f1028e057c6cf414780da11ec1fb80851e86012467e40f19b7a25d47a140bd84ca04546b48d61025e04a409980011a8e33cc12b80a31d6a3d0c32883fb08ee35ac0f88d58806708d40198d6100ea03c426e8033017a04f409f8105051d00ce11a84dd00da03c403a8115035e00cc02481471aa635fc797824904a2093c14780ab1c0637ac6f08def017237fc0d080270c72197a0a3c04f01a6113c09b403380ea137411a8033028e34240958da8828f034c26e807501e604dc0a380bd814a0ff47a34033822a06bc15f82571d6a00cc05e813119e609241288d150342343a05ec001049209446c681a11b0d00ce15f80bd009601b4019813105a100ce6798f2f04a202ac6928d0f0066348a168c06d02823a0c7978251015636746c380331b3508d626e80f100ea06bc11582351bf10afe15f8125026233f215fcd71025633e211ac07309ba05047418115024a04c46d48d0904ae19ac75a8f950ca20afc5a283d30742085c6ff83d71d8e380a10bced30581051e0a08e82828717b47b2826c81e301d418e862f0c4608ac35584dd01e21c7c6fc40f18a422c8461d86230d5613740788623187604c435584dd1bf103c6314861b028603c20a2c09f1d71050e0718417089a3a4c1a68fff027a045416886c1036206cc6d48dfd1bd6154c6f340f181e2371a08fc2170f96037c3cc40d981b224443c940d981ae03644894075899e06bc18e862f0c36188c21a80750922138c344816902f205ec8ee8ea7023e035c2ed80eb146635d46cc8d711b3e050c4f789f520d21a6a0a1c32302961c3c7e584be823f1f743d8814b1baa1ce479d859f0fad01d603a862f09ba0c740d784c902b210d46e3806d0296051c0a18a3d0fba035c6bf8fd31bf203ac35b8417190e2c8438f86471d0e02ac0738da9023e380c6a980c3013e1bbc11a870b0d5a0aec191876680eb13740d7831d0992056421a822b0f6227f406b8dc71afe05140758417190e2c84743833b0156039c7018d091aa6030c04f80230dde01d41dc8a0a8ecf0cc46fe470b84be099419a8dfc80eb1d9c4f6807504be100a377c6290c360fe47038b7f1d251a6e8f18a0c8cff12840b086830cfe3b6c37c9030886b06bc18e8435099205644a9891b029613746e34435835e0c74317861b0c461244271868902f205ec8ee8ea71252254c3cf891b086a052c4a78dd51e761ed2344d2070322138a2edc4171d2a321a2cfc5e109a33dfc76044918c5e188c903904109c510e63ce80d901ae25320d7c31d035e40045ca84c71712107c22a85e9080e31e20d7c31d035e3e0424885ed09a21a6c2f4843912b227fc5218b03136e2e441918ff3165629e429d8c008873167c21c89288b3f18bc18e841f035e3e0424885ed09a21a6c38587b5087312442f6831d0bd218bc20f81af1f02176c268869b0e161f4c2538b9112f20a7c8a486ef0b3e1ce461b843f0872038c072835f22f61a2484287408f6b462c48d470b8b9a0cc43da870b12511ed63da89d912fe129c30491488f6b1734198870b9b86) (q (ReplayFast.packedGroup 6 0xcc0d7862f186e2af406f802b159e02840d1814b157e489442e402b81be06bc019862f01a600ac61b8abd016601d42e680a11d3a1cf40d08147133d068631680b30c1206bc019862f01a630dc55e80a11d9606dc7d885cd1d3a1cf406f8fe10346052c56085dd0f0e21720a3c03310be00d456480dd8bba14f42fa40a18c5e034c0158c3700661bdc2b183ff16e500d6314861b0c5a421479084ed22b900ae06f81af0c5e034c61b8ac5046a02cc12780dd035e00cc31780d3186e2af42e6822b0296068c0a38035029607dc19285410a8e00ac31f86b70d621a1437486d116a244cc1a180a10cb100ae0a581f7064a0a8401585f70b323fd436186fb060a084c241402b85421cf43a287470d021b0c37486d716a20c148998343034200aa0a3c2a10bf2419439e8747036e1a0436186d716a20c141a18073028d093e06f80330c5e034c61b8ace846b17bc019862f01a630dc8ac42138a9e1cc20fbd1c1067d068e3048fe11d96184c50d828b036e1a1c106825300e62d42078c31d123502ce18e80d30c5e30dc07840758c5e034c61b831d01e200cc05980d30bde18bc03a8c370cb501d6059807501be24a203ac1af016618bc03a416d8c5e43b203ac0d3186e28ac03a891e81670c8c8258323054a18242ef80d30bde173401981af0c5e08ac61b8abd01661ac4361866d06020c0c600833f059a1b4c367811904ae1afc33582cb1f2209a40d182130a9a16a4215816d0a7a07dc86089570736252a0b6c1af0296217205ec2f1027102ce1918caa806706bc0b691e3017a00cc059824f01a630ec13a8323054a08d406f86bd0da21cf47ec886884eb0c8c4a9814b0c920c0a127c0d31876259c06f8ae2816702f40b68033035e2d7c1918953029619e2019c0bd035e0c74311862f006641748f1824f141a177c13a8417187614842f384c913fa246c14f84a11de63b9414a89e10a7602cc5034295a4ca2cac50182878ace27b213ac0bd063a478c1278a0d035e18b482189ef0bbe41744fe891b13ea0a7c76a84111de648c435786b70b5213ec37184e5140641b421b424f863a034c61d80f0817b00cc18e81af12f226b44878f0301a630ec05e4235854a1ac436182b50606034c0a58c3b04e9040e2648102820f079c2c191508067102c01985550c5e188c11a84e3049e15fc0c88225020d093e317862309c600cc14a8f7516d108d601984c901672f842c18b6880bf21a4445845d109d00d65348935042a29c2019c0b30c5e00cc311810b021e03dc61d81110d1200d40d7823523c6017a11ac10b021e03dc61d8234816717b414384c9049e188c31782d101662f0434442d1835e00cc05982d7006a1004205840701d605041cf80172042018c16880d902961f72059c5ed01662f0414340b3880e0e7c059826b026d0b5e18e81af0bda0a1c264815909ba3a4c2908407073e09ac05981371b8a478c17c42d199de0ca2143c455080e447a13acac501be254a0b8c1710a21051e1068b9280bf12ec02f87dd0fae051c3cf405f80be118457b821512cd017e4a7805f158908d62f0832901ae253a08fc14b023d041e0bd91dd167d00d68f1803481ef03ac59080e681b313f467a4035835e0c7406c84bb20ba041c4fd8919094200d40698a090ba610044f585630f9211fa01ac31d020e24642e981af13f600d408580d90c5e03dc25d862d187604dc34889f301621044504847f13d60ff47a38065002e4422083c03502160c7407b86290c3608d409b8691020e09d42e284ed1ef509d618e810702460926058840701f108d601a831d0c52186c08382350492101c135839f09da456c804812284d7006c00b80ee84930b048f9915a846b2c8429080e3031f302c1304107906e246c5058a030ac2489201ac2f9006903de5e080d981b200d42f6862f0c52186c3119207046a4774753809b06ae03dc1758287080e45441cf40f783ce101c1cf40d9806a18bc31184c91ce20be201ac62f0c4600d4264811109c647749144035806a17b4314861b01b2105c5908c3b0442039c47780bf15b203d206cc6230c5e00d4344831d01b203ac26e8d78806b0c74314861b052a042c0c7824904d60aac8ee810701ee026c01a813a820f042c09c810721e1063e0c780b121e109ae6158eff17e9092608585ed082e2c8461d852101c6098427986fc82db186c18e816d1252092413581af1876034c4ec82b50d6e1a1477a8a3c84d70a7414f82a11e7625a2130cf3b069a23ba128c5430a8e285a124c249049e05b2124c16d0b6e30ec59084170491093e7498520849313cc05f8455099214a45b442418c52186c86284ed06ee454c3e8423589c604a40bc868882db28d48f1831d035e00cc0b6822b080e08d445f892706963bd43418edb236908d622e89c9123a08560a580df145105c660581c90a3105be842912e82db478c51d845d080e284a0a3c4a1029610442408fd280bf052c33f4035806a005c1cc8064806b042c18e814304ea017c01a839f03ce0b8459c8b80828723bc0a140f7863a04bc07b8b39066a32d41418bf505560a3c804825281ef04bc08586290c364684520915b23a20a3c80487cd04a503c648d80df13e902f648780df134d01d651a868d09a100ce18e81af00ea0a540ac80331ba202f418e81af00ea0a540ac80331b8e2ce40198075063a06bc14a8159017a) (ReplayFast.packedGroup 6 0x8cc12782451d3247a41698272849f14c4311861b049d09161198531048a185c30f824f84e63b8416982f0848b08cc83d801502560c5c7628bcb0e0e09cc2658245049d0c5e7a3823320f600547b0805d002604ac298833b001a09cc22a82d303d202641d8831702ae1214263842587ea10321d8c2d305610d1e1d181b50862298c2a18a66846741ec00a8f6100ba004c7a3813302620f5419d86250c5216cc31383470762096c1898ec502b644245f2823287633d1c76b86290c4a0f5402b825c868f189c2d986290c3a18941d891e9068e47421d8c52f06260ec426585230b1d08ce5d18bbb176200045d7823317410ff6220861904e50cee1d6834d06760e7a13ec27d1cc2282a19dc33b075a00ec1ea834d07b214c491c841707f2038c1fe81b1003d0ff67ae921887f30f6461b8fa70c563ec41c843d987260e3c2b98fb087ab00e41d7907a87770c7418943359ce61112194c35723550c9636084428607182c2e482d7884e109400f40c5818a4022168c03f03a10b363048a0c8597364468c42a582ae0c6a14ac62321850a4605182051f062e9a143c7ff0ff60d943fb42758bb22cda134c2b71651098622e8459118d093e009805d0136079c1418317056108d62e588f7100622740e08e1c842b47fc41a42138fbe20640df81c1113906be0008d8d045e363a0d1cae308b62c220d0c331221e31fa0b8c81f1046116440e416d8aea05c48428f1882cb43942538c22828f051c558856b11e9051e2b4856711b1047e47d88f50aca2c4206ec1b70c7d02ce3038609122901d62e7895a806b00ac6bb8967063a35dc0158a0d005606bc6bb8af71e0600ac6bb80df02da2b8a019c4171d2210fa015c03500ea02cc1508609005600cc0d78fd30d5e1be47d280dd023e3bcc2cc820f0942052c7728bef0906153c583411f805601d4059803501ba00cc2a3887881bb3f4c35b86e908c63fb201ac075016600ac0d7803501ba3f4c35b8685054218242538ef51dca29c4317926516562bbc2b38aa081bb01d401580b31fa61adc3428035006606bc55e8ef5215a2b1201ac075016600cc0d7862f023e00d450a8a3724ca08545164035823e00cc03a80b3005606bc7e986b90e8e051c0a58a6b16be26a401a8ae501ba21aa0a3c14700ea00ac0598fd30d5e3e941508b7b023e00cc0d78a6b041e26a4779803511762b920a3c075005602cc7e986af05421adc34286f9023e1824019862f09423b940b2807314f249940a383d917b22b3a0a3c075006606bc317926516e618bc316837b0a35047e0198aff023e15840198b06823f01d405982a10c1200ac01981af023e3a6c77984a1041d047e2a18ee5157a047c2508a6a823f2cac89f407980f23dcc7c540e18b9a3eea059c03301660c744ff40b3863a02cc03a80cd8bde2672059c1af063a00cc4fb8075005618bc314861b0166273c30380cd01c23ed44b440e1835e0c7401989f700ea186c314862f0166273c30380cd01c2274c2ee870d0bed038630d862f063a06bc01989f701660382078c2f91af1038620b8c37087e01141af826109da0e6c4e889d501422722067c417186e1b041a6843e819b105c2338463186e10fc3d289c906be2cac932836f139627443608567213645244e9887b12d102ce0d7831d006627dc03a802b01661c342fb859b056a419c35b40b38c5e30dc18e846708c603340718033082e10fc02281af13ee01d401585cd0c3602cc145905706861b4436986b10e7e0ad415c85a1053a166c3368adb0bea13fc0678b2b24ca279c500904f01ba20ca067c04501c102ce3178c37063a119c23180cd01c600cc20b843f008a06bc4fb807500561734314861b01660cfc36886d30d021ac439f81671daa0ad415c80730b42166c0db8dc30bea094c27f80cf01c325ac0c789dc819f49941b789710d82475490b40cd882e10fc1af87a7165649943d487ad21360e6c3d740b38642105c317843f06be30dc0d7831d006627dc03a802b0c52186c06680b302ce01cc07085e920ba278493280cf0e8245246f4897281c3038c18e86290c36364c3e886c10366094a067c61b0c520c843178c37082e10fc066831d165649943a0831d050d02ce34190e91db61cfc76a82b5057225ac2cd92650bea13fc4b84075863a246c0198959035e254c0598033035e25440158074819b039420b85ed04c20d342e28b8d0d8101d677a86830d0e1a1433a87130daa01d4494833f0646033425d84d4819b253c90b890e81671e7c078803312b200cc0d789510056254c2338ef50d0e1c4c26b407588b23b0202ac0ad01f100ae0a3816d006606bc01580b30bde0c740d08957019a01540ca811f1b8d01560d0814702160c740d780cd006617bc0b6802b12ae02cc03a89510c5e18b44a9805520e903360ad80cf0036033202ac14b022a371c6d18133017603ec680866b1d6a0094333865101c2084c49489590296182411a80550a8e068a11ac2911fd5084e403880f1ffa3faa0fbc9350a8e20620d1d1130bf21cf434086ed0df610cc5ec835f07aa0ecc4a18b5100e60fd20d0c16d006600ac0d0895908b2253a0d0c16d00662dd40d7802b0066254440c81a10e1a17e20d0c1470056150c29e895f006a258a0a3c02b00ea243a066c5ed019a0564835818116ca0e7a050c5cd0a82256a015c0df02da28d405980d30b9a))) (q (q (ReplayFast.packedGroup 6 0x17fe22c8780838b001427f856d038a0f061bf85fe838b196c74981c48513062489b41c589fe00141ff865b0a3215b430182890216175c28885c30b7a13bc2788ea7079607140b681c90cf219c438b80c122e206241e0863b091907162f685fb038a19aa28cc56d1d26146233cd1f90cf2025c0404679a3f239dc5308e4b01322da412c467187aa19ae0858c1d178204da333cac90a7a217a32fcadd0a7a21a232dc39b000919664688459119d193e2b68f9b164a144a2f8c0bf01ce010c2f84649a3063bc2323d0b504b118e64778f3a8c5b17b420b853a8bff469428885c309e20c922f8c5190a260e2c605452585c646bc28c44bf86ea3e6a02ac13b00aa04e2002c00501890a4e277839e851345d407e8bf4818b46247be40058bde13fc86690c5008e13b42b685d7000a17c48d2841721ae45ac90c8f090819001686690c5008e0e141ba88ef018a1eec002860d243214947848ce4800b13b42f585d7112e456c002844b1c1503162eb90cd218a13b4023837511de0a4c085838507ce3a3c1448897065203140f2808d026d0a2628e84bf05110a4e08585eb18560a4c17545f1873a0e3a2d4c5672389125e16b84968aa712bc31844ff89fe154a243c5cd0ae616a42f8853d148a121c50045f1905e121c41d45a98b9a14d42a1887510623f8441e433b867614d42a1887508ce1e1219dc5a908ce0cea2f3c5f70e8a1ba42f384d70675179e26b88748bc3291429e883a8b9714d42a1856710ad167e2568a8e8aa7154c2cf433b867621ca2d4c7830a7a1f9a2cfc8810a7a2c3a2bdcaad0a7a21522b9d02f0a6a150c25688568aa714d42a18884867714f457c426190520984414833b108d153e09c813d006e41ea2a6c56f0b1d14ee2ec85c90c32110229bc2890a3914c62ec8e7322d514be2628ab28a4718b46af451b865a0cbc04d44ff87360c9a27dc03504b51396204809a89ab21042a18a4a89a312e425d8441087e0dcc36044bb8972106c73986c1070e111a141c4bb050629f2261c0d71af10b4612a82d104b112f62f782f905f90c9e1938547097912fe7988092897b150444044bb8506158c52c449d821e039a248c8d30cd9123631586210b1d121659083910a4112063e8844488ff24d42a0895e88e3106423844798312026a11ec56b047911de1b786c088e3176430586a288b712942518a8e88af0e045b544358c0a2c4a216c4a7125d10ae2108ffe884f443c5b3442586be1482207c4c707290ef625a84e287631584544435181be3bca0c3c18712f6061c2bd89c8830f2784191898e83070a9c0c3818308e20baa1a5c4a70cc50d1e1af80d318910cee29e8a7a86570d7c0698446862f483c3af42ff894212b452a42d3894e261a15fc4ad094e295a14dc0971d3d0a567579058850f107c92342838ace158452d427d8ad2158446442618a8614d4424425389d20ee4208836709521fd44ad874d207617c417f42518c0a2a22127c351091d09165338a5d14fd08d61b990e083cb07948a7423381ae3bca105c4b118bd081e2b1866283ef181c8db41b58aee09720c5c8b1168905a60b4818b161a1514541418b8a7e14e453f4169909a21fc29b888282bb175c306910120bd04ae2ec915308761f4207ec4f1034a144a02ec0b100ba017e01b806480bb017402f812b016203f40f38ce9235103f602e80b100ca00547a383d5067614542ff805f024e14bc246812b23ba14c422a8423072a31248f481e91d8a094c04c828303160a942c7815d0abe15bc07e8169170e43ec0da870921e61274863845d151106d68408e7d1b16037c1a382d31e3e3b0a0b4c965153a07dc929412b816205f459e405f816214bc19d8f4700ca00540098169089e112c084810b0a46017c0da861d031604ac13941b58b1e18ac2b784e30819062e30f86210c6e10920b4c05d027104ae15b82b081fb171c225841f02723b14152919d04f9017e7ae911880bb01742aa82f080bb08cc2e3907b002a3d8402e8013025604cc29781e700be03f4189841f089210b404d405f8a5e017c07ec62d006a0a5202fc2ed03ce08cc207907b002a3d8402e80131e8e04ac09981310a5e0f5419d851503ae013c11a862b048a097414584731892107c224816903160504103805f10c2211443385411c0a380423181b5096e217a02fc2ed00be202440888170a821174702405f85da0aec08a80df02b60bec02f80fd0ce20ef46c18d81065635ea02fc05f057d081e62484990a2a420412790fb040e082c34b87150cda131452f8ab315723ca454b4207a102094434b820704c2151c2a18a6d14fa1d3452c4261a10209842a28b5c84c32c44558874d15d9094684086fb04a22adc33642518a8e150c5368a7d1cf22962127c499210212dc87d8261049e378410389570d2e1ac433682b908ae151c2a19002849f093c12882870a0237fa143cafd1fd62922128c5470a8629cc8018c84849f255c0e092410a8e48f2122c52f0c4218ac14d858e846b0bb40f38f47026604c41ea833b0a2a111c122824f053608d431b8261050e218c6ee828d142209441a58d86850f0a1c8ac8de0850f0a1c3a58dee850f27044ab81c3207a2182130d1591c0908d631b82ed046a0bb409982d3050e098446542d38ff623cc46e42879bc237fc14382011bdd093e30f8f4707aa163412e42459fca16c48758ed68467) (ReplayFast.packedGroup 6 0x413c49d46b79f4219b2357c5650ac62282356c6dd120d1aae2b2924c8d4f27a445946a39dce2592149c4ed052509862e9904e83070cbc0c1416984c205a211dc595047513d625f88ac83cb13d40f2468d816a2d4a25fc4ef097d074e20d81d28cbf12ac85445058c0a2fea251c5cf0a0901260248f1a86db183482f4027804e0db20cfc4ad033d0ba625182e88c3f09dc37042bd8c0a0af211dc60f04750d062e983408bcf02d492245cb8c123b2a2bdc5610e3515ce2548a4c8a7b18dc87545358ae20b1227fc01700fa011488444d58b920d4c21d91b2890f117423487d688ef129c56544579342128c4d74447894e12b4553441d8c3e188c12a43b5895a1a3219dc80f08b2202a0a7c90708b224120a6c4ab095a24da068c4ab2165031625389ae817b26bc4d090b7121101861bc84b90aee3bec0a68c830836107455a910880ab12b43e2402b8bde0014178805507fe101c06280bd029e15c401580d100c20a2c31d833b02da0f041da819509fe0434379433b8a7a0cea030c0d100aa0ffc20480050bde0bc401590b5018a403c20380bd029e15c411583a10d4e111c1bf83c1039206540308ded1aa2341c6f28df5005a15ea223d1870b9a15cc29e853509aa1d22068c02b00aa02f40a780d105fa197c156816d03a20e040218c4881a3053c18e805507fe102406280bd0ae2191c0a4821d091a49940158055017a115c0e8402b80aa0ffc20380c5017a053c015828b0c76096c29e80d10677135424340d1818a015420383ff017a096c2b980d084b70dfc87340d1800a031488a805508120ffc20380bd029e15c4068833b0bcd034620b831d0d8e020412d821d0d4611dc068402b829e00ac062805508120ffc05e814f0ae2191c12e814901560d7424684468af7098c8f240d19ce6110c1b7910f01a2007a29ec5cb0af6158c43e853d16151a9e00283310a7a1f4c71181fb1c81197e15782fc817b015420480bc884f109c8a691c31e8117860a8859f0926171c706459f82a2125217ec63b047e0c6217ac4a7125242dc51a41e1856e124a05ec055080e02f400285ef05ea0e6c0f082fc89ff001436540bd80aa053c27f816d020a00ac00285ef0b3e0abc2f0819718fe030405e45e1855e04142118e0d1439167e0028055073617bc178859f032e197c6fc459f800a01540a785ef05e213fc842839b03da02642c2865f066238a47268e5f0a3e1f4a2a1c4ab0b3d053e02a8407029e015435384fe8a6b178429a854310791a9e8df837f189a13c437a90e68d47105c1cc8324838b2b7422c8b02829f053c062865e829f031402a81c5094e0ffc0a7467182a644f20a7c8db000a44545f3814f14ee19c232fc1c508b2197a34fc41f16e11a6e8968947095224e234bc9b708b2269a349c4a7095a2652341c4ab094e267a333c4ad094e214a2abc557114e158445445578aca15a44dc44d5800a1d042a184d50aae0c8c41245f78aca2c4a2abc8370a86280a213c60513890c9e25584ad1321061e25384ab158d03161cd805580aa03120a7c5cd0bee199c39e412b8ac624aa02ac683064e155c2ba91a500aa13b4823842680ab1a0c19385ef000a0bc40a78187066232942ab84ed208e42142ba91a5003e488428885e916ce04ac06480551b660b8c16587be884f18342134689814e0962341c14f0aae0c9c35290c5036e001434986830d220afc3444693800a263a348c6911186158c46446918aca15ac52d468984a2173430986b9218224d233fc4631fe239d20a7c557029e19fc2ec84b50c6e43ac00283310ae22c1401582c48cff053c2b88557064e13b484291a5208e1a24887867e8d13053c19385ef000a0bc4842855709da411c2b891a5003e39cc19891a5218a433427685d90bd2486409585c90192015429281951be6341439c4683a19a0e2c2b691a5218a13b42f48417187604ac0ae8331243111fe25684a11325053e23f8557000a43341c5856d234a13b486285e9082e05748828331001a44d45b340d1829e03422a0cbcd02ad11fe2ab847f0d06150421a84010d120e8c2a085cd11ee3c7c559468d89422a6a344c8d30bbe10d425a90c70d123c4a341c541000a26f223fc541000a10d44de85df11ee11fc469902f218e0e8c2318683154511fe2ab84b90a8211fc2318afe88ff00142a089bd0aae11fc2ef8689a1da436a341c5cd1e3d193e07580008aaf0c9c2ab864f2245155e19390c5036e00142ab854722d1155e0028557104919fe30690c5219a011c27685d70bd20d4c82f451d8a3a48622abc557103119e618e85710c8f191c12a453389e614ca054c0a906b914c673b85308903105c2eb84ed10f6456c24045158956129c4a34357803e302c1ab44818902040e1bb8102890313b428a851124461202338c605162d12f600e84bc82df15d40b7466b8a1e0ca232dc605111112f600d80171e0e15d425e453183d609dc12a44818bae144430b862b0901040e276838b0a6100160028407000a13fc32d80c5081613b4083809b082e040a333c6050cda413c2b287f88cb713fc00280c50c9f13b4200839d0c9d17c65b584b105130a2422a44bd9e32302c28841c5960614f443c40058cb6001427f856d0bde071425e91bf0b8616f42db86670be23132333c6030bae2b7a2ffc1eb14c22b9a25ec65b038a12f40f0c1e10a7a17fc33384670efd)) (q (ReplayFast.packedGroup 6 0x44119418780561814332856115ad004628a8011030d0ba62ef85f50e7a1ac420b84b908823ef4069835f1daa304c4af42c58cf614820ddc089080206ec04481dd05ea290a0ddc089080206ec015857d0c0a177c2fa86630e7a158435886aa837700ac04484b9082e06ec2204089858a022430285df0056173410385f50e7a0d0420984ab05d1104e2ef802b0bea1cf435886050cca1bf48e188988683177c01585f50e7a1ac461d80d31daa226470b86648377034c0dd42c5858a15d42ef802b0bea1cf43588089040e06e41a086f72386250a1a0c5df0bea1cf42e682e9a09e2a5a0dcc1b90a410b162ef802b0bea1cf43588605058a0ba41a086f70cca15848e1893a86831814670866485d300ac2a1801102990b162b885df005617d439e80890a421af40dccf670371081e25784c70d3d06e625a85d9006a0b1429e80d586620032044c60500561c0404480d50cb22a3433240d58bbe00ac2fa873d0d62105c06a846311a21bbc33240d5882e177c01585f50e7a1ac42e686ef09221994369869124b606dc12d40898e0218142ef802b0bea1cf43a186b10d9a0224546842f0cca158c252925b036e43148e185268113177c01585f50e761aec39e86b10c0a015408a84170dde19942b08563011224e4551876b053e496c76a80d5095206dc0178a9910a643140dc8aa509d60d040ec84131145022630280890056177c2fa873d0d621c0420b86ef0cca158c2af803500aa17bc231820708b624ac92d8ed51fce0bc442181b701a60a2c36a8c490fe60972103c6050056177c2fa873d0d62105c37788c10cc9022638085df00560ba484e87010c0a177c02a802b01121a6c1038a208d37181423186630ac6288c507845b82da038c6264089a13a18142ef802b011110be2ef85f50e7a1ac4302845b214e199434d80111daa10bc563445b8c0a116467086650d36004422d44a5926e116449c42e98c0a17d4252873d08b2459417446ef893242ac7d0452795221bbc27585268e0317bc17886d08d7b1ac42ef85cd18d24344069835f1daa304c35e46f78c0a1bda254cc6921a2038c0728377210a007a174c5cd0cda0ba42548a20894b18145168a1f0ac6129433146fd8056233c33146f98ac622ba37bc56309521992369c02b0da51bbe54881d910a11b4e44c866489a7134c5b690e489770a8c25d907c8d57248c8e18a2e8d470c7403041bb8bbe17d439e86b10c0a17340dd8ed50ac2304c336835f0942434449043198c0a1aaa17fc6050b9a4242044c5610cc50186156821d1d7a0c6404440558da6015403087a108d21184233898b134626cc59584b50a420e6c4cc926506be26fc84d89b880c3015403087ee85e730ec84a896480c301542ef802b0d4617d202ac0550f4601543698461134e1b4c233846900aa00ac03082f3096a49944c742f383ba18144c38693132a158c17940618da6119c2348055005601844c7852106be1734595839b222a17d4609873d209e265a030c605135e261c030856109320bce33185dd073626c2167c71d121d098603a89bc825731a486880d306be1c72030c9af130e15841cd8b6b229626c202ac6050056177c0308055025609842b2866309561f5a130c5df005617d439e86b10f1e470c3c542338bbe1814331412b80561b4c095805580c2177c302802b0b9a08cc02a85f50e7a105c0ee82cf0cca1264130843f0cf63fca167c5650ac61e3202ac23300c2177c01585f50e7a1c54358841700aa3e9c87080d306be3b5437b40558bbe181401588d30cca17d439e85cd00aa304c1af90d104c3413c25087c2846701842ef86050da600ac23484670466098425a852103ba4994348867b05fe198a130c5df005617d439e86050b9a07744688261209e295a130d26509321992119c5df005617d439e86b10e2a08cc2908c3b06be034c7938ed512bd08ce369802b0ddd06ee76a892280c3177c01585cd00c208cc17986f90bea1cf40dd904f08021e5a0ddc5df0bea1d1c36b873d0d861ac492d8ed5036e00443e785d70aea09848e187c1096e00d4857853d0f5500462ef85f50e7a1ac476a925b005e1cec35d829f059e1c8c30285cd0ac213a45ee8c1303761744332873701aa128400846f98bbe1e543d986f5853e0d42179c5df005617342fa873d0e2a0bcc82787970a42077437c42f38bbe00ac14f8cc51de508ce2f782f3032a00ac6fd40618da600ac030812b88c2253c2ef823280c31bd436984690bbe181401584b50bea1cf435880610a4230ec93281dd0cf6034c17f8ed502561992030c5df005617d439e86b10e2a17342908c3b06be034c7938ed51262018435e46f58da6119c23085df00561bd411989468deb1b4c23385df0c0a00ac2fa873d0d621bbc37a8499097219942b18ee712711bbe23386050dde126425c90a70cc908ce14f82328df30d7c37bcf270f351bd6233846924ca24bc8768ed48ddf119c2ef85f50e7a1ac438a8417186e10fc069835f1daa3c9c4aa46a38e7a1ac435146e195a6219436ec1c121811ab62fc873f0c0a17343569113018a1b74365881e8dbb13a42b081c11fa119162768b6683e7177c860864503e64472212c73d0e2a109479346d59bbe0a2c0f9825523d23792369c5ef05ee1b460158e5c8d9f07e472042998ae2025c14c877b04a91b2e25391128d7f23b489988d68d7b) (ReplayFast.packedGroup 6 0x68e0d187f0866b112c17342cb859636ca193c521069a1212191c0b70fc10c061a68eac85eb3844215801e85e7006c1c942cf887e18ac28b426188d2119443b4233a30611ca105c047072107ce25c83f4837738a408d8dac837301141c9419f847e441a0a7c85b077221ba095d17305cd03462f6810b081d03166058638817b12845624055895612844a2402f992e13cc8b54011805e00444e2402f805e015400880bd08020c9a05ec02f080200ac008802f00aa031430280d1017a158c481898108ba479a068c407005d031630280bd0ac610044c840558022015401786050056077461d852101a619ec23f80c50abe06e435740c581c2243a02ac011137a00bc200802b002200bc02a832718761484069835f059d0156015801100aa181405e8561137902f6331859b121e48c44d34055802200ac017860500aa1584030c011137901564878cc501c100be0308055005e00443418385094e434425089a880c301543088011005617bc03080bd08ae053c9128170817b129c0628907094204ac4d440618c221ab202ac055005e00442f789830e01015601781dd005e0044015805500c226bc03a835f1f79018623180d10ac22cac4c44055805e12e4008860500aa00ac2fc873d0e8a1a0435886e9222615842ab89af12123e9c2688417006a034c4b884d300c100be0088693005e02f40088696805f00ac008802f0c0a06ec357911303e6034c6348c4d18920d7c0cf898108c626520cfc6050b9a082c45289a90772067a0f9c5cd0cde1a140708903219e22320ddc02b00aa004401780bd03e606ec4ca8463189a26020ddcc690c0a17342b1866f0cc606ec36f8599189a31241af820b13520ee41f1874c841718142e685630cde1b7c23183df130907ce30280d301c606ec2b1899508c605b44c041bb8cc603842ee89071216118c1cd8900830f034c62640bd8056004430291130bf2158c3a29067132900be0088693002200bc302802b030e444c05e814f00ea195c07084311039061e008802f00560346302890f04c2105c38880e0805f15842b18996802300444b2802b24b600bc0de85df053e3bcc06880df10c903460088965053e00ac2ef8ef301a630ec068402f8022259414f802b0bbe00bc77980d301a2037c0c340d1802225942ef802b0bea1cf435890c1036e0a7c77980d301a206ec2238c33238611da0ddc011005e03444b285df005617d439f829f1de6034c39e86e50d6243040db81f30e8a1ba410581bb047200ac7f341bb8abe23b441688df186606ec34884630d7d082e008802f12ca177c01585f5053e3bcc069873d0d62199410590f90466470c43242338bbe004401585f50e7a1ac44b2802f053e3bcc0698665041643e4303886d0022259414f802b0bbe42ec779420b91da239c4168c6911bd07ce2e688bd147e20b42538a311866289471a81f700ee28e4105835f07c903462ef802b0bea1cf4358802f0022259414f8ef301a603440f991c318762b4a0f9c29f0056177c77980d30bea1cf435884152386061e61d88de81a300440178965053e00ac2ef8ef301a617d439e86b101a2061c8e18fa715a5061e015841511da20b47d388de824717d439e873f0e2a128a017c187045600442ef80550056259414f82f309f2175c25d82331de6048c25b802f0a7a2732017c5df0bea1d1c36b873b0d761cf436186b124b60a7c779802f06460c0419e81f307b9048e2ef8011005608cc2fa87470dae1cf4340896524b606dc14f8ef300aa061c17984bb0aee037c565833f1fce0c84191828b13e20c7412e807300fa2d440a08f69222217141ba812284670154008818712ca0bcc25d829f0bbe00ac11942f38022259414f81870bbe00ac2fa8ef30e7a1ac417980df0dc10bce2ef802b12ca0a7c77980d31f4d08ce1a88a30830f177c01585f50e7a1ac40088965030e470c5704187830e177c01585f50e7a1ac400882f2830f061c015801112ca496c0db85df0bea1cf435885ef01a208cc8e18fe7232a431414582f110ca07b490442a39e8e0972119c0d1002200ac4b285df0bea1cf43588ed501a6312401a85df030e00ac2fa873d0aea00444b2925b036e1ac476a80d300aa17bc7f3828b04ba02943f9916283770dfc28b85c30885034600880d1098a004401589650bbe17d439e86b1155e1b7442c40d18bbe00ac2fa873d0d62259476a80d30376034421386648377177c01585f50e7a1ac438a873f082e31a462486ef06be19942518aea830f061c00885df0056259414f8ef301a6037c61d8a30830f004451f8187144a177c01589650bea0a7c4168ef30e8a28c406986e9189a28642319132830f00445128a470022159c25685df12ca0a7c0158ef30cc6034c06f910b18d228c2044cc33070a0a8c0e48334802302240dd802b0022061c11985df0bea1d1c36b873d0d62470c3da833e846707742ef85f50e8e1b5c40a4187802202240c382f5080200ac1a08565046622721a0c1dd0c0a1994119851485eb077420085df005618145bc86630aca238a0c3c089002218342eb802b006a0b6c0c382f50466256217ac02b011200442f7818708b24582174c2b7083e487a119c5df0de9061e2eb860d006a0b6c0ee8acf03ba253c92d81b70b0219fc53440118112100401580890bbe17d439e86b105d200440c382330ac2470c4af423385d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3dac05f8064805b013c016819b2012457a0cdc48f1c4a0a3c01690091c5a0e846ab8e090a020ffc1959260806f00dc13a8d56806f38b429b802d006e08c4247828f1a2238947138345074203dc04f83d71f2e140470480430336379213ac03d005a407c01bce27091e389414783a11c5a09d401e80370086355c6888e0922be14047c6427584ea0ebc14742759b5a123c712828f074200b407b8d1100520fb43258f6b04ae09d21f6cd1101ee01645a283ec891f0eac14743ed9aae378c79f915e851f38a4016870322b1017e02f8d1084eb40dc6e441bb968a0a3c6ab411da05a3722032c2571b5900b629b8065081a04740dd8e27074238941a2842901ee2dac4158d57005a0f5c1b4869d0caa2d141d78d108377019408e90d11d8d064e3978de4823b019429b87e080cb14dc6308c63023a38a411a8fbd06f2011421d83ed070a3a4c75682750aaa00d43ad80651a2238b48af8192823b3ef411a811d01c603941bc8e931d5a161c299411d823a37920c9c3a90056213208ecb2b097203dc08e83e71c52389c346843b091e38ac0bb8dc908f61f643dc84630a121f6a08ecf2b1a22188c07b8c6118c638942c58e2d1bc60e9c3be40f78a6e04546f286f71a2206ec0bc81930dee34440dd8e29023a362408a80bf01ed1bde1d786f68df30a0470f46f7822a14dc03446f582be3722377c3a71c59186e1d48e2c8a6f02d46f240fd81fa331a1bdcbbd177618c20a2c0050829045e08b814483ab16f48248575244214441bd83ef0c3614dc032926f012e075412c453787ce0d8600685371faa024a0b3c6d70d0e0d0c1b081668dcb465c31846e18436096236ac5d70a2e185c2e446d3802210e2366c01523ed195e32b889a8d7f480435f91ff21be226a35fc87f23fe23d22fbc5f711ed16b600b860d20f603541d985ac8c6b18d42f143578bae0d5a331c6131172198a35ec6ed0d621744281c4ab0a05071e0e481c7003d0cf668c8e2303fa393a0d1c33d03451aee18f927506351abe2b69070814f029c85a46ad9f3613bc1e546ab95e226ac0ec886e8cbf0d9c32f415d882e0ddc1c5815c8d4f174c7e4469f889a112475744c38ae2130a179c01305e5130e32e80af00d10e0e11181571d990dc63de84c3126508f6146823c82870e0c1b881431e311a6e25983e71d2d1a5e2ba8fb8862739dc8b983128d27175c2e185bd09de134a344d085003e072427a44d38bda23bc269801e8287043c31e814303d51a0e2ba84f1038e145a33fc6890c8d19ee1cc86c08c7b17b431e407f80fe004c01f84f48cf30dfc64343c18ada0f02333c4190c16176478290fc86531444289804706510dd61ba838911dd19964458539163116a62e785a88cb3129c43b465781be238231ec2ab2359074e11081d28c733d5c1e7426d822209b22f9c1b307b912b638c81f2868312b41a04585816203e2056c0ad0275154604c85848a87171c194433d867a4482262c7d1003b0074829447d8942129c472443386ca10ca195c3b509d60cac55943b58a8617cc23e83b509d600ac19584c4876b00ac19584eb18760b1406983b48a870cac275854308fa00ac2a8447d865613ac23e45f389d60cac4af455195ae16644af40f1832a03c21b1c035063d08a61148fb8865718e4008832b06c618f491286670be50d8e1b185508c7b0d8c4a1432b8c720d8c0088551128612d4002832b09420b14550432b82460cac0704639a16200441b18943000a154491280e101be21422a8c5611571140e06f82b90a0642621b1c4ad002200142a8863d0ace048c1af8363126a18e433185dd0736258a31cc60721a2254a2a8c011000a15440028567244a18e231ec567002217ce00285f28c73048c1b388688be7048c1a380e08aa3159c0a68551024517c63a2846320cd048e2e681230b2e165475545b98ad2159c44943b5876a03822ccc0df01c303842ca85a11de50f8e27c83e28837006c1cf4235883608d22c8c60b1d8a003430682791349094e30382528afb105c2f84241848243322afc0950cf10ff62ec83fc890317a42404027874e009a18bc4b1062e31a22abc45d090d154e14f82a1103513167f98ab3086a2bfc26286cb0cc6118c2ee8a8107362c3a2a8c367129d0cfe11d833f0cc5149e1b3836314d114561b3850c89e702c420641038bae182c20c90d110f6040a275d0c50a31134e08780f4845300f411444a584b61292192c4170649131e1af90e6897727c42b189e289530ddc1cf418f8716063a252c417073e0a4c1bb82ce89470a4c49f4491986e08841cf448781be3afc81985f2815f02bc12e41459fde051209cc5e906d902b693680ad02710cf622c833c84530f741ae809704510d4631b835088ff28d47e188e288ef121c53484610f7d10ce22e843288e71a9c4f486f888d312b44f243b98fb60ee43e34465944e293c1dc8a3a88b73abc5be43f18ae2025c14b827f0c8e0fc412c4457981616e21b0c28b214109161b08244888f173c3a8442f87721642215c76506a613da213c01f0aa202fc22a4413a21200f438c433f8b2e0cfa207c4ab16f102f625580bc87c7429431e42238132088c1f143e582fe31fc0c28314866f0c4c19b83e38626060475e43dda4aa09521b0c3dd15aa0d841b28ab087bb0d8c1b28a9486a3182c2a943418942129c54c433f8b9e423219ec4610fc9) (ReplayFast.packedGroup 6 0x65c74b830b061202ec0f385eb014d02ee37880b98022027e17886bf1bbd0246027860b096615bc026913b0c6242fc17880110d7e3112042c60b096615bc74b80850b660c2c31840858ade013420283ff10720214048851b013e029e770918c813f078c2ff4091809a0ffc00880910de205a2048c0910c823852048c6f10d7d02162f285ed0c8205a400886bf1c2901ee0a8909f0b3d01962558486809f0134027856f056e40e410f8084809f15bc259860b009e18c41868e9680a70f84627404f8b6212cc2cf8405185e40642a6404d809e15bc259831d0c16013431885e12276014c10d883880a7015c2d9831d0ade09641dd807b080220e428d829b05e23062026c4b3063a013c2f0861d009a01f4029815300ca18ec23a8091097e071a048c60b09660c74032861d009e01342f082e90c7611d403e869f03a1019602784b30c3a013418e85e100f6086c04d4053863a2f242e386c505ad013e174831d0ade12cc305848b009e014c318404f863a16cc706804f1ed1014e1748053099618ea029c053078e0ba4245831d0ade019476881c705a2086c042c4cb1071019618e825d083a01f410e801e80a70ba41e3848b063a006400982af24ae3834027cebd080a32ea026c4b3063a17842b7860b0b161b8441c404b8872193a024c14106423db2011c5c30a1e1112010c29f0cb248c48938eb110cd003e02484eb075e3e042eb83a1057618f40498025009e003c00284bd009a014c40b804b1ab633c433080231ec6007c325802100860164626800101b6219a029c00f009200947c0839b000a2c6428f83af1bc607f42c48d1e809b012431e84eb097a071c2f681a7044e3b3c80a404b80920ebc0078005004a0aec27c83a10096344c33086950d521522025c00f000a13e41d09260804717b40d48022801f013c024802505760ebc1d08d1d009a003c6b1804b1c6d013e1d78093009213ac31e85ed0bae00fc605816f1e0e072c4778023866a3aba007c04d075e3474024839b09d6009415d84f90742069c7fb81431ac639540118b41033e3e34325864d1c8a39647b1867704c6076c007836b07a61ab2026c04d0222042c02483af1bc618f430181130eaa37ea026c0490bda180c173404b8eb22d02024c39b09d6403c0d281431f3613ac8078f0d034a3c3c72585c523421a4c615810f007e010c04c809714c2101c2918313033205540764039931a37ca018c0391f6d00b60928cc8804f025c13d9050804b012401283ab1c49009602483a1005a36240188d11004a009c32683ec804f00b46c48e29086203dc0188d11006e389c1a28049004a0e8471680271c1214dc33b836907a60f5c85a8d56809300c468880491c4a1bbc0248e250062379401b8e27005a362407b85371c52312421887b70276114c02583d307ae355c20683d30c6a299c05383b4809703dc0168049189236247128e2908621edc018813b020a093401b8e27009638ac1fb83451a2200941b486db0db20efc2ac846f02ae3722025c0491c4a00c4688802d1b1203dc2278449027638a42218431074a1eda024c0311a2214dc71680491b5a492c6ab804b005a362405d80311a2203dc5a2864b1ed63eac07d82571fd205cc15d8dc91c4638ac599804d009d01267498e2d005a36240188d11004a379401b8e2700e203dc29b8179089e012c1128e2b0e06097c1fb80531c4605d40328b231c42378c051804880cb4544048805f80222a2a029c0311bca00dc29b8b1d1e46368478a804f9bc6212a018ce8f075e379401b802d1b1200c46d681271d4637c45c48d5720d61bd2018c02d1b1238a47128431006e389c1a28031075e379471683a31e8e355c1eb83690db63dac59a8bc11c55013629b8b31006e0ce478a404b875238a201bc0371aae14dc1f5804d010100de1d98037075e3b1484983e706aa3ab463c841f0096013c1ca40379a22027c01b404f805a36247148e2508623e9c20085550f7630740088a67074a34440938de4809700b46c4848b0de900de7138037212600b46c4853707d6355c0af811d1bc900de20084cf1c5200b46c48d11004a03dc01b80530ca21a3c1878cb91c4900de688802d00963a1c63480368097133c714802d1b12009407b8e25074a10c48f74037869e101c7ce8c73071a143c8af402d806e00b402f8521009636b405f80371c4a38a40748d11074a013a02fc04b1b5a00dc7128e29005a133c07b86510d1e14840748d11074a11b401b804b1b5a00b429080bf20121004195404b806e389407b804b0182372402f81931a2200a445883ec80bf00dc7128e29074638b2025c0371c4a38a429b804b07420e9402f404b9bca012c6e48e29005a133c07b853704ae19cc75a86a10ca211ac214804f0e5a3442027c0f70375012e025804f1c5605cc6f28b83006e05dc86880eb025a344417d846f0a6e40fc077825f005a133c07b803d0086355c704806b168a027c32580851f320fec64c86f91c5d013e6f284dd005900de027843d006e0b02027c02d080200dc160843b1d2617a4022802d18c61c9c31b8241072d00de01b80ab1aad00de05f8dad0182372407b803707420eb40c58d10806f02fc6d680c11b9205ac05c8e2901ee3eac75a86511bca3adc688861b168900b601b8537005a0fac1ae402d805a064c688402d9aae00b40608dc9051e0e8407b8b450c96)) (q (ReplayFast.packedGroup 6 0xd402380f880c737c4057806283eb0cac0ca82f9004a37d46ef8d071bee35440fa83d710b502ee92f8b6a8033043c15580190bda02ec59f406780ce084c08785ed00320e6c15582171dd602ea10bc5ed021e0aac5b08c5880cf084c00d82170372365c2ec84b90922004c033821d0aaa0be210ec423055618f40498272842f175c109801300ce0aac00d80190bda03ac1c284270526424c26a85912321084e00d80190d820eac76982f30426004c00c81f103aa2f32109c01b00260f6420d41f18bae0dd433541a9835225620f1c195087235e20efc4892426420c22041b5871a0e4c02081b483b71b3402284268337066c6cb41d3893210fc20741cba1a2103a0ddcfd313fd06ae30984470d72493a0d4c63f13fd06964b2802b1f65067e25f801c8337006426882f2832f166c0c9c0050be9064627386dd038214e4780418b801212e40e98c5b070a104a0bbc6f31a2e1e220b9c1b709d5027e04f83ca82ab127c0aa416f86fe12a20b5c5cf04a5059e290857c82ab158c1ef413989da175c2ba908501720e7409c41518c1616b48cf414f8b9a198a0a4c0271501050e0db8166825b2a2c53c882d14d104ae11f81490b1d012e198831d0a56012a093cb01136904762078557159d044e17184c282230c7414b86e081fb011487340fb897e1a22034c0b100d103e60208a86811312e404440bb85f204aa04fc00907a1024625b86b4804f10042eb856d004e0d445c48035230902168bc864680970bf42c74027a3c6021431b804b004e0ef2042c04b004e101c04280bb01f2100407480eb0872024404f843901d635fa04fc09f09fa41ac6c0847b1ae5024604280bb087203ac048804b19e903e62b6840120e202ec0428027009618dc1de80eb087235f2074c3b90fd902ee042802b05f2012c6fd409f8fb62b0c22f8a6e810b15b404280b9080e005c04f40b9a302144a042c401080e15b431b80270096138c25a86190122175c042851123c60e3c10b8137027e0bc416f82d506a5027e276839e8123101c0138401009615b42eb86370492144c87385bd0b8a16dc01d83bd16dd009e0138085880e0a4a013c40b0802021420384c9079a009c2b685d70c6e144c07c836109b6027c2c78b570121027e2b6851322e20242013c4c90ada18dc27685e917c2160c013858e810b102c264863b080215b42eb863709b20212046c5630b95021601a86e51976191a027c0350c8d012e26e856d080241c4027804b011a15b42009071009e012c275840b0c6e163c1258b56809f15b42eb863709c2021413391a30b1d012e027804b013e46a2048c0a70171013e025818d0ada10043178637080e0244275804f0b1e067c12580b98a821aea027c04b23c615b4200862f080e02440c6809f0d5e102c275920d0b1200442b680f901fa378c4118887029e0b2483580350d75012e01a831f09d618dc31784070816339404f87530802478c2b685d721d615fc0c880a7207e05e418d8c6d0b8e17f4008900503be013c025409fa3c60be4275856d080218bc31b840701220634094803506c6477475385db014e45fc152409184de024204ec39f1d2613bc28b4091a0e2093a042c5d70ada0d4431b840109be1b9203fc56b0c85013e3c887c6809b1b3c68c4021836e0caa004c04f002a0024311804d00420a9c11180910c6620e428d90bf1dae00de2f6918c80430024319804d0c6e008425986230ade013c04880370bc20fd40cb807f007e02e201bc4b3001218dc010804f0122005c00a86330022013431182b706b61ccc76685c5006e0734042829b013d024604b80951071021604d81891dbd00de2b790cd006e145a027c021009a0024027809c804312cc0048637010a0e1c1b9804d0c4610641c283790122007c887863304d20734706840524da026c2c68021043e42fa048c0190ce1013e00486230c3a013402740859d1e0212027c04f056d021602680090c660ba404280170712011c022837d01220e7c20f84cb009a002431b84b30c66188c30e860b0bd2162c20288390042079c28d918c80430bc401080bb1c1e38541028d0c81230a9c1788011089e1afc09d86d31b0902162b7804d001218cc31b841f0966021415382ad221e49d4178839d03da457c010408580120ba430e860b19be0024026862305d2107c30e804f089a00245e48153003e1874305910107fe27e2027c41f09960f1c399910f22da375a004c4b3050e013c02684b30ade07340488085008e072c5e08385035610041ff8e8f24ea17ec0e685d7083e182c75785e5140a1144008864108720022048c4b30c16013c026856f039a0e5c783873306b6024201bc011201e00841788b1901d2076401b4091839a49d405386bb01ee45c404840f78bae422a053c1a7207102167c983f4809f013c04280a681d300444be89c3121a22ac4da85d3051a0c6487a40218022208c4438801102e18142b28020814f013c34d90e6810b054c27a404f810a013c629856f0b1e10140f8404f814e013a05dc0111f021afa053c04d00f7084c440881311ed013e027807b056e0f1c39980a718da101428d40a7810a15bc027807b056e0f1c39983ff1072029c18d85bb0b8a190470a85e312c205a2053c73501232ccc2c7408580f6132c15b407b809e12cc04284050132054403d84790925021602684b30802101441c80850122) (ReplayFast.packedGroup 6 0x431420781b709060c14159876300121d82040c08b002202943ba807100de15742bc87730ade022c00884ed218a433404080b903ca07c2052c08b0bba064c3b9873d004e1a045f18770812b3a8404f40939f6631dc5ee408b8ef218cc378877881070fac041408181163de2031c1450021011e00880050ad2105403181bf008e048c1af8005036e011c1958fbd0676444c3038609101a002440240638022001420a8569067e011e2538958806706ec4ac4031806600c40178040806300bc01885210c9100c600b82f1006101061a690d2806300c4019802f002e00d41158327081a02dc70980b10ae237b412e8df31a0e099402187271bea0a446fd4033802e0bc4624802f082e005c0188c3b00660104324802f1892365c634815701d9010601d810902fe05e417b80ec80770c0422a403398d230ec75d802f081900c61e180ab189100be01a802f0a6a00ec019801705ee00c41bf8b2b008206548178c1b00222adc4ae87e91376035c8934041965600ec01e8041153e00c4019801705ee0e041b781951bf2011c21e8d790072065401a910f05ee0f946d381190fe1011e019801705ee306c01e803106fe00d4840838106de2cac61b80e701823d9c6fb8039222211941f1914080730cc401c4041807a00c401a8033002e0bdc1c0836f096231a418b819501ce077c26580c3034231fc01c403d802e004201dc033002e17941774031806600ec624804301ce02fc110801716d6188466982f70a4206548688b2b079200f401886f2807b0bdc0ca801101d237da01dcb6b0c4200cc00b8cd3002e00cc1cd8b6b0c562cac624803b015213ec737852121a208841e480a903ea02dc395403b806a2dac3158b2b1892188400b80330736095412e8e6f014a0d741db80951e7a05dc66982f6806700d420b86c700662dac624862b00760e641928683007a20ac413403d9056097201dc39b073200cc62480d316d6188486885211656005c1d786f1052e004417881ef064a0f043518ab7010226341988967067a154a019c37f1656105c3638726805f005c3068b2b0c1618645b58f6701a9005e20b85ed008e024c00b801f005e16f437f853a805f005c2ec80470126007c00e802f0bda105c14a402f96d6312430c8f3b0736167200ec01f0bb2105c2f680470126005c01780af003a05a417184c0803b007422d402f882e011c2ec802f192e005c04980330972082c0498017003e1bfc6244033805e17642f68017082e3abc0498eef03a100be30c8417073a10fc88c860b005e402c20b85bd003e011c2f681db0a7500be20b80170c323bbc00f821d1875007e00b8093008e105c90b801f005e0e74019860b0c32164488c900b087e3d641f7848480670e742f684170bb23abc80887e3064900be2ec8033073e18647bb401fa42e005c04980470bda105c2ec8b2b07360e6422d85bd0b22446410b853a802f011c2f68035082e176400b802f0076007c01e86c70cf615c41ee81ad036602ec5fa403b805e005c02385ed006a105c2ec8c49087e0394315861907ba2ddc0d986c0803f00bc00b810b0126011c01a84170eca365c1a680cf0d82007c1cf862b07fa010401d871704ba368409b402f802e042c20b8b2b0aee3ef44b68387005d005e00b803d082e018c21f9213043902ee2f680350c1a185c305822907ba3d9c10c800d134a3bf2031c017007a2cac04980470bda00d420b85d90c5618642588f3b01761a8c1cd8b7709ed00f61d58c48802f005c624803d008e005c61d80af082e176403186190972325c0ca832b07f200ec17c8df906e237ec1d48d0680c7105c00b8440807b005c20b896d006a011c00b80930bda105c2ec8571007a111430c8f3b06b2084a01ec017012602bc023806302d200f2031c5ed0bb210ac79d403d806a105c30b86190982111401d8062802f15c404980af008e00d420b85d901ea03f400a8017007a3ee47e090d709ee09cc0ea40fd8126011c2f684170bb203f479d8113043e06c413984f6843f011c07e8f3b01ea02bc0eac2f92379044e02380fd0bda17645bb40fd81ea00bc20b8619087d00be01a8093008e105c792834d073e0e44017860b0b22446412a827f20160624201402f882e1764033802e81eb03d407cc045043902ee05d822881eb148401a90d1093a00f412e80f9097213fa049c04701263cec1498c4d01ea011c0498f3b09e202bc33d82f881eb003c02380931e7613bc278841701ee15d405785ed006a176407a9175021e03f425a84b909620b74269818f038e14c408981d5007a07d20eac0470126105c07b85d90bda03d4087818f189103f62ec85ed008e105c04980f701ea043c07e818f088903f604985d90bda011c20b80f701ea043c79d84f122ea039c02180fc8127186493285bd208e07543058047082e18b421f8f67001a024c16c8f250b22085e1e18f5881273c2c04940af808e17b420b85d9042e02bc085908f05da0b9c30a81b1019d02be10b8c37082e484c057821d80ce039a10bc5ed24bd084e27b845b017700542f940af8bda02ea023c5c5008e47ac05740f9a33208ca057c04705560aa415385c10bda00d420b85d91f7a312421f84c50c5608a2040d187153e3b944b34047808e0aa415580af003e17040c7801d06e60a9c01a8299010102be15585c1031e0aa41538035150e0744023c2a9054e))) (q (q (ReplayFast.packedGroup 6 0x31d40a982f902da14946f18789109e09846fc406380962f040319085063a02242e284ed0625022618e90850aea144c09c8e7703d642fc807406380963e0403183af01160bc4227854e80c702247c0804b063a42142ba808b05e2457c6f1813d027e072414b8063234a09aa045c60d210a15d42eb808a81133e04025860d210a15d42eb808905e2022e15385ed03061c5c194832d09ca0a4a044d1930022222a025c60d210a15d42eb804b054e0ca42e184ef0112071c0878f24811342142eb857500960a9c306832909da1462025d085009604e40f6404b809613aa031cff923ad012e2ba81390112025c04c821b0222012c277819f178a47aa025c1c900220c7430685750bae443c0e391170342012c06380c10c660fcc85a82f107fe161403140898022029409c81c9036e0adc84280270aea0284095863305e2009409380a9038e024c355849b01120e7c272810d1d4d02260088b1905e200940459129073e19f41d78de31046022463740a9839215d400d84ef015102860e4831d210a15d42eb83370142171415780a9a34a067c8f5816d0ff902960e4831d210a175c14b823f066e17148f5834d01430cdc2e285bb06d9024e0a98496811b42f458c81b7201e0bc4012808b012625dc4cd808d1385026e55d85631635021678480848127076414f883f0d6620d2045c90d03b2205a044c85b0ac6221a038c00500e102063038b4880ff009c279405180120142039c06513c500b6020873d0b9a19b4303802c80bb118c56740418102022c1538073000a17e4020807f0802022423b80930816026c28d8717099206340858c1d08461084195900900ba04da049c2a7065a079c38b408b80e610040408041000a01cc01385f9040e00b404489250116297c1418a8914d205ac4f0408b88ba2a5c57085270141022601380170a421dbc195404180e6009c00285f91502117456b8c3b0a4210040204081880e01ca03fc1930bba00142fc8a85204e117420a8add002e23e2039c0050bf2064c2ca85cd0102005c04481dd09d606dc045846312b223c45558ff300e601fa045c0890102064c2ee80050bf2024c58184670115024e040808909d606dc0ee8017032616542e6839b0206297c49a90d900e601fc466408b8fd60f0454240898102005c00285f903261774044846301160e6c47c8047161d022e54080471199022657f8083808e23c2040c0050bf2064c2ee85ef22b20e6c0e240778bb23abc8a181cf088501ce76d873f032e0aca038c14f0b2a16847cf402180420b1a031cd05026a1fc202dc41f01ed01460e6832a805b00b47768af6807f00b47c08af6805b254c01688e9007e018c577403f807e29c4028802b00e22b140c38051005600fc53882b90d721d1c2fa85dd07362bca028c02d226223a2016c02b005a2bbc02d8ac5105a0142038c0df105a0ae41078e8880b700fc0178a70805b09c4016925b158a005c4d6403f807e21c47c08af70a8e17e439e871500b62bbc4a981c11f662bd202dc8711f022bdc2a3803f0bf21cf4358805b09d606dc860895280b721c47c08af70a8e00fc02d895300e201942528ac480e33e0457b803f036e01c43ee895300b62bcc2ee80d71f5101c64388f8115ee151c01f85f912a606dc02d8af30bba1d143748a3d1f5201c4069828d11d2009c57491e722662b140448aa080e321c47c08af70a8e00fc2fc87430d3208240eb89ad0e7a1ac431f89fd054e1774877405b935a13b44388f8115ee151c01f85f90e7a1ac427581b712a618fc4fe805b21ae2b1202dc8711f022bdc2a3803f00ca254a01fc8711f022bdc22e854708c62b145748c3b0a42254c069835f007e004477c801711d101460138ae8807f009c577402d9f0210a4562895301be02f457b80112392001410780e10bea183c35e873c800700fc038858907ee08ac0018e4700b63594701802d1c7608b40288e1880b708ac11b822f1c322fb471d402d82f24832001c003192a32b42d7822b1d8a016c1878b8b046e00b45f68c4e8007000c04090928007424c1f4822b00b6000c29680830b8e01cc03b40838a5214b4001844b0b9101de93a8d5480e300fc1fd8070807f0fec6e083f71b7a08ac2c4803f1b6101ce140922a80e3397c0388e06807f01dc6d7822f045a351c6d5803f010501c605a8b4c805b01cc6aa822f21a201c40d780bf005901c6640815f1b9a01c40948dea81030ffc63c407786aa0f2c74080091d8901c60bf82d5140901be17c80eb03c501b64a08077113501ae01386cd008603ac739872104420e1403585b50c160f3c144800c80d703ac287804301ce17648a9837f0bd2106a010c77700da01ac045802b0042024a036c06b01160044015806d00e21ddc5ee87250e521cfc37586e7032617e4793835f1f7a01bc3b68bd908c22d1c068875c80df01c4037840f207501ae3bb808b002200ac04087250e7e064c2fc87730bba1dd4035808b20de07743b4845d0ed902060458011014a1dd4040877300d7022c00885eb005601c4035806f0bae13b48628107015e183415380a90c7238f46b3824717d502be045802b00e201bc7aa86af1c7902a6305856d09da02e486690c50bae022c00885eb005601c403782a706a60c0c1e581a71c7902060458011014a1dd4036807100de02042cb85a30b4a064c39e86b10d861bec3b986a5004e) (ReplayFast.packedGroup 6 0x600180570c52189400382a30001001e2a580028003000c7a38003001600a40988021008a000400380528003015c5d08ba5046e0002022c05f0006175c2ea85d911ea238432b836524762eba010c00b0006008409985d505f100861088020805301a400140218016189c314861d0c4a0084015837a8043000c2ec813101d5002e00583af0005002e658805f0016329c1d18cac8017000c2eb85d92475001e2eb807a8007015c0038003008a16ac2d9861d0baa1764312858f16b6101c204805b16622d545978b4b011a2cec175809b058605c2003c003008a015c30e862500b610241d5858f00f22cc40038cb7191e2f5c051802102363eb4633828517663092003c0570c4a18742c780891936001c10181fd188233fc62e400780b6011403c805701122f3c08d80030812189430e858f1662322c01483a100b2192c7b58f63011e31745c7800b000d023e02b86250c3a163c001828517663052044c003008a102402b86250c3a163c598808900430814010408980b601e4044808d80ae189430e868b0b1d0226001808917823032044c5b30b560bac044811502361d5c5e94089814616cc2d582eb000602247d68bc1178502262ea82f1194101e602b86250c3a163c0228409000632545ed8ce3014608145988cbd185a2ecc3468285022a3eb4635405b889e000a022c05b00be011402f8079169e02845ad407980b6175c2ec83e101122cb202dcb550006015c2eb85d900b63254665838d24ee0d3422783d3171606e44758bdb176a02940568c4e80b70f6c02f4003800602a402d840100be175c2ec838d00f1016e054800300be016c03cc0930119016e05780030152015c2eb86290bb20e341f7834d07a606e4475805b014a023c04b8b8b00f2097c2f38c2c815f000c02f80a900ae32541d48c9a814b08140ff8c54804307e40ff8c7119fe3152001c5ab0b62115402b86250c3a163c2038409015e2c7400191cf1861000e0578409080e000c8e78c1e800702a40578409080e015c07983a102ea02c401480a5192a338c051820504ca47940018020814b101c05780f301660f8405240b38baa17640d140b18756473c61240af983202a40578cad0162017c022c3a9008902c60bc80b5080e06640908242815f16ac1e240ad846e045a054c5ab0b62040422a40a5814a04bc0928bc2814b2e740948b9681430e8c1d38b54812f017c2ec805d2485011631386290c3a189402f8093012e01141f0837a8137015c0fe81fb1685025e2eb85d907561d3a049c3a9074a333a046c3db1995015e04680570baa0bc42eb81cd00f63112046c5ab0b661754046827904ee4632046c0571dc6175c0e6807b1811022e35f8ba0811301143a7405f9f022a2c02f808902921734128801100821cf41d8866c81132a2c02f802b04a218440448a810022010439e808b12ca02342e8892c811b1094020408b951602240498a808113009c02fc08b085a2a2c01580971502022c207809b00be005c169405f812e2a04045840f1516017c020873d0d62028415f808d18b6034c04482b8814310b4045409b82e6496a045ca8b0116025c54085cd04a2017c020873d0d6219b4348809b0aca231c448882d03ba231204dca8114ea2594464882d109e29940de901718b5022e54580971502173412880250096010439e86b10cda026c2b1808b09d6276c06e892a81170774045409b809625944ef809982e618fa04bca8b0b9a094400880410e7a1cfc04b864304fa15844b286bd002e299204bca8b085a024e92e884e811b129c463408b825a24d2044c1bd109d0216020873d081e01c62e6866d0c1e1814038896480e718242d08605122e273415a405d88ba017202ac055016619b2032c60723b5018e22e806480b723ac0da404d8d62182431f86b6807317bc01bc037004e012c01285cd002e00e201bc025002e259c02580368073103c8c3804109d61cf40db86b10cda06a401c830712c900e6015863f0572273425d856308b201ca01bd187141a026c3008ae2804b012c842803706620bc40f6802500222634727804d0c7639040fd888a806f003c02590850aea175c27690cd218a17a405c83312432364c0e382f50846032422a400f809642142ba85d7001e00e404c8189099641cc0068f81006e00444c682f103d20094727804d09da02e417a404d8aa22c6428f8e50806f175c194803709da07aa01cc00f004e00e4266860b00b500e6275804b001e42147c0804d00723f948bc8036809b072401a800f210a15d401c804d0bfe07ac30f8615012e0d5c32383ff0835013601c8035001e012c2ba80371e123d2c32384bf07fe0e7a01cc04b210a009c008833103da0bc401c898d004a12fc1cf83af111618ec026400f806a003a01cc0110119003e2ba85c5017247ac7c0800f05e2180c00b83750ff9003e00785750b8a02e48f585130b82012c84280270072018c15880fb031e03bc0858ad101120b840c48f4b010902261ea81350f9a19fa031c105018602b201cc16d075e0414061813a801f012c7c082f9007205b400783af018603240088331131a0b2c3f8403985f2012c013819500c6004401c406385f2005c03787bb0da1012e2ba804b0b76171415791eb017203ec0b6815d0ff9012e025831d1c1a018c01390850c1a15d409c83130d1a133431d852b0012107c2469071092a)) (q (ReplayFast.packedGroup 6 0x2b493586d301d6036202dc31d01160fc45f0404f82f6013c0598f4f00b6408a059cb39009f02cc2b880b508023c8c02740b382f63bc2055c0271de1016e2b8831d00b5027e04780b30061023e05980110162158484086050012020433486c90156023c11a809e815712e40558b6a811f12e418e860d0ae207cc04780ca8167077401b400380062b32058c003162902be001821480df000c037406d800601b2056c0030fe102a60018b18814b000c35f40a380061992050c003156d026e00184648133000c12240978006047a04ac0030599024e00181468123000c8944085800643fa041c003153d020600190dc80e7000c85e40718006275a032c0031529018e0018a2680c3000c554405d8006249a02cc00312990156001888a80a3000c470404d800623fa023c00314a501060018aba807b000c58440398006271a019c00315c500b600189ea8057000c45a4029800625da011c00313e500860018966803f000c41a401d8006226a008c0031635001e0018866800b183415380588007001c002801d0006007c010801103ba256402880408043001400e8003003e07740018021000e03344ff4021800a001c00e8003003e184400880410e8a1ba439e86b1005618fc0db858100be017426b811c803f0044020873d0d6200e423980991131000e00e8007000a012c001801f113220b4468401f80960044020873d0dda0ffc004805f007e117476080df0ab62592001c0050096004402087470dae000c00f802908fd007e00882a7000a012c306801d00821cf435884eb1132233c0db82b901a63cec5e685b709e2008c333862f0705007600880410e7a001c00285cd003a007c27581b7179a0214026802108d20d04306818f21a1008602080710e79007e00880410e7a173400f802d0cda00248c3401f800a001c00880410e7a1ac42078c5b0052034c2538032803b0044020873d0b9a012c01c91870cda07742074007804e00160028007003e0042002c01d000a129c250803f058a2bfa00fc0410e7e001421a85cd0bee190a00ec02b003e00742038020803f001456b40078056001400f8ad7003a101c003401d800a017c031895e800f001457f8021003a118c003401d800a00ac0108aff086a1b2c2978b2b00390086002889e803b0074008401f800a005c03040038006008401585cd0cb62224401856506320d2c39e85df00822092001c003009600f2001c021000a20640238a510042011c00284a7103220bc2e6883b00062084020873d0e8e1ac474e86d70c7e3f4c1a180d704721e0c00f87fe808f206400880410e7a1ac404c88368043011c01e802100821cf4358805512b202644ff4055804e00f2023c03d0042010439e86b1004e25640238acf01be05cc15c404780420a9c306803d0c8a00f4013802112b2010439e86b1008e0cac0db82b901a605bc6244047805200f60028880804300840138878804300140018820800b00440328011008e0014020873d0e2a00f40db8fb300422a4c002823b00821cf401085cd0ace1f5404a4047800a010439e8715007a06dc010809112860014020873d036e08ec35e403d8656008601085cd00220014020873d0dda0ffc02f80470c1a0c7402a803d0112002402e803f086601cc2b08ae080e731948a6866c80ab004401080170042011c24c808b081d011e0088021002e015404080470022010439e86b10042005c03986bd15c10206008804105fe1cf2032c017004100f601e802080ab100420740518e8a1ba44a78459231d011e028801100821cf438a89650ac20014793835f008e00240e58082808f010439f8047007d014602a801112ca15840108577096e0234045805080ab00d4010405180821cf42e6801700a9011e2e6808112b1008600880410e7a011c03280930c1216a404d8b2b00be129c010404780ca133c0238051116d024e00880410e7a1bb43588065099e011c002805111c6025c049888e812f004403284cf008e010439e88e30d6246d444e40838b9a245c3364065810601942b0856911f9019604b8051063e0044020873d0142173403240a18c160222032c065007d025e00880410e7a1ac438a873f000a0cac0db823b0136159c283850d0b4a0d9c1598097029a303c44a40978ace173404b409b8022001419581b70476010439e86b10e2a014427c809b0a0e32342d282b3112624f460785eb1c2e11c40a6409b8ad223542dc409786be07dc809803e80a30044020873d0d621c5400284f900a20cac46981b70ca60692028c051080200fc303801100821cf42e6804708fa19b42b088fc80a313e40284095829a19b2049c50309561662048c5670a2901f600a807d0d2d0006000869e811f00042c5408d80020d42045c0010a79022600082da80f700046eb4079800206c2034c0011d5d016e00084e080b300042e440578002170c2a14053800204142298ee8808b0ddc1c588ee8053012c04a856d03160e1462d80e50959008600885f10081002e0008090800f00bc02f400385760042000c00307aa00041f08ce300020084005800300ae17542ec8007192a313c1008867102e036c3f881331859001e1f080018bb20004075862500ae18a4003825d0042175c2ea808a800f000432e800280030004010800b0006015c31385d70c5218742ea862502622e845d2837b040221fc28083ad175d) (ReplayFast.packedGroup 6 0x3e040008047000e000c04a9043004215c401480090c86184c76d800500460ae401a8142800b00240148021000a3a6a004c00b001215ac026400980120102005c037001300240588561002100260098027009601bc0078025210a00d402d80571839000e001800b013e0022005c0630115002601e8009009602c40088561012200a400a80208013011c02580b10022158404885cf0019000e02580b10022158404885cf063a183400b814100060224004803d000a0592004c60d063a000c044808e8007000c00582a70776083400b8141009602c400885610122173c014831d0c1a006430986870042002429a809e801300a4004816080331584027400b809602c400880910052008400080050ac2002a00bc0010052012c05880110ac2000c010831d062a0a742e780910c261ae400282b4802b0014005400d800a0122005d1270071001e010800b001a00a40488007002700442b2804c800f174c000866f1dca1a9c37185a7036e001c2638436801b00a40528091012e1a9a005c0010009002606f8064800b014401940019f020004058800901063e0401480010162002c00290070021002e7c08001016200a40188fbd06be002a002cf81014a00060008c490716000462d8c3b00123e040028c37007e003403f80150bd2004c040817d22ed004e00480010ada469461b80130c32105c0298454802b00242b691a5073d004e862839e801b0bdc00940019f02105c00680150002009c21f806b0027065402f8dfa80030004002800903ba004c00a800d16d60ddc021841700a500060028f8105e2009c00a800d16d60ddc0ee8009082e00ec00b86c11c2605440004017a4da2e6c09e40158012128a009c33302a100360048293087a18ac28840099f02001420b8b2b005e003433c837f189a49948df825b0ada074c06986210c5e03fc27784f1036e010c05380850122004c0b3911700120082009c0bf08ad00361cd8f8101520014595802f012602c402a8020800b3e040098005001a010c00a8013000a0034021825a802b0e2c2b690cd01390036002801307163122002c005015a0264002800d187603c2006c0130bda005c20b800d0186019c00a84ed179a1b5200ac00d000a0062006c0e7000b00340718004801b005400982931892011431640058bda105c00a80130526001490b81dd0036186402e859100fa10fc006851d1e1249b200dc01500260a4c20b809101a600a40ee8017031e0b3c0db80850d4e008200ac013189a499430c801501c60e64062401580260e6c626801901cd004e02c86210de2016425c803f096a126431786190bda005c20b8013055201e40348015242e1c5c0c48080802b024c30390810cde1a1400a80870d9a007c0ca81410296353c03d802a8027016400b86190bda105c03b80590972005c0499081007e181c24c862f003a0504337868500260a9c00f9217003638348fa401b80360c941d5819a803f02b40b1816101ae01b2009c03f1a1601cc03a92170026006c0c082f904d9007602c84b9002e007478b92271891007600b80a500b212e400b8093016200fc30384b5093218bc00f801d0d4e0d1c046401f81264204303809b003e0a9c18a8ebd064208340ce8060803f181c016801f047a01c204dc093029635242e5806c80b330dc02c8b6b05ca03e2015c0af00550166010908100b2005c0264059805202c420b85690386142c02c402381be008a02ac03903220152004c5d300122d6202cc0910c85014606f8020800f016402881bd000d026606b802080bf0eac02f408d8b9e06aa02fc05f0162020e041805480bf0154013805f23760e148cc9183218a3a3c055834909023c441918d0280bf3e0405480550146017c1bf80b080bf14fc02f40838a8a017a040c46f099901f623783cc80eb11bc0ac407388de056a01fc4b1007d018e257803e80bb182c01f405b839201f202bc5bf00ad00967c08024809f127c217404982ca01246e14037806e0282014c04f00520b14250803e809f12ac0194029894e00f2005c07500210026150829f0051000e001800b011e000c025803080070c742b88003009e0954145800900160c84008804b01420172027c00b036e002419080110096024405080b12086103c02d857300e500261ff805f0016026a001c00b06420044302804f0012020401f80630096410c058856100e6104404c805f010615ec046800312b102661ff804e811b02c41b280830b25018e595809900bd01860318dc300c101ce0468ace809f012c050804f05160044005832100bb1814840807300b602c43218e850cea017432f80311469020e058854500a9013e0088311041a002c027804b0162020c01f8073057a40ec2bc83b3091a3a5a041c04f0096028484080b100160044106832108de020c302926900b5013e005804f00be026e1908099801200fc04080110c0a012c04780b1210215843218edb0cea02644ac8acf00060d9484c4099a10202c47c2808d9b8628d202dc74900c5013e1ff8011009602c4274856121020c4413f820d001601cc0088605064214146218579091a102423c81e10e92026a005c05b009e15c418e808d007e009c058860d0a6a022c31b800b0abe08340088407013212342bc91390e521b7c0aa8040809f0c7430685350c6e002c027805b065e06141788027080e02641c6854f1ca6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29260 : (runProg 6 (evenMask 217) (s29260,get4 s29260 0) p29260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h96 h99 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s29260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,Z5572,Z983,Z983⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6280 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7466 u16 16) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2318,(R Z6478 u108 108),Z2318,Z2318⟩,Z3452⟩,⟨⟨Z520,(R Z5315 u90 90),Z520,Z520⟩,⟨(R Z1469 u30 30),Z5845,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,(R Z6775 u108 108),Z2576,Z2576⟩,Z3753⟩,⟨⟨(R u71 Z745 71),Z5443,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z6062 u28 28),Z1753,Z1753⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7079 u16 16),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4761 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5096 u84 84),Z35,Z35⟩,⟨(R Z1070 u69 69),(R Z5601 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6315 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7578 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5731 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6534 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3522⟩,⟨⟨Z573,(R (R Z5344 u90 90) u96 96),Z573,Z573⟩,⟨Z1553,Z5918,Z1553,Z1553⟩,⟨Z2622,(R Z6852 u108 108),Z2622,Z2622⟩,Z3800⟩,⟨⟨(R u1 Z817 1),Z5467,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z6114,Z1818,Z1818⟩,⟨(R u57 Z2944 57),Z7179,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,(R Z5636 u96 96),Z1104,Z1104⟩,⟨(R Z2185 u108 108),Z6358,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3326,(R Z7688 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5763,Z1355,Z1355⟩,⟨(R Z2425 u63 63),Z6592,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3589⟩,⟨⟨Z599,(R Z5371 u90 90),Z599,Z599⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5984,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2680,Z6898,Z2680,Z2680⟩,Z3861⟩,⟨⟨Z879,(R (R Z5502 u63 63) u127 127),Z879,Z879⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R Z7289 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4849⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5151 u84 84),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u7 Z1132 7),Z5665,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,(R Z6410 u28 28),Z2258,Z2258⟩,⟨Z3385,(R (R Z7768 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z464,Z5275,Z464,Z464⟩,⟨Z1388,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨(R u104 Z2500 104),(R Z6692 u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3661⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5410 u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1723,Z6028,Z1723,Z1723⟩,⟨(R u62 Z2777 62),(R (R Z6997 u28 28) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4259 u90 90)⟩,⟨⟨Z943,(R (R Z5531 u63 63) u127 127),Z943,Z943⟩,⟨(R Z1948 u40 40),(R Z6228 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3033 57),(R (R Z7407 u16 16) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5076 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z992 u28 28),(R Z5582 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6294 u16 16),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1177,Z1177⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,Z3491⟩,⟨⟨(R u107 Z526 107),(R Z5321 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1476,(R (R Z5852 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2584,(R (R Z6789 u16 16) u108 108),Z2584,Z2584⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5448,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7097 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R (R Z4767 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5103 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5607 u63 63) u96 96) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2136,(R Z6326 u16 16),Z2136,Z2136⟩,⟨(R u126 Z3206 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5218 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5736,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2365 62),(R Z6546 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3546⟩,⟨⟨Z578,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z578,Z578⟩,⟨(R Z1578 u63 63),Z5954,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u99 Z2651 99),Z6884,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3808⟩,⟨⟨(R u65 Z845 65),Z5481,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,(R Z6130 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2948 57),(R (R Z7198 u16 16) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4815⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5133 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R Z5641 u96 96),Z1110,Z1110⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6368,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3341,(R Z7727 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z5254 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1361,Z5769,Z1361,Z1361⟩,⟨(R u107 Z2434 107),Z6608,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3610⟩,⟨⟨(R u14 Z606 14),(R Z5376 u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1677 1),(R Z5992 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2692 u56 56),Z6918,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3866⟩,⟨⟨Z909,(R Z5509 u96 96),Z909,Z909⟩,⟨(R (R Z1919 u69 69) u103 103),Z6180,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2964 121),(R Z7322 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5671 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,Z6428,Z2262,Z2262⟩,⟨Z3422,(R Z7837 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5291 u63 63) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1392,(R (R Z5822 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨Z705,(R Z5418 u96 96),Z705,Z705⟩,⟨Z1734,Z6032,Z1734,Z1734⟩,⟨(R u62 Z2790 62),(R Z7031 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5538 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u104 Z1953 104),Z6238,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7421 u16 16) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5082 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5588 u96 96),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R Z6302 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3191 62),(R Z7518 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5196 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,Z5712,Z1199,Z1199⟩,⟨Z2344,Z6504,Z2344,Z2344⟩,Z3503⟩,⟨⟨(R u107 Z538 107),(R (R Z5327 u90 90) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1487,(R Z5858 u117 117),Z1487,Z1487⟩,⟨(R Z2607 u116 116),(R Z6808 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3763⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5454,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,(R Z6094 u116 116),Z1761,Z1761⟩,⟨(R u57 Z2935 57),(R Z7128 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5110 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,(R (R Z5613 u96 96) u117 117),Z1080,Z1080⟩,⟨Z2151,(R Z6338 u16 16),Z2151,Z2151⟩,⟨(R u126 Z3210 126),(R Z7619 u108 108),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5227,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1282 u90 90),Z5741,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2380 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨Z586,(R Z5357 u90 90),Z586,Z586⟩,⟨(R (R Z1601 u96 96) u127 127),Z5964,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u99 Z2659 99),Z6888,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3825⟩,⟨⟨(R u65 Z853 65),Z5489,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1857 104),Z6146,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2952 121),(R Z7244 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R Z5138 u84 84),Z158,Z158⟩,⟨Z1119,(R (R (R (R Z5649 u63 63) u96 96) u117 117) u127 127),Z1119,Z1119⟩,⟨(R u107 Z2234 107),Z6390,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3355,(R Z7740 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z436,Z5261,Z436,Z436⟩,⟨Z1368,Z5774,Z1368,Z1368⟩,⟨(R (R Z2475 u40 40) u64 64),Z6626,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3615⟩,⟨⟨Z641,(R Z5390 u90 90),Z641,Z641⟩,⟨(R u65 Z1694 65),Z6006,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,(R (R Z6936 u16 16) u28 28),Z2732,Z2732⟩,Z3875⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5515 u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6192,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7358 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2297,(R Z6442 u116 116),Z2297,Z2297⟩,Z3428⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5297 u63 63) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5830,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2542 121),(R Z6721 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨(R u7 Z722 7),Z5425,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z6042 u16 16),Z1741,Z1741⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7049 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R Z969 u67 67),(R Z5547 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u104 Z1965 104),Z6252,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3079,(R (R Z7442 u16 16) u116 116),Z3079,Z3079⟩,(R (R Z4903 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,(R (R Z5594 u96 96) u117 117),Z1050,Z1050⟩,⟨(R u121 Z2115 121),(R (R Z6310 u16 16) u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R Z7553 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5204 u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),Z5725,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,Z3512⟩,⟨⟨Z550,(R Z5338 u90 90),Z550,Z550⟩,⟨Z1498,(R (R Z5868 u63 63) u127 127),Z1498,Z1498⟩,⟨(R Z2612 u116 116),(R Z6839 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3780⟩,⟨⟨(R Z809 u96 96),(R Z5460 u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6106,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u57 Z2940 57),(R Z7141 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5119 u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R (R Z5628 u96 96) u117 117),Z1089,Z1089⟩,⟨Z2162,(R Z6346 u16 16),Z2162,Z2162⟩,⟨Z3319,(R Z7656 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z5235 u96 96),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),Z6572,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩,⟨⟨(R Z595 u108 108),(R Z5366 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1605 u127 127),Z5974,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2670,Z6892,Z2670,Z2670⟩,Z3854⟩,⟨⟨Z866,(R Z5495 u117 117),Z866,Z866⟩,⟨Z1879,Z6160,Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z7261 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4841⟩⟩,⟨⟨⟨Z165,(R (R Z5144 u84 84) u117 117),Z165,Z165⟩,⟨Z1126,Z5657,Z1126,Z1126⟩,⟨Z2254,Z6400,Z2254,Z2254⟩,⟨Z3373,(R (R Z7757 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z453 14),Z5266,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1373,(R Z5779 u117 117),Z1373,Z1373⟩,⟨(R u104 Z2482 104),(R Z6666 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3620⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6020,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2741,(R Z6967 u108 108),Z2741,Z2741⟩,Z3879⟩,⟨⟨Z926,(R (R (R Z5520 u63 63) u96 96) u127 127),Z926,Z926⟩,⟨Z1934,Z6212,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7384 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4876⟩⟩,⟨⟨⟨Z270,(R (R (R Z5177 u63 63) u84 84) u127 127),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5692 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,Z6460,Z2308,Z2308⟩,Z3445⟩,⟨⟨(R Z515 u43 43),(R (R Z5306 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5838,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2560,(R Z6744 u108 108),Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u71 Z736 71),(R (R Z5430 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1749,Z6052,Z1749,Z1749⟩,⟨Z2825,(R (R Z7072 u16 16) u28 28),Z2825,Z2825⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z976,(R Z5562 u117 117),Z976,Z976⟩,⟨(R u7 Z1993 7),Z6262,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R (R Z7449 u16 16) u28 28) u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z5062 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R (R Z5576 u63 63) u127 127),Z986,Z986⟩,⟨(R u104 Z2071 104),Z6284,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3124,(R (R Z7475 u16 16) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z296 u69 69),(R Z5185 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),Z5700,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2320,(R Z6480 u108 108),Z2320,Z2320⟩,Z3454⟩,⟨⟨Z522,(R Z5316 u90 90),Z522,Z522⟩,⟨(R Z1470 u30 30),(R (R Z5846 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2579,(R Z6780 u16 16),Z2579,Z2579⟩,Z3754⟩,⟨⟨(R u71 Z746 71),Z5444,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,Z6068,Z1754,Z1754⟩,⟨(R u120 Z2858 120),(R Z7081 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5100 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5602 u96 96),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6316 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7588 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5214,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5732,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2360 62),(R Z6535 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3524⟩,⟨⟨Z574,(R (R Z5346 u90 90) u96 96),Z574,Z574⟩,⟨Z1554,Z5930,Z1554,Z1554⟩,⟨Z2626,(R Z6859 u108 108),Z2626,Z2626⟩,Z3803⟩,⟨⟨(R u1 Z823 1),(R Z5469 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,Z6122,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z7184 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5127 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1105,Z1105⟩,⟨(R Z2186 u108 108),Z6360,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3327,(R (R Z7693 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z421 65),Z5247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5766,Z1358,Z1358⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6594 u116 116),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3591⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5986,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2681,(R Z6899 u116 116),Z2681,Z2681⟩,Z3862⟩,⟨⟨Z882,(R Z5504 u117 117),Z882,Z882⟩,⟨Z1895,(R Z6174 u16 16),Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R Z7293 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4851⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5152 u84 84),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u7 Z1135 7),Z5666,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,(R Z6412 u28 28),Z2259,Z2259⟩,⟨Z3386,(R Z7783 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z470,(R (R Z5276 u63 63) u127 127),Z470,Z470⟩,⟨Z1389,(R (R Z5788 u63 63) u127 127),Z1389,Z1389⟩,⟨(R Z2503 u108 108),(R (R Z6694 u108 108) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3663⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1724,Z6029,Z1724,Z1724⟩,⟨(R u62 Z2780 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4283 u90 90)⟩,⟨⟨Z954,Z5532,Z954,Z954⟩,⟨Z1949,Z6232,Z1949,Z1949⟩,⟨(R u121 Z3046 121),(R Z7412 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5078 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z995 u28 28),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6296 u16 16),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7502 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z5707 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2336,Z6498,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u107 Z529 107),(R Z5322 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1479,(R Z5853 u117 117),Z1479,Z1479⟩,⟨Z2585,(R (R Z6791 u16 16) u116 116),Z2585,Z2585⟩,Z3759⟩,⟨⟨Z754,(R Z5450 u117 117),Z754,Z754⟩,⟨Z1758,(R Z6086 u108 108),Z1758,Z1758⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7108 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5107 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5609 u96 96),Z1076,Z1076⟩,⟨Z2140,(R Z6328 u16 16),Z2140,Z2140⟩,⟨(R u126 Z3207 126),(R Z7594 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5220,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6548 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3547⟩,⟨⟨Z580,(R Z5352 u90 90),Z580,Z580⟩,⟨(R Z1579 u63 63),Z5956,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u99 Z2655 99),Z6885,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3818⟩,⟨⟨(R u65 Z847 65),Z5486,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6134,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u121 Z2949 121),(R Z7211 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4816⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5134 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1113,Z1113⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6378,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3351,(R Z7735 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),Z5256,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5770 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2440 107),(R Z6614 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3611⟩,⟨⟨(R u14 Z609 14),(R Z5377 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1678 1),Z5994,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2723,Z6920,Z2723,Z2723⟩,Z3868⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5510 u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6184,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2965,(R Z7328 u108 108),Z2965,Z2965⟩,Z4860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5165 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5680,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2264 u43 43),(R Z6434 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3424,(R Z7839 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5292,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1393,(R Z5824 u117 117),Z1393,Z1393⟩,⟨(R u57 Z2518 57),(R Z6710 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3706⟩,⟨⟨(R u7 Z716 7),Z5419,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨(R u62 Z2792 62),(R Z7033 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4527⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5540,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u104 Z1954 104),Z6240,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3059 121),(R (R Z7430 u16 16) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4897 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5083 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5590 u96 96),Z1046,Z1046⟩,⟨(R u57 Z2100 57),(R Z6304 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7525 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5197 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R Z5713 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,Z3505⟩,⟨⟨(R Z540 u67 67),(R Z5330 u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1495,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1495,Z1495⟩,⟨(R Z2608 u116 116),(R Z6819 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3764⟩,⟨⟨(R Z806 u78 78),Z5456,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1762,Z6098,Z1762,Z1762⟩,⟨(R u57 Z2936 57),(R Z7131 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5111 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5615 u96 96),Z1082,Z1082⟩,⟨Z2157,(R Z6340 u16 16),Z2157,Z2157⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7627 u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5231 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5742 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R (R Z6564 u28 28) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨Z589,(R Z5361 u90 90),Z589,Z589⟩,⟨(R (R Z1602 u96 96) u127 127),Z5968,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2661 u116 116),Z6889,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5490 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7248 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5141 u84 84),Z162,Z162⟩,⟨Z1123,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1123,Z1123⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6392,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3357,(R (R Z7744 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z440,Z5262,Z440,Z440⟩,⟨Z1369,(R Z5775 u117 117),Z1369,Z1369⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6660 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3616⟩,⟨⟨Z644,(R (R (R Z5396 u63 63) u90 90) u127 127),Z644,Z644⟩,⟨(R u65 Z1695 65),Z6008,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R (R Z6942 u16 16) u108 108),Z2735,Z2735⟩,Z3876⟩,⟨⟨(R Z915 u90 90),(R Z5516 u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z6194 u28 28),Z1924,Z1924⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5172 u84 84),Z247,Z247⟩,⟨(R u7 Z1149 7),Z5687,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2299,Z6448,Z2299,Z2299⟩,Z3430⟩,⟨⟨Z493,(R Z5299 u117 117),Z493,Z493⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5831 u63 63) u127 127),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u121 Z2547 121),(R Z6727 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R u7 Z723 7),Z5426,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z6044 u16 16),Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R Z7053 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z971,Z5549,Z971,Z971⟩,⟨(R u104 Z1966 104),(R Z6254 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3092 u64 64),(R (R Z7444 u16 16) u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5088 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5596 u96 96),Z1051,Z1051⟩,⟨(R u121 Z2117 121),(R (R Z6311 u16 16) u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),(R Z7561 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z5206 u90 90),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5726,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2351 62),(R Z6526 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3517⟩,⟨⟨Z555,(R (R (R Z5339 u63 63) u90 90) u127 127),Z555,Z555⟩,⟨Z1499,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1499,Z1499⟩,⟨Z2613,(R (R Z6844 u28 28) u108 108),Z2613,Z2613⟩,Z3782⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5462,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6108,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u57 Z2941 57),(R Z7148 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5121 u84 84) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R Z5630 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2171,(R Z6348 u16 16),Z2171,Z2171⟩,⟨Z3322,(R Z7674 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),(R Z5241 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5752 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R Z596 u108 108),(R Z5367 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5978,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2674,Z6893,Z2674,Z2674⟩,Z3858⟩,⟨⟨Z873,Z5497,Z873,Z873⟩,⟨Z1885,(R Z6162 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2957 121),Z7262,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4842⟩⟩,⟨⟨⟨Z166,(R Z5146 u84 84),Z166,Z166⟩,⟨Z1127,(R Z5659 u117 117),Z1127,Z1127⟩,⟨Z2255,Z6404,Z2255,Z2255⟩,⟨Z3375,(R (R Z7763 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z456,(R (R Z5267 u63 63) u127 127),Z456,Z456⟩,⟨Z1375,Z5781,Z1375,Z1375⟩,⟨(R u104 Z2488 104),(R Z6668 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3632⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5404 u90 90) u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u65 Z1703 65),(R Z6022 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2744,(R Z6972 u28 28),Z2744,Z2744⟩,Z3881⟩,⟨⟨Z938,Z5521,Z938,Z938⟩,⟨Z1942,(R Z6218 u108 108),Z1942,Z1942⟩,⟨Z3018,(R Z7392 u108 108),Z3018,Z3018⟩,Z4881⟩⟩,⟨⟨⟨Z289,(R Z5178 u84 84),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5693,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6462,Z2310,Z2310⟩,Z3446⟩,⟨⟨(R Z517 u43 43),(R Z5308 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1447,(R Z5839 u117 117),Z1447,Z1447⟩,⟨Z2561,(R Z6754 u28 28),Z2561,Z2561⟩,Z3735⟩,⟨⟨(R u71 Z739 71),(R Z5431 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1750,Z6054,Z1750,Z1750⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7073 u16 16),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,(R Z4754 u84 84)⟩,⟨⟨Z977,Z5564,Z977,Z977⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7451 u16 16) u28 28) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z5063 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5074 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R Z5577 u117 117),Z989,Z989⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6288 u116 116),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7484 u16 16) u108 108) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1174 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2325,Z6484,Z2325,Z2325⟩,Z3456⟩,⟨⟨(R u107 Z523 107),(R Z5317 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1472 u30 30),(R Z5848 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,(R Z6782 u16 16),Z2581,Z2581⟩,Z3755⟩,⟨⟨(R u71 Z748 71),Z5446,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z6070,Z1755,Z1755⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7085 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4763 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5604 u96 96) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),(R Z6318 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7589 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),Z5215,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5733,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),(R Z6536 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3531⟩,⟨⟨Z575,(R (R (R Z5348 u90 90) u96 96) u117 117),Z575,Z575⟩,⟨Z1555,Z5942,Z1555,Z1555⟩,⟨Z2631,(R Z6870 u108 108),Z2631,Z2631⟩,Z3805⟩,⟨⟨(R u65 Z840 65),Z5471,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6126,Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z7185,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4813 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5128 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R Z5638 u96 96),Z1107,Z1107⟩,⟨Z2187,(R Z6362 u28 28),Z2187,Z2187⟩,⟨Z3333,(R (R Z7695 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),Z5248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,(R (R Z5767 u63 63) u127 127),Z1359,Z1359⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6596 u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3608⟩,⟨⟨(R u14 Z603 14),(R Z5374 u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2682,Z6900,Z2682,Z2682⟩,Z3863⟩,⟨⟨Z887,(R (R (R Z5505 u63 63) u117 117) u127 127),Z887,Z887⟩,⟨Z1897,(R Z6176 u16 16),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R (R Z7297 u16 16) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4853⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5153 u84 84) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5668 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,Z6416,Z2260,Z2260⟩,⟨Z3388,(R Z7791 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z481,Z5285,Z481,Z481⟩,⟨Z1390,Z5818,Z1390,Z1390⟩,⟨Z2507,(R Z6700 u108 108),Z2507,Z2507⟩,Z3672⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1726,Z6030,Z1726,Z1726⟩,⟨(R u62 Z2781 62),(R Z7023 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4313⟩,⟨⟨Z958,Z5535,Z958,Z958⟩,⟨(R Z1950 u40 40),(R Z6234 u16 16),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7413 u16 16) u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4888 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5080 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5586 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6298 u16 16),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7508 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5193 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5710,Z1193,Z1193⟩,⟨Z2339,Z6500,Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u107 Z532 107),(R Z5325 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1481,Z5855,Z1481,Z1481⟩,⟨Z2586,(R Z6796 u28 28),Z2586,Z2586⟩,Z3760⟩,⟨⟨Z791,Z5452,Z791,Z791⟩,⟨Z1759,Z6090,Z1759,Z1759⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7114 u108 108),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,Z4773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5108 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5610 u96 96),Z1077,Z1077⟩,⟨Z2147,(R (R Z6334 u16 16) u108 108),Z2147,Z2147⟩,⟨(R u126 Z3208 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5221 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6554 u28 28) u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3550⟩,⟨⟨Z583,(R Z5353 u90 90),Z583,Z583⟩,⟨Z1590,Z5958,Z1590,Z1590⟩,⟨(R u99 Z2656 99),(R Z6886 u16 16),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3823⟩,⟨⟨(R u65 Z849 65),(R (R Z5487 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1848 99),Z6136,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2950 121),(R Z7217 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4820⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5136 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1114,Z1114⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6380,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3352,(R (R Z7737 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5257 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5772,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6620,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3613⟩,⟨⟨Z625,(R Z5380 u90 90),Z625,Z625⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5996,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2726,(R Z6928 u108 108),Z2726,Z2726⟩,Z3873⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5511 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6188,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7339 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5168 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5681,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2267 u43 43),(R Z6436 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3425,(R Z7850 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z490 u90 90),(R Z5294 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1430,Z5826,Z1430,Z1430⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u7 Z719 7),Z5423,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,Z6038,Z1736,Z1736⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7038 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5541 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z1962 104),Z6244,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7434 u16 16) u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4899 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z5591 u96 96),Z1047,Z1047⟩,⟨(R Z2105 u43 43),(R Z6306 u16 16),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3195 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5198 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),Z5715,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2346,(R Z6518 u108 108),Z2346,Z2346⟩,Z3506⟩,⟨⟨Z546,(R Z5332 u90 90),Z546,Z546⟩,⟨Z1496,(R (R Z5862 u63 63) u127 127),Z1496,Z1496⟩,⟨(R Z2610 u116 116),(R Z6825 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3776⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5457,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1763,Z6100,Z1763,Z1763⟩,⟨(R u57 Z2938 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4786 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5113 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1083,Z1083⟩,⟨Z2159,(R (R Z6342 u16 16) u116 116),Z2159,Z2159⟩,⟨(R u126 Z3302 126),(R Z7639 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5233,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5743 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z6568 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3568⟩,⟨⟨Z593,(R (R (R Z5362 u63 63) u90 90) u127 127),Z593,Z593⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5970 u16 16),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2668,Z6890,Z2668,Z2668⟩,Z3833⟩,⟨⟨(R u65 Z856 65),Z5492,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z6154 u108 108),Z1873,Z1873⟩,⟨(R u121 Z2954 121),(R Z7251 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4837 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5142 u84 84),Z163,Z163⟩,⟨Z1124,Z5655,Z1124,Z1124⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6394 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3359,(R (R Z7746 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z446 14),Z5263,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1370,Z5777,Z1370,Z1370⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z6662,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3618⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5397 u90 90),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6014 u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2738,(R Z6955 u108 108),Z2738,Z2738⟩,Z3877⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5517 u96 96) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1930,Z6200,Z1930,Z1930⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7366 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4866⟩⟩,⟨⟨⟨Z259,(R Z5173 u84 84),Z259,Z259⟩,⟨(R u71 Z1158 71),(R Z5689 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2304,Z6452,Z2304,Z2304⟩,Z3437⟩,⟨⟨Z499,Z5301,Z499,Z499⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z6733 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩,⟨⟨(R u7 Z725 7),(R Z5427 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z6046,Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R Z7064 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z973,(R (R Z5550 u63 63) u127 127),Z973,Z973⟩,⟨Z1975,(R Z6256 u28 28),Z1975,Z1975⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7445 u16 16) u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z5060 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5092 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1054,Z1054⟩,⟨(R u121 Z2119 121),(R (R Z6312 u16 16) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R (R Z7562 u108 108) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z334,(R (R (R Z5207 u63 63) u90 90) u127 127),Z334,Z334⟩,⟨Z1235,(R Z5728 u117 117),Z1235,Z1235⟩,⟨(R u62 Z2354 62),(R Z6528 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3519⟩,⟨⟨Z561,(R (R Z5340 u90 90) u96 96),Z561,Z561⟩,⟨(R u126 Z1535 126),Z5890,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2617,(R (R Z6846 u28 28) u116 116),Z2617,Z2617⟩,Z3783⟩,⟨⟨Z811,(R (R Z5463 u63 63) u127 127),Z811,Z811⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6110 u16 16),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u57 Z2942 57),(R Z7159 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4797 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5122 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5631 u63 63) u96 96) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2180,Z6354,Z2180,Z2180⟩,⟨Z3323,(R Z7676 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5243 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5761,Z1352,Z1352⟩,⟨(R Z2423 u43 43),(R Z6586 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨(R Z597 u108 108),(R Z5368 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5980,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩,Z3859⟩,⟨⟨Z875,(R (R Z5498 u63 63) u127 127),Z875,Z875⟩,⟨Z1888,(R Z6164 u116 116),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z7279 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4847⟩⟩,⟨⟨⟨Z178,(R Z5149 u84 84),Z178,Z178⟩,⟨Z1128,Z5661,Z1128,Z1128⟩,⟨Z2256,Z6406,Z2256,Z2256⟩,⟨Z3382,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z457 14),Z5271,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1376,(R (R Z5782 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u104 Z2489 104),Z6670,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3633⟩,⟨⟨(R Z651 u69 69),(R Z5406 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1704 65),(R Z6024 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2745,(R Z6978 u108 108),Z2745,Z2745⟩,(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z940,Z5526,Z940,Z940⟩,⟨Z1943,Z6224,Z1943,Z1943⟩,⟨(R u57 Z3020 57),(R Z7400 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4882 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5179 u84 84) u117 117),Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5694 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,Z6470,Z2313,Z2313⟩,Z3447⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1461,Z5841,Z1461,Z1461⟩,⟨Z2572,(R Z6760 u108 108),Z2572,Z2572⟩,Z3738⟩,⟨⟨(R u71 Z740 71),(R Z5441 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1751,Z6056,Z1751,Z1751⟩,⟨(R Z2848 u56 56),(R Z7076 u16 16),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4756 u84 84)⟩,⟨⟨Z980,(R (R Z5565 u63 63) u127 127),Z980,Z980⟩,⟨(R u104 Z2067 104),Z6272,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3120 u108 108),(R (R Z7457 u16 16) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z5065 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z991 u28 28),(R (R Z5580 u63 63) u127 127),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6292,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7485 u16 16) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5188 u84 84) u117 117),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1175 71),(R Z5703 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2332,(R Z6488 u116 116),Z2332,Z2332⟩,Z3458⟩,⟨⟨Z525,(R Z5320 u90 90),Z525,Z525⟩,⟨Z1475,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1475,Z1475⟩,⟨Z2582,(R (R Z6783 u16 16) u28 28),Z2582,Z2582⟩,Z3756⟩,⟨⟨(R u71 Z749 71),Z5447,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z6078,Z1756,Z1756⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z7091 u108 108),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5102 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5606 u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),(R Z6320 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7591 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z362 71),Z5216,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z5734 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6538 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3545⟩,⟨⟨Z577,(R (R Z5350 u90 90) u96 96),Z577,Z577⟩,⟨Z1574,(R Z5947 u116 116),Z1574,Z1574⟩,⟨(R Z2637 u35 35),(R Z6878 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R (R Z5472 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z6128,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R (R Z7192 u16 16) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4814⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5132 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5639 u96 96) u117 117),Z1108,Z1108⟩,⟨(R Z2188 u108 108),Z6366,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3337,(R Z7719 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),Z5251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1360,Z5768,Z1360,Z1360⟩,⟨(R u107 Z2428 107),Z6600,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3609⟩,⟨⟨(R u14 Z605 14),(R Z5375 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1668 1),(R Z5990 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2686,(R Z6913 u108 108),Z2686,Z2686⟩,Z3864⟩,⟨⟨Z897,(R (R Z5508 u63 63) u127 127),Z897,Z897⟩,⟨Z1902,Z6178,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R (R Z7303 u16 16) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4857⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z5155 u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u7 Z1139 7),Z5670,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z6418,Z2261,Z2261⟩,⟨Z3413,(R Z7812 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5288 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1391,Z5821,Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R Z6704 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1729,Z6031,Z1729,Z1729⟩,⟨(R u62 Z2789 62),(R Z7025 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4417 u63 63) u127 127)⟩,⟨⟨Z961,Z5536,Z961,Z961⟩,⟨(R u104 Z1951 104),(R Z6236 u16 16),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3048 121),(R (R Z7419 u16 16) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5081 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5587 u96 96),Z1032,Z1032⟩,⟨Z2083,(R Z6300 u16 16),Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z7512 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5194 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,Z5711,Z1196,Z1196⟩,⟨Z2342,Z6502,Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1484,(R (R Z5856 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2596,(R Z6802 u108 108),Z2596,Z2596⟩,Z3762⟩,⟨⟨Z802,(R (R Z5453 u63 63) u127 127),Z802,Z802⟩,⟨Z1760,Z6092,Z1760,Z1760⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7124 u108 108),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z4774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5109 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z5611 u96 96),Z1079,Z1079⟩,⟨Z2149,(R (R Z6336 u16 16) u108 108),Z2149,Z2149⟩,⟨(R u126 Z3209 126),(R Z7596 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z366 71),Z5224,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5739 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),(R Z6560 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3563⟩,⟨⟨Z584,(R Z5356 u90 90),Z584,Z584⟩,⟨Z1591,Z5962,Z1591,Z1591⟩,⟨(R u99 Z2658 99),Z6887,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3824⟩,⟨⟨(R u65 Z851 65),Z5488,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6138,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u121 Z2951 121),(R Z7234 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4821⟩⟩,⟨⟨⟨Z141,(R (R (R Z5137 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨Z1116,(R (R Z5648 u96 96) u117 117),Z1116,Z1116⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6386 u108 108),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3353,(R (R Z7739 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),Z5258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z6622 u116 116),Z2454,Z2454⟩,Z3614⟩,⟨⟨Z637,(R (R (R Z5381 u63 63) u90 90) u127 127),Z637,Z637⟩,⟨(R u65 Z1692 65),Z5998,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2729,(R Z6932 u16 16),Z2729,Z2729⟩,Z3874⟩,⟨⟨(R Z913 u84 84),(R Z5513 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6190,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7349 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5685,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,Z3427⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5296,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5827 u63 63) u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),(R Z6716 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R u7 Z720 7),Z5424,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z6040,Z1740,Z1740⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7043 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R (R Z4645 u63 63) u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5543,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u104 Z1963 104),Z6248,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3071,(R (R Z7440 u16 16) u108 108),Z3071,Z3071⟩,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5086 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,(R Z5592 u96 96),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6308 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7530 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5202 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R (R Z5716 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2347,(R Z6520 u108 108),Z2347,Z2347⟩,Z3509⟩,⟨⟨Z548,(R (R Z5336 u90 90) u117 117),Z548,Z548⟩,⟨Z1497,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1497,Z1497⟩,⟨Z2611,(R Z6829 u28 28),Z2611,Z2611⟩,Z3778⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z5458,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1764,Z6102,Z1764,Z1764⟩,⟨(R u57 Z2939 57),(R Z7136 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5625 u96 96),Z1088,Z1088⟩,⟨Z2161,(R (R Z6344 u16 16) u116 116),Z2161,Z2161⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5234 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1312 u28 28),(R Z5748 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),Z6570,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R Z594 u108 108),(R Z5363 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5972 u16 16),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2669,(R Z6891 u28 28),Z2669,Z2669⟩,Z3835⟩,⟨⟨Z864,(R (R Z5493 u63 63) u127 127),Z864,Z864⟩,⟨Z1876,Z6158,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R (R Z7253 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4839⟩⟩,⟨⟨⟨Z164,(R Z5143 u84 84),Z164,Z164⟩,⟨Z1125,Z5656,Z1125,Z1125⟩,⟨Z2253,Z6398,Z2253,Z2253⟩,⟨Z3372,(R (R Z7755 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u14 Z452 14),(R Z5264 u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1372,(R (R Z5778 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6664,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5401 u90 90),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6016 u108 108),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2740,(R Z6961 u28 28),Z2740,Z2740⟩,Z3878⟩,⟨⟨Z917,(R Z5519 u96 96),Z917,Z917⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7367,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z5176 u84 84),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1161 71),Z5691,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R Z6456 u28 28),Z2306,Z2306⟩,Z3443⟩,⟨⟨Z514,(R (R Z5302 u63 63) u127 127),Z514,Z514⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5837 u63 63) u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2556 u117 117),(R Z6738 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3732⟩,⟨⟨(R u71 Z733 71),Z5429,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,Z6048,Z1746,Z1746⟩,⟨(R u126 Z2818 126),(R Z7068 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z974,Z5559,Z974,Z974⟩,⟨(R u7 Z1992 7),Z6260,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7447 u16 16) u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5095 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1060,(R Z5598 u96 96),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6314 u16 16),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7568 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5210,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5730,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2356 62),Z6532,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3521⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5342 u90 90) u96 96),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5895 u16 16),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2620,(R Z6847 u28 28),Z2620,Z2620⟩,Z3789⟩,⟨⟨(R u1 Z814 1),Z5466,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),(R Z6112 u16 16),(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u57 Z2943 57),(R Z7167 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4798 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5125 u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R (R Z5634 u96 96) u117 117),Z1103,Z1103⟩,⟨(R Z2183 u108 108),Z6356,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3325,(R Z7682 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R Z5245 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z5762,Z1353,Z1353⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6588 u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3575⟩,⟨⟨(R Z598 u108 108),(R (R Z5369 u90 90) u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5982,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2676,(R Z6897 u108 108),Z2676,Z2676⟩,Z3860⟩,⟨⟨Z877,(R Z5499 u117 117),Z877,Z877⟩,⟨Z1893,Z6166,Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R Z7287 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,(R Z5150 u84 84),Z182,Z182⟩,⟨Z1129,(R (R Z5662 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2257,Z6408,Z2257,Z2257⟩,⟨Z3384,(R (R Z7765 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z459 14),(R Z5273 u117 117),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1377,(R Z5784 u117 117),Z1377,Z1377⟩,⟨(R u104 Z2495 104),Z6672,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3641⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨Z2772,(R Z6988 u108 108),Z2772,Z2772⟩,Z4197⟩,⟨⟨Z942,(R Z5528 u117 117),Z942,Z942⟩,⟨(R Z1945 u40 40),(R Z6226 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3022 57),(R (R Z7401 u16 16) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4883⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z5181 u84 84),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u71 Z1169 71),Z5696,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2316,Z6472,Z2316,Z2316⟩,Z3451⟩,⟨⟨(R Z519 u43 43),(R (R Z5312 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1464,(R (R Z5842 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2573,(R Z6764 u16 16),Z2573,Z2573⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z6060,Z1752,Z1752⟩,⟨(R (R Z2849 u56 56) u63 63),(R (R Z7078 u16 16) u108 108),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4758 u84 84)⟩,⟨⟨Z982,(R (R Z5571 u63 63) u127 127),Z982,Z982⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6278 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7464 u16 16) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z5067 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29260 ok29260)
