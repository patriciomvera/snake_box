import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412128323) (lf 8855464081656258527296) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676909) (lf 909808495569223700) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 9371810766343270563868) (lf 12550758563) (lf 12550758563)) (node (lf 130305886871749) (lf 9372063008604333998182) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 7305703374689027883040) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 1080962874132037643) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 8486340042399976734772) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856315781190) (lf 134705074077790) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3277077) (lf 8191264187117543702566) (lf 3277077) (lf 3277077))) (node (node (lf 120407060603027) (lf 1117024658312331376) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1026940568519524406) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 7010483400919983849484) (lf 15101264032) (lf 15101264032)) (node (lf 3162431) (lf 999910174259544138) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 119860995244116) (lf 6644097059) (lf 6644097059)) (node (lf 13758931077) (lf 8855473095452583051340) (lf 13758931077) (lf 13758931077)) (node (lf 1144046262184165550) (lf 7305703369191469744150) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877965025450) (lf 9150395803058917769260) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13893198023) (lf 1103475376589717516) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 8191264183819008819232) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 139646432886795) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 9371900851529957670964) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558297154224275530) (lf 7453178234893030866952) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473693) (lf 7969903260431649685546) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 136349911810076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200686117023) (lf 1144040757645852726) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 765688909446594572) (lf 1876069) (lf 1876069)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 136354475212896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564253893) (lf 9150621005030519259220) (lf 14564253893) (lf 14564253893)) (node (lf 2023669) (lf 720660605190799386) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 85771235541020) (lf 647179) (lf 647179)) (node (lf 12819226795) (lf 8486367059599694495788) (lf 12819226795) (lf 12819226795)) (node (lf 696403) (lf 134702523744288) (lf 696403) (lf 696403)) (node (lf 3252619) (lf 855780690384781348) (lf 3252619) (lf 3252619))) (node (node (lf 117110136283283) (lf 1144019866924613643) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 9371981916323250487348) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 7453367386077380771848) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 104465953325118) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413179532) (lf 105565196386356) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 8412670162993851039802) (lf 106115691421857) (lf 106115691421857)) (node (lf 56631493189671) (lf 8191264172823892541452) (lf 56631493189671) (lf 56631493189671)) (lf 3260753))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 837755296490635292) (lf 101166882275464) (lf 101166882275464)) (node (lf 120410416455883) (lf 9372026973210245202010) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 909828290133966874) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 918828887084204043) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8855473077860397006892) (lf 12953460911) (lf 12953460911)) (node (lf 12544308436063486623812) (lf 1103478677137915946) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 1117012562409111563) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221082) (lf 1035933474257109046) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1144037465621381278) (lf 666609716033650700) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 882809987549134910) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 15301640246) (lf 10671579287) (lf 10671579287)) (node (lf 6644342851) (lf 9150503900445091135552) (lf 6644342851) (lf 6644342851)) (node (lf 1621361844068098150) (lf 7969714097152671875092) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3440987)))) (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 126456722931776) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 9150620994035402981440) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974479) (lf 7453178242589612261398) (lf 1974479) (lf 1974479))) (node (node (lf 1155211) (lf 13690830859) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049668) (lf 134702523547656) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528440295513) (lf 891813892027105312) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879587985) (lf 1144013269854748683) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 8043645206227906461748) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 134703462809670) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 7010555475006696325162) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 94568469331996) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 1144034160575987766) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806307) (lf 909804095509135372) (lf 6778806307) (lf 6778806307)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 9372062994310682837068) (lf 125908377247941) (lf 125908377247941)) (node (lf 202317723664432) (lf 909828289865531414) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 112710479093893) (lf 15436177510) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 1008900880973873196) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 134699570298892) (lf 1695943) (lf 1695943)) (node (lf 2089087) (lf 999887085186564128) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 954865381221548043) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 8855419039062914973748) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765570287405265141786) (lf 828753600028393480) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211553) (lf 855785096081817648) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 102266124582956) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689390) (lf 7527136375461634375738) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 57731139018789) (lf 7969786150348663422988) (lf 57731139018789) (lf 57731139018789)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 136354743648356) (lf 11745419427) (lf 11745419427)) (node (lf 14497136836) (lf 8412724223781565628506) (lf 14497136836) (lf 14497136836)) (node (lf 2023651) (lf 7453205266386399789082) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 954848888546885643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564847) (lf 9150503889449974857772) (lf 1564847) (lf 1564847)) (node (lf 680003) (lf 87968782811168) (lf 680003) (lf 680003)) (node (lf 3326211) (lf 104465953177636) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283269) (lf 1117004865827602443) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 954865381221548086) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 5534689831825006821388) (lf 6376087631) (lf 6376087631)) (node (lf 3309867) (lf 909834889216999492) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 123157382692916) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 8486484160886587736122) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007335) (lf 5903633724897170210836) (lf 15504007335) (lf 15504007335)) (lf 3391829))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 981870486713974812) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698520779) (lf 9371972933313251541088) (lf 14698520779) (lf 14698520779)) (node (lf 2023543) (lf 7453367395972985421850) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 1103490772168654896) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260685) (lf 855785095410728998) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 1026943869671735392) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559227) (lf 954875276826345526) (lf 12953559227) (lf 12953559227)) (node (lf 53332690018337) (lf 5682272791614206427148) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 891817186803892286) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 17046683702) (lf 14966579351) (lf 14966579351)) (node (lf 97322144410151951708749891) (lf 8855392024062220468288) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15906463915) (lf 828753600833699860) (lf 15906463915) (lf 15906463915)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 116561923440716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940565911115702276) (lf 9372062987713613070400) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114734799) (lf 7010483406417541988374) (lf 17114734799) (lf 17114734799))) (node (node (lf 1155085) (lf 14630838362) (lf 1155085) (lf 1155085)) (node (lf 1351106279510458404) (lf 8486511165991677591580) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756131000460) (lf 1103492968507588616) (lf 129756131000460) (lf 129756131000460)) (node (lf 1693419988130267224) (lf 855771895499833376) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1812111379) (lf 116557561364534) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8265060178308352278580) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 111058526994506) (lf 15101272277) (lf 15101272277)) (node (lf 3162395) (lf 792726999885283370) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 105563585773596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705591) (lf 1117015860944044086) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 828753600296828940) (lf 1876195) (lf 1876195)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 125358956118106) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302181955) (lf 8486511196778003169364) (lf 5302181955) (lf 5302181955)) (node (lf 16175169712) (lf 7453340372176197894166) (lf 16175169712) (lf 16175169712))) (node (node (lf 7526974222789667537028) (lf 16644104312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1116987273641377836) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 81371712847892) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783967) (lf 792726996127137828) (lf 17114783967) (lf 17114783967))) (node (node (lf 46732801122323) (lf 1144016568389681163) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 8486511179185817124916) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 7453277314084833198088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 7453376415266868084784) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 119858310889516) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019321196232862) (lf 8412580091001303466042) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604255219358924836) (lf 909828289194442764) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 139653412798566) (lf 12416589991) (lf 12416589991)) (node (lf 14497136776) (lf 8486529214475047567450) (lf 14497136776) (lf 14497136776)) (node (lf 1859763) (lf 101165404815386) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 1026906483658555403) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 8265123224305089069100) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 134703462531108) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 104460584468516) (lf 3514795) (lf 3514795))) (node (node (lf 954862087049461892) (lf 1008922871206674443) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814563866) (lf 1035930175722176566) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 6124985642184786214924) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506477) (lf 111063023091786) (lf 3506477) (lf 3506477))) (node (node (lf 6375596059) (lf 136351522422836) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 9371972912422530613306) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 6125012668180596998164) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 1188959098322862084) (lf 12080021515) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994520702000933650442) (lf 1144000075715231772) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 9372063005305799114848) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 972862188887408666) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 837768490630152203) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 981883680853508148) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 134701986414640) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211535) (lf 101166210482214) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 1144037459983581280) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559221) (lf 1080976068271767606) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315872) (lf 6125012663782550487052) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 909831585313407038) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293661) (lf 119859250413626) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 8486484164185122619456) (lf 15235326147) (lf 15235326147)) (node (lf 1974509) (lf 7010555462912068419604) (lf 1974509) (lf 1974509)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 126457528238156) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9371954907919625748556) (lf 117111747289283) (lf 117111747289283)) (node (lf 2089167) (lf 828753600967917590) (lf 2089167) (lf 2089167))) (node (node (lf 80999653353768227677749252) (lf 15033171979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8855473069064303984668) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521802424) (lf 7453376406470775062560) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 125351036895243) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 8412670159695316156468) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354476007636) (lf 6272523563778688778248) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293467) (lf 855777394668585002) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 123155772080156) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 1117018059967332406) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 7010528436916257636364) (lf 15504007363) (lf 15504007363)) (lf 3457347))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 139652607492186) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736546106338197510) (lf 8855464092651374805076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 909809593470238742) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 17046683659) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 765696606900404250) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3187075) (lf 909820588183601188) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 981890277923356683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633159703) (lf 8855464075059188760628) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410617757850) (lf 7305766411889671651336) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 909823888732012592) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 136350985551916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 8412634134196832010298) (lf 175926223028256) (lf 175926223028256)) (node (lf 134156258156740) (lf 7969849200743446724620) (lf 134156258156740) (lf 134156258156740)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275464) (lf 9150359765465805717532) (lf 101166882275464) (lf 101166882275464)) (node (lf 50032947060803) (lf 8855473103149164445786) (lf 50032947060803) (lf 50032947060803)) (node (lf 991349) (lf 6494019610548032061466) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 1116978478823964700) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 9150593961442522431532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 101166210785318) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 999910174259494948) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 1144030862041055243) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276699) (lf 954868679756480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612319) (lf 7010429357724455305228) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 999917876880851032) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 13690830902) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 9150666026733141884986) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500755045) (lf 6272613642368306118676) (lf 66527500755045) (lf 66527500755045)) (lf 3211609))) (node (node (node (lf 145136608681990) (lf 1138742) (lf 145136608681990) (lf 145136608681990)) (node (lf 11611234467) (lf 9371783744745506291740) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 9372026978707803340900) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 7453232291282698944544) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 981883680853491723) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1080962874132054068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7986733145) (lf 111063023394890) (lf 7986733145) (lf 7986733145)) (node (lf 3326223) (lf 7453340380972290916390) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 1144039658134208523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058205) (lf 1035944469373550646) (lf 12685058205) (lf 12685058205)) (node (lf 15101313240) (lf 7010456379322219577356) (lf 15101313240) (lf 15101313240)) (node (lf 3440955) (lf 8191327250706466537534) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972919820304) (lf 131953878499386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 8855446067257749012544) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 999900282278887444) (lf 16175177957) (lf 16175177957)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 119859653066816) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 9150611986836148224064) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906480301) (lf 5903651740395191353366) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 8855355975473992138780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 9372063014101892137072) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 7453277327278972731424) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8855274923874838855732) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856315781142) (lf 16443179112) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3326229) (lf 909818391173873702) (lf 3326229) (lf 3326229))) (node (node (lf 120409073885339) (lf 1144046255204073483) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244527) (lf 1035947767908483126) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 7453205258689818394636) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 111057654382666) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 123159530176596) (lf 6644129827) (lf 6644129827)) (node (lf 15369674949) (lf 9150621000632472748108) (lf 15369674949) (lf 15369674949)) (node (lf 1974385) (lf 7453277321781414592534) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 15301959780) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486540) (lf 837764092583657516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 1103478675124649996) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 909815092638990368) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 139647305891894) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520925874) (lf 8265123228703135580212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1558297154224275482) (lf 7453205256490795139080) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 8191264189316566958122) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 139648446742556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 1117024657037197366) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139264581) (lf 828759097855049740) (lf 57731139264581) (lf 57731139264581)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 139653010145376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277897) (lf 9150666041026793046100) (lf 13356277897) (lf 13356277897)) (node (lf 2007267) (lf 6125039693076896153626) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 837755296490422283) (lf 385055) (lf 385055)) (node (lf 1433771) (lf 8855301941074556616748) (lf 1433771) (lf 1433771)) (node (lf 6107603027) (lf 855771897982861344) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 909823886718533668) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626117) (lf 954875280517398604) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 9150666023434607001652) (lf 16711688377) (lf 16711688377)) (node (lf 6510338127) (lf 7453376393276635529224) (lf 6510338127) (lf 6510338127)) (node (lf 3195179) (lf 972881985465417790) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 112162266251316) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8855392020763685584954) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238713586335814) (lf 909804097522712588) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3293521))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 12349472904) (lf 864776894657511452) (lf 12349472904) (lf 12349472904)) (node (lf 13893214411) (lf 9372063002007264231514) (lf 13893214411) (lf 13893214411)) (node (lf 2007269) (lf 7453340374375221149722) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 9150620983040286703660) (lf 16174686383) (lf 16174686383)) (node (lf 12544308436063486623764) (lf 909820591069544490) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765))) (node (node (lf 10134634630) (lf 1117012563684425818) (lf 10134634630) (lf 10134634630)) (node (lf 855787295844155546) (lf 1080969471201902646) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1144036915530023070) (lf 7969660049559096819724) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391797) (lf 7453376422963449479230) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 15435874358) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 9371864829330008408128) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068098148) (lf 720657311219318804) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 864779649745649808) (lf 131954281152576) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953868503918561476612) (lf 9371981922920320254016) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1974447) (lf 6125039690877872898070) (lf 1974447) (lf 1974447))) (node (node (lf 1269899) (lf 14228185172) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 1103489669972656136) (lf 112713499443340) (lf 112713499443340)) (node (lf 13872496543863466164312) (lf 909828290536620064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 792721505079361672) (lf 102258474139659) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170899) (lf 8265006135112823734324) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 111058526797898) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 7305703380186586021930) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 98966515908636) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 1026943867054456886) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 972854491231846412) (lf 6913024067) (lf 6913024067)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 8412697198885266473044) (lf 117111747289221) (lf 117111747289221)) (node (lf 202317723467824) (lf 972878684648833046) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552835717) (lf 16107233392) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 1026915279751790636) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 1103475377126588436) (lf 1827023) (lf 1827023)) (node (lf 210015244697694) (lf 765703198936973348) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 7748434236364146507923) (lf 1026922976333217803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675520925844) (lf 9150566944242804670516) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122610245066955) (lf 7453232278088559411208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 7453340386469849055280) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638235) (lf 105564659515436) (lf 103914654638235) (lf 103914654638235)) (node (lf 1144019871287689374) (lf 7822284280641524072506) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13134604255219359170628) (lf 792710507210866700) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 139653278580836) (lf 15503515811) (lf 15503515811)) (node (lf 118760544960648) (lf 8486511200076538052698) (lf 118760544960648) (lf 118760544960648)) (node (lf 2023635) (lf 720660608143589402) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 954848892238331932) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 134701583253540) (lf 6107586627) (lf 6107586627)) (node (lf 3416479) (lf 111063023042596) (lf 3416479) (lf 3416479))) (node (node (lf 810733704834072708) (lf 1117004867103031372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 981886979388424246) (lf 32439015923739) (lf 32439015923739)) (node (lf 8523604059) (lf 5682263784414951669772) (lf 8523604059) (lf 8523604059)) (node (lf 3375405) (lf 107764488208452) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 125356405981236) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 8486511182484352008250) (lf 106115557171361) (lf 106115557171361)) (node (lf 127008828350631) (lf 828744804740546580) (lf 127008828350631) (lf 127008828350631)) (lf 3424597))) (node (node (node (lf 1368199) (lf 11543863340) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1008892084880850972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 9371981940512506298464) (lf 14698537163) (lf 14698537163)) (node (lf 8523817079) (lf 909811792493494298) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 9372062976718496792620) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 909823889604427824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1117015860944044043) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 981896874993221686) (lf 12685107381) (lf 12685107381)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 909831583702794302) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 105565599039546) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 7453232284685629177876) (lf 1859787) (lf 1859787)) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 119860458373196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758931139) (lf 8265096220299510841420) (lf 13758931139) (lf 13758931139)) (node (lf 2089191) (lf 7453205264187376533526) (lf 2089191) (lf 2089191))) (node (node (lf 42334217707533) (lf 14630469643) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351106279510458380) (lf 8855446047466539712540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 134699301863432) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 7969849211738563002400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 119852807667723) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 8855355988668131672116) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930389) (lf 134703731245130) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 909828291207708714) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 112160655638556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 1144037459110920246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (lf 3506497))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 126458467762266) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151012419) (lf 8855446078252865290324) (lf 56630151012419) (lf 56630151012419)) (node (lf 974947) (lf 7969849206241004863510) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 16643981323) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 1144008871808253996) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 134700107169812) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114587327) (lf 101166478606372) (lf 17114587327) (lf 17114587327))) (node (node (lf 46731190509573) (lf 918839882200645639) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 8855446060660679245876) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244874) (lf 855785093397463048) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 8191246178216592326704) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 123156845821996) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8486367067296275890234) (lf 1581121) (lf 1581121)) (node (lf 134156258156770) (lf 101164465651724) (lf 134156258156770) (lf 134156258156770)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 136355548954736) (lf 11879637129) (lf 11879637129)) (node (lf 14497120392) (lf 8855464095949909688410) (lf 14497120392) (lf 14497120392)) (node (lf 1728691) (lf 909811792090529818) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 1026906486276390940) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 8486484153190006341676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 111058526748708) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 909835981346619428) (lf 3547567) (lf 3547567))) (node (node (lf 7822230220957683957892) (lf 1008922874092453972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414162721943142426) (lf 1080966172666970166) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862875) (lf 6272559594774731063308) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 972888582535184458) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 139650057355316) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 8855473085556978401338) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805189808295) (lf 6272586620770541846548) (lf 135805189808295) (lf 135805189808295)) (lf 3359063))) (node (node (node (lf 1188959098322862084) (lf 12080734260) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102816082665643) (lf 7084387479601361141788) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 9150621013826612281444) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 909815090625413152) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731785) (lf 864790088797028363) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1008905279020384308) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 134702926594110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 1080989262411497483) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 1117004865827602486) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 6272586616372495335436) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522871) (lf 972881979022901310) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 8855419045659984740416) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 7453277320681902964756) (lf 1941733) (lf 1941733)) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 131955086458956) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 2089135) (lf 7453232285785140805654) (lf 2089135) (lf 2089135))) (node (node (lf 81000833945388945089052676) (lf 15033524320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 9371981903129110954012) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 8191246169420499304480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 131948911968267) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 8486457135990288580660) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 7453115184498247565320) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 7453367404769078444074) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 1144039658134208566) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 7305676342096147333132) (lf 15504007331) (lf 15504007331)) (lf 3178821))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 9150611997831264501844) (lf 15503777987) (lf 15503777987)) (node (lf 811059) (lf 8191264178321450680342) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 17046790270) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 9371783753541599313964) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 1103475377529241626) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3195139) (lf 972870983906312228) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 1008911876090232843) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 9371972909123995729972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 7453340364479616499720) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191327243009885143088) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228692) (lf 139649520484396) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8855355991966666555450) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 855760901994168332) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 882786900221427845) (lf 1105931) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12349472934) (lf 810733698457960476) (lf 12349472934) (lf 12349472934)) (node (lf 99739700883462732043010058) (lf 9150621008329054142554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 828755800259641370) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 810742494416699403) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333661712) (lf 8855464070661142249516) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972369429) (lf 134702523793446) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227913) (lf 111057654333476) (lf 3227913) (lf 3227913))) (node (node (lf 3691241495) (lf 1144030862913814612) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 981890277923356726) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144037465621479630) (lf 7231790286609372577804) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260721) (lf 118759604682840) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 14227767350) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 9372026955618059157562) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 7010483405318030360596) (lf 66528037642343) (lf 66528037642343)) (lf 3227993))) (node (node (node (lf 1122437) (lf 12483354682) (lf 1122437) (lf 1122437)) (node (lf 12550774955) (lf 8486367050803601473564) (lf 12550774955) (lf 12550774955)) (node (lf 1495239061920104516) (lf 9372063007504822370404) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7986798647) (lf 747685504442744864) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436088337) (lf 1008905279020367883) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1144013269854765108) (lf 1466419) (lf 1466419)) (node (lf 6376071191) (lf 134703731900490) (lf 6376071191) (lf 6376071191)) (node (lf 3178773) (lf 7969849215037097885734) (lf 3178773) (lf 3178773))) (node (node (lf 102815008792731) (lf 1080990363735162982) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 1080980466318344246) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 7453178237092054122508) (lf 123709958062240) (lf 123709958062240)) (node (lf 3473723) (lf 972881980096708670) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225552) (lf 136351925076026) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 9150593972437638709312) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 7453340371076686266388) (lf 16175177933) (lf 16175177933)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 123158187999296) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 9371972915721065496640) (lf 55531042086981) (lf 55531042086981)) (node (lf 1974503) (lf 6125012669280108625942) (lf 1974503) (lf 1974503))) (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 9371864809538799108124) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 134699301502984) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654621749478) (lf 8191147090228696973344) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10805715081) (lf 1116991671687872523) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 7527136372163099492404) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 909831586185822270) (lf 1777753) (lf 1777753)) (node (lf 3162391) (lf 972868785957175334) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776339) (lf 1144046256076603504) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 1080983764853276726) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 101164465291276) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8191327257303536304202) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 3473779) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 9371981929517390020684) (lf 14295801989) (lf 14295801989)) (node (lf 62129454063665) (lf 8191147084731138834454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 15436144742) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763674252) (lf 864785690750533676) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695947) (lf 855760902866583564) (lf 1695947) (lf 1695947)) (node (lf 1941693) (lf 999887084515360800) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 864793387331960843) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 8412697181293080428596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224209946) (lf 765686706262540296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 909820590197129258) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 98967589650476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551866527) (lf 1144046255204073526) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731139264549) (lf 7010555458514021908492) (lf 57731139264549) (lf 57731139264549)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 126459138850916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564253833) (lf 9372026969911710318676) (lf 14564253833) (lf 14564253833)) (node (lf 2007251) (lf 6272613645666841002010) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 864776894657298443) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 9150449846254446313516) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 909815093511405600) (lf 5704933443) (lf 5704933443)) (node (lf 3293443) (lf 972874282441244708) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 1008918476045942860) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261812) (lf 9372026952319524274228) (lf 136352328261812) (lf 136352328261812)) (node (lf 8523620447) (lf 909801896888844296) (lf 8523620447) (lf 8523620447)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 9150539925943575281722) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238713586335782) (lf 8191327223218675843084) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342673))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 918820090991263772) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8486529217773582450784) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 7969849208440028119066) (lf 2007253) (lf 2007253))) (node (node (lf 1695919) (lf 1026915282369413164) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 9371981911925203976236) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308434414017740820) (lf 134701583761450) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))) (node (node (lf 10604437638) (lf 1144034161448697946) (lf 10604437638) (lf 10604437638)) (node (lf 846779546229620890) (lf 1116998268757737526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7969885257028256448574) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 16107044918) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 8412670166292385923136) (lf 5570617411) (lf 5570617411)) (node (lf 1941707) (lf 765693303332306964) (lf 1941707) (lf 1941707)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3228009) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 136352327729216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940561512599404548) (lf 9150666030031676768320) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114734823) (lf 6493974572352735019030) (lf 17114734823) (lf 17114734823))) (node (node (lf 1400971) (lf 14227767307) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 8486484144393913319452) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 1103490769484300296) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583272) (lf 999900283084193824) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1204243) (lf 105557411676171) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8486367063997741006900) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 134703731048522) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 7453277332776530870314) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 10469425180) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 1035951066443415606) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 76972793561100) (lf 6913024035) (lf 6913024035)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 139652204838996) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 9150566961834990714964) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657386792259289136) (lf 999900282413105174) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 112711552966797) (lf 16107044875) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 1035922479140749356) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 1103478675661520916) (lf 53331750412365) (lf 53331750412365)) (node (lf 210015244697662) (lf 101166210138148) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1220629) (lf 1080966172666970123) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 9371927873127721943092) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066907) (lf 6494019600652427411464) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 112161729380396) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588751483038) (lf 8043645209526441345082) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604255219359170596) (lf 855785093665898508) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 131956831289446) (lf 15503581351) (lf 15503581351)) (node (lf 13289160840) (lf 8855446081551400173658) (lf 13289160840) (lf 13289160840)) (node (lf 2023603) (lf 765696601867190298) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 981870486713761803) (lf 1187975) (lf 1187975)) (node (lf 62126769446959) (lf 8855392013067104190508) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 134701985955876) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 909831583300042788) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 981901273039798283) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 1008908577555300406) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8523604047) (lf 5903624713299868942348) (lf 8523604047) (lf 8523604047)) (node (lf 3440941) (lf 909835988728627270) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 9371954898024021098554) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577781959) (lf 7453160227091591118868) (lf 16577781959) (lf 16577781959)) (lf 3473749))) (node (node (node (lf 1630343) (lf 12080021511) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 1035913683047727132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 9150666047623862812768) (lf 14698504387) (lf 14698504387)) (node (lf 8121147495) (lf 8191264180520473935898) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 98959670804491) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 864790088797044788) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1103492971191943216) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221))) (node (node (lf 32437673615379) (lf 1117015862219309152) (lf 32437673615379) (lf 32437673615379)) (node (lf 12685107373) (lf 1008918473160097846) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 7453160222693544607756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 7969903271426765963326) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627843104918) (lf 112162668904506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 9371900858127027437632) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 6494019607249497178132) (lf 1663147) (lf 1663147)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 123158993305676) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14295802051) (lf 8855392030659290234956) (lf 14295802051) (lf 14295802051)) (node (lf 1892559) (lf 765694402843934742) (lf 1892559) (lf 1892559))) (node (node (lf 42334217674757) (lf 14630871130) (lf 42334217674757) (lf 42334217674757)) (node (lf 1351104630041640972) (lf 8486529180390187106332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 1103500665089097736) (lf 5436465227) (lf 5436465227)) (node (lf 136905708437720) (lf 8191210140623480274976) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5570224147) (lf 119856096297014) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703204) (lf 9371864822732938641460) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885013) (lf 122053643190352) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 7453340383171314171946) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 116558702215196) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608856825886) (lf 1035953265466703926) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789603) (lf 6494019602851450667020) (lf 15369789603) (lf 15369789603)) (lf 3522881))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 131956025983066) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6912794691) (lf 9150593983432754987092) (lf 6912794691) (lf 6912794691)) (node (lf 974931) (lf 8191210135125922136086) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7084387488397454164012) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502292496) (lf 134702523662358) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140204243140798) (lf 855777391849848868) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46732801187861) (lf 918839882200645643) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 9371954894725486215220) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060489244826) (lf 909828288926007304) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 909823887121399856) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638221) (lf 125355869110316) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 8855301948771138011194) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370116) (lf 7231979437793722482700) (lf 134155788370116) (lf 134155788370116)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 139654083887216) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 1108019663920054450) (lf 828753601236353050) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302667) (lf 1080949679992307723) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 8855419034664868462636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 16442327076) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 111056043720740) (lf 3383707) (lf 3383707))) (node (node (lf 954862087519248516) (lf 1117009263874179083) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103916399583387) (lf 1116994970222805046) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862863) (lf 6493920523659648335884) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 999910180299456586) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 12482723894) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305052832) (lf 9150620990736868098106) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108012517094375590) (lf 7010456383720266088468) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424599))) (node (node (node (lf 1188959098322862084) (lf 1105974) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745468587) (lf 8486340029205837201436) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 9371981942711529554020) (lf 44535388921869) (lf 44535388921869)) (node (lf 1040503) (lf 999887084515000352) (lf 1040503) (lf 1040503))) (node (node (lf 3288473609) (lf 918833285130780683) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1026919677798301748) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 134703329247300) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 1144026463994478646) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401054597152) (lf 6493947545257412608012) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359035) (lf 999903577189777470) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 125356808634426) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 1941709) (lf 891813891221798932) (lf 1941709) (lf 1941709)) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 6644080675) (lf 136353133035596) (lf 6644080675) (lf 6644080675)) (node (lf 14295867589) (lf 8855464088253328293964) (lf 14295867589) (lf 14295867589)) (node (lf 17114652879) (lf 6494019608349008805910) (lf 17114652879) (lf 17114652879))) (node (node (lf 81000834017446539126980612) (lf 15301640199) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 9372026939125384740892) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 720652914045222924) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 891800694129475616) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013707411) (lf 136347495350283) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 8855392017465150701620) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909905947) (lf 7453151213295266594824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 126454307012636) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117051) (lf 1080990361923141686) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859779) (lf 7453250294686092181516) (lf 1859779) (lf 1859779)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 126458870415456) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503843527) (lf 9371972926716181774420) (lf 15503843527) (lf 15503843527)) (node (lf 679987) (lf 909809595080851478) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 810733698323546123) (lf 385041) (lf 385041)) (node (lf 1450159) (lf 8043645201829859950636) (lf 1450159) (lf 1450159)) (node (lf 12396716473473078755344) (lf 1103492969715548186) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3219847) (lf 93465468026916) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 1026926274868150283) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 8855473082258443518004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338139) (lf 7969849198544423469064) (lf 6510338139) (lf 6510338139)) (node (lf 3260711) (lf 891817192172601406) (lf 3260711) (lf 3260711))) (node (node (lf 846764701413228684) (lf 12080037940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 9150503897146556252218) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273482279) (lf 7453376395475658784780) (lf 57731273482279) (lf 57731273482279)) (lf 3211601))) (node (node (node (lf 1105927) (lf 9328574471) (lf 1105927) (lf 1105927)) (node (lf 11812520072) (lf 8486313007608072929308) (lf 11812520072) (lf 11812520072)) (node (lf 12175202411205714526218) (lf 9371981937213971415130) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 958549) (lf 7453250302382673575962) (lf 958549) (lf 958549))) (node (node (lf 1433735) (lf 94561624227851) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 9150611975841031946284) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 909818392046288934) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 999917870841004068) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 1008926169741606923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 1008911876090232886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 7305577262904345001996) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 122058139566174) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 14630469686) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 9372062984415078187066) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 7305631310497920057364) (lf 66528037642341) (lf 66528037642341)) (lf 3359067))) (node (node (node (lf 1187977) (lf 12482723851) (lf 1187977) (lf 1187977)) (node (lf 11745452195) (lf 8855301932278463594524) (lf 11745452195) (lf 11745452195)) (node (lf 1495239061920104460) (lf 9150666050922397696102) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974903) (lf 8191102054232423186464) (lf 974903) (lf 974903))) (node (node (lf 5436219409) (lf 1008905281906409524) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8043618184630142189620) (lf 3691421747) (lf 3691421747)) (node (lf 5973270551) (lf 16443179088) (lf 5973270551) (lf 5973270551)) (node (lf 3195157) (lf 855775195645329446) (lf 3195157) (lf 3195157))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084401006900703232156) (lf 1117009263874179126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101313184) (lf 693631315408535564) (lf 15101313184) (lf 15101313184)) (node (lf 3506491) (lf 999903577860980798) (lf 3506491) (lf 3506491))) (node (node (lf 106113677910173) (lf 139650460008506) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 9371954901322555981888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 7969849205141493235732) (lf 16175177901) (lf 16175177901)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 125357211287616) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412128261) (lf 8855473088855513284672) (lf 46734412128261) (lf 46734412128261)) (node (lf 2089201) (lf 7010456384819777716246) (lf 2089201) (lf 2089201))) (node (node (lf 614411) (lf 13690830855) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8486457122796149047324) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1103478674856214536) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 855785095008075808) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 1116991672963498036) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 7822284277342989189172) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 134703462613062) (lf 6510288981) (lf 6510288981)) (node (lf 3211543) (lf 828759099868315690) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 1144050654123114616) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 1117012562409111606) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 855760899175383052) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 999917870841004112) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 9150666036628746534988) (lf 15369543813) (lf 15369543813)) (node (lf 202317723664464) (lf 855785094336987158) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877965025420) (lf 918828887084285996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966972615) (lf 76973666336780) (lf 14966972615) (lf 14966972615)) (node (lf 16376496316) (lf 972865487422292000) (lf 16376496316) (lf 16376496316))) (node (node (lf 12013756563) (lf 918836583665713163) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 8486484157588052852788) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558295504352788506) (lf 909801896485879816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 972870984980430890) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 11543167020) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 1144050653250650166) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531981545509) (lf 7453277316283856453644) (lf 55531981545509) (lf 55531981545509)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 131956697071716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 9372062998708729348180) (lf 14564237449) (lf 14564237449)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 918820090991050763) (lf 647215) (lf 647215)) (node (lf 1433767) (lf 9371810775139363586092) (lf 1433767) (lf 1433767)) (node (lf 745555) (lf 1103492970118201376) (lf 745555) (lf 745555)) (node (lf 3318163) (lf 96764002959396) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 1026932871938015243) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 918836583665713206) (lf 1531963) (lf 1531963)) (node (lf 6510338079) (lf 8191264170624869285896) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 104465953521726) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 9371900854828492554298) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 5682272796012252938260) (lf 15504007367) (lf 15504007367)) (lf 3375445))) (node (node (node (lf 1122439) (lf 11543830572) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 954848888547098652) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980291) (lf 8855464099248444571744) (lf 13758980291) (lf 13758980291)) (node (lf 2007221) (lf 8191210137324945391642) (lf 2007221) (lf 2007221))) (node (node (lf 7600842271574581133446) (lf 1080958476085461003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 9150666019036560490540) (lf 12953460909) (lf 12953460909)) (node (lf 12544308436063486509076) (lf 134702523875376) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244301) (lf 7453277330577507614758) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1026943867054456843) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1144019866924613686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018385) (lf 666609717644263436) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 8191246185913173721150) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 16643981366) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 8486457142587358347328) (lf 6644392003) (lf 6644392003)) (node (lf 1941675) (lf 909808493555646484) (lf 1941675) (lf 1941675)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 139650862661696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11953940565910645915652) (lf 9372026958916594040896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175128751) (lf 828750302432985110) (lf 16175128751) (lf 16175128751))) (node (node (lf 1663115) (lf 14228217940) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 8855419025868775440412) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062962225558880396) (lf 909801899371872264) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264583256) (lf 7453340377673756033056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 112159514787894) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8855301945472603127860) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297300) (lf 1103503968053215306) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3326231) (lf 7969786166841337839658) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 102265050841116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 1080987063388209206) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 6272640659568023879692) (lf 15504023779) (lf 15504023779)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 1017911383730471075) (lf 123159932829786) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8412670172895966150788) (lf 8412724220483030745172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177905) (lf 7305766419586253045782) (lf 16175177905) (lf 16175177905))) (node (node (lf 6346382602072256233604) (lf 16107266160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1080958476085542956) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 134702523645972) (lf 62127843434573) (lf 62127843434573)) (node (lf 1720444884563509310) (lf 909818389160312868) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46731190509587) (lf 1116994970222805003) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680279) (lf 8412724202890844700724) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 7453250292487068925960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 7453367408067613327408) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186381) (lf 116559775957036) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287591070) (lf 8265006138411358617658) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13134604253569890156580) (lf 882806691430170636) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 9150593986731289870426) (lf 118760544960648) (lf 118760544960648)) (node (lf 1859795) (lf 792718200034066458) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1008892084880637963) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 9150539918246993887276) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 16443179044) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 972881979022753828) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248530) (lf 981901276328181844) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629402) (lf 1026922976333217846) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 666609713080860684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 999907981276201030) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 131953475846196) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 9150611983537613340730) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577781927) (lf 693635708891643924) (lf 16577781927) (lf 16577781927)) (lf 3490133))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833034) (lf 1080949679992520732) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8043708269824413548682) (lf 9372026976508780085344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991351) (lf 909811794104107034) (lf 991351) (lf 991351))) (node (node (lf 3288473613) (lf 98965375074356) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 918833285130797108) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 134701986218032) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1144037459110920203) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1035940071326974006) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457315920) (lf 693631310845132812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 8191264200311683235902) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 129757540335786) (lf 7453250299084138692628) (lf 129757540335786) (lf 129757540335786)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9371900864724097204300) (lf 15369543875) (lf 15369543875)) (node (lf 1892527) (lf 909809593067274262) (lf 1892527) (lf 1892527))) (node (node (lf 42334217805837) (lf 15033491552) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8855464061865049227292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 134699302060040) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437688) (lf 855771897110446112) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570256915) (lf 123154631229494) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460461703188) (lf 8265096207105371308084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950553) (lf 5460866824533992112136) (lf 16711950553) (lf 16711950553)) (node (lf 3277083) (lf 7969849217236121141290) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 119857237147676) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 1080989262411497526) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1892579) (lf 828755799320117260) (lf 1892579) (lf 1892579)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 136354072559706) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912860231) (lf 8486529211176512684116) (lf 6912860231) (lf 6912860231)) (node (lf 974899) (lf 855766399552307222) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 17046757502) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 1103492969447112726) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162371) (lf 891806189405683748) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 954868679756480523) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161687) (lf 8486529193584326639668) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060489179290) (lf 999900281473581064) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 8191264192615101841456) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 131952938975276) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 9150449853951027707962) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260036) (lf 7453340366678639755276) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 139654620758136) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 9371972930014716657754) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007157) (lf 7453232287984164061210) (lf 2007157) (lf 2007157))) (node (node (lf 1433739) (lf 1116978477548142603) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 9150566939844758159404) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 981901281160872082) (lf 16442523684) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178761) (lf 972888576092618788) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 918839882200645686) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862815) (lf 828743704692031500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 111063023288394) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 12885426230) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 9371981919621785370682) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243941) (lf 7453178241490100633620) (lf 62129454243941) (lf 62129454243941)) (lf 3490135))) (node (node (node (lf 145136138895364) (lf 442379) (lf 145136138895364) (lf 145136138895364)) (node (lf 102815948431523) (lf 8855274910680699322396) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 828753601639006240) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957257) (lf 954862082686615563) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 1035926877187260468) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376071239) (lf 134703463465030) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 101166210678822) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 1117018061242564708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685058221) (lf 1026937269984591926) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179297) (lf 828747003226963980) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 104460584615998) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652048) (lf 126456320278586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 909828289731313684) (lf 1941677) (lf 1941677)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 139651667968076) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 9150611993433217990732) (lf 15369609413) (lf 15369609413)) (node (lf 17114652847) (lf 7453250300183650320406) (lf 17114652847) (lf 17114652847))) (node (node (lf 112709673787525) (lf 15301927012) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 8412526040109193527340) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 134699569938444) (lf 6375989319) (lf 6375989319)) (node (lf 3113076) (lf 909815091028377632) (lf 3113076) (lf 3113076))) (node (node (lf 14161191059) (lf 139647037456438) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 9150539922645040398388) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 7453160220494521352200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 909820588586516522) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 1117019159478976566) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859747) (lf 7969759128750899150860) (lf 1859747) (lf 1859747)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 131956428636256) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13651122103079349665842) (lf 972859989864153110) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647185) (lf 810733704162213916) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 8265006130714777223212) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 84670247731226) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 101166881308708) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670547) (lf 1080969471201902603) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 9150620987438333214772) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 855758702970912776) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 909831590682116158) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 102266661453876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 9371864826031473524794) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273252903) (lf 909804095912099852) (lf 57731273252903) (lf 57731273252903)) (lf 3244369))) (node (node (node (lf 73735) (lf 136348770959367) (lf 73735) (lf 73735)) (node (lf 12349390984) (lf 8855247889082935050268) (lf 12349390984) (lf 12349390984)) (node (lf 12175256455500754599946) (lf 9150666044325327929434) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 958517) (lf 7453277323980437848090) (lf 958517) (lf 958517))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 9371972904725949218860) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103492970520854566) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 6494019617145101828134) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 1008926172627337306) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221098) (lf 1026926274868150326) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144037465621479582) (lf 7453151215494289850380) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3326257) (lf 7969876249829001691198) (lf 3326257) (lf 3326257))) (node (node (lf 14966595743) (lf 15033172022) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 8265060184905422045248) (lf 5033730115) (lf 5033730115)) (node (lf 1621357445551800420) (lf 7453205263087864905748) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391835))) (node (node (node (lf 1138699) (lf 12483387450) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 9150449837458353291292) (lf 12550791339) (lf 12550791339)) (node (lf 1495237412451287052) (lf 9372026979807314968678) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114800375) (lf 7453250305681208459296) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 1026919677798285323) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8412553066105004310580) (lf 3959857203) (lf 3959857203)) (node (lf 6375923735) (lf 134704671424600) (lf 6375923735) (lf 6375923735)) (node (lf 3227925) (lf 909818389563260966) (lf 3227925) (lf 3227925))) (node (node (lf 102814874558611) (lf 1117024657037197323) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1144030862041055286) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 6272613637970259607564) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522875) (lf 909835981749305414) (lf 3522875) (lf 3522875))) (node (node (lf 123705863954589) (lf 112163071557696) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 8486529200181396406336) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 909808493958610964) (lf 15906676941) (lf 15906676941)) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p34119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed416c50fd8ad612ea82bc05f21021fbc39f82410026001c82b508180be1b7c3869080a0f341e412250fb832e07da3c2c8130f09418608981cd010a0d24199817321ce41ec38a46bb8032032483086baa1f31fbc3a450f7823243d603481e902c11e7e415879ea1e7046485a47ad8f121eb23d4c7a9019143c637880c8a0c70d24064906302e53f1606484bb1f8a1bba877c03d00be03cc0cc80730dfa04e2876d0a903e943ae02f80eb013201cc874d0a70dcd439e089815ca1cb131c29e8522a1c714f4634426b810a09aa866c659219943861c283b6a1bf032429f81f8a1bb21443bbc8430eed436e83d872aa1b3204c3a350d78f8a1e2437650d58132434e3a487ef0dd54346418878ea19f1a34420c69f105e210c42046d18da21f3a114c65f04514336335868ca19721443efc8430fbd408e83d87448eeb408c3ba4831906620c2864c6f701911f5e3eb87f910ad1f2642187c89fdf0bfc18b47418e823fbc16950c7843e1ce639c9046a18b0edc813d0270ee9430e17f83158cbe0c52860c6750a8a1aba85fc1e307613e4e7c9869ea17b17647d550bb86060e441a75073820241ca426c84f109a3ef237ec6fd107a1b6285cc65905fe0d3c3ba884f105a1a3285bc0ff0d8d40fe06780d5207d42d603481e702bd42ce1e28105041508a617f8228a16309b406490610e8542be41d8740a15b0ecc16c50ab90561cea854c72b214f20ac36d50a580c6427a114c31504520d3a851c84f0ee9428607183b0a0fb1d0c83e82d4a13f00f403846e5907a1b92821d04305a93ebe31f869f1f5e207a84ec6d50d5d40d632c9034a13716b4826c63f209a1fea84cc08500c6087c845873984da1ce484bc83d0e8541e683c873aa12b081c1ec509380c6422a83ac1c50336032404d87a98dde20ec37146c78112013c05746b98e6e1cfc35c86c70dae1eac83a46f38de60322360c0c90dde1bcc35c86c10dae1ea483ad07500e9424641587a8a11f1cdc845508d8e7e1fbc3d5508b843e090a844c1e7210f01a40b250858362082a841c0e700560582840c071000a057283fc09905a61b9483ec83d0ead41de83b80c8a0f720ac384507990561bca83bc6f51fce05723aec6c70eb941d60048438a0e702240d8903ea0e320ec38246bd80c21af2837c061007e03cc836c0712083032482086d6a0d7204c38b5053a0a61cda834c1cd02b9419e41d8736a0cb20f438947a590761e92831c71320c320f4378505f8e4e07da82ec3b30926416e0fa80c920821c9a0c8c08b03211af608980c90dde1bc435c86bd0e4e1c4c0fb853d02e9416608c815ea0af057403890558e0a414e41d86d6a0a31ca4827c83d0df94136427881ea0971b1c39f50498e7e032436386f6832b022c0ca5047843e09020cac12103294116169904381921d54820c83b0ddd40fe02a80ae903303441d846cf8d9e206281ecf9f0d1540ee36a86aca037022c0ca4fa3894e158a1d5c66b1f450ea61d580e107511dce332841d09dd1b4e36987728453406c3ba4227844e08a432a5039a05615ba81bc67f0d2f19841a186968d2b198428a86948da31b4441b50358daa3ef2819c0a309213ef633586ae8d971b2c4208fbca00b40143ba5031905e1d8e4218762a05f0b2c1db502d83d60eb40728560a0431a7c2b9902110811b5642686d5107f20fc34f502ba0261fca814c6610d2d409e36a878aa04b19dc35750238daa1e2c1dc47cb8f161db6427876c8d9b1f2c3668845908a1a7a810c8430fe5407e2638522a03b213480dc84f0ec13f7e18b87658d3e3f7c3b2501983e2405e1dc90158f1a404e36588410d3d1a3e32c868e9047208c31f50118e3e403e41987caa01b04a40938654a0171f943fc877ca0131f1c803c84f0fb94016427882ca007198434a5001840e16027ffc6cd0ee20cf27fec63f0fc220cc41147d3909e1f4a7fdc8330ec90b9617b82e501cd3fe63218fb49fef0b041414ff58bfe10a42444ff38c92190c28986949fe317d47e0c46909111fd6345856f106220cc3fa4c218cee0e2c19d4c1f894e3f4a60ec39d06c1306e1f98fc0977b199c19f837106452eee5dd8bbd0bae17746114bbd984e17646104bbb983e30742ed8c1a97732ee45de85dd17753fbe41d87549fdb0db41b24feb819e034c2ae478190761e027f4c3730d4d3f9e409870a9fcb0dac18383229fc7036406f80369fc31a7c3ff8fdf906621127eec1051fb7076c1054fd98c620af47ebc4ab01cd3f5608f84d69fa7077c2ae469b8d021a6a7e8c10503b608323f4c83b0fd13f3e08c814c842b033406d8210841f0854067820e8d3b145c34e4fcd8cc21a727e5c6610cfe1a627e4c3cd1f8f042417c4fc590761eea7e1c2bd0c413f0604784a108dd157e33385b88ab7157c071855a9f7f1a7c1db884110861e327c9c8450d9a1d9442086cb105e3e4a7ddc6031f753ef632c869e9f7719147dcc37b0d4d3ede3228fb586ea1a9a7d9c5211f631a7c3ee8faf909e20fa7d6c22505053eae32c868d0b5a3ea641787fd90861ff2148c2910d3e1d3c40d88469f4f180c3534fa58ba23e3a7d1c68d1f431ab47cfc82d1f3b213c4264f9b8252063a7ccc50b0a1230ca7cbc6590ce21a3a7cac4cf09a200da7c9c68f0c6e0c527c8c30307020d327c7c225057e093a7c6c53d1f17131c2904f89859e0a42345c6590d15) (ReplayFast.packedGroup 6 0x9b43a18749107a1fbc3ab86eb05a602641d9912ea11f0a241438d888fbb01a40ed81648eab02140e7834922ce05ca39fc1051fba1b1c058873986e61c2e30182a0887f0abc7718e57039e0d2421f8e79076a03e41a482af0e151c5e2b58f008e2702143968729102620f43a3871322351c2e0428eaf04360a1c3a08270887f021403481db02be00ac00f810d023237ac21f8d9301de0a24021819d0e134354137443f820a337c21f8fdd0d8e02c425cc3731f4d10fe04284b880e701cc21f8ef91e563c5473180830e1203f47b54709843e0ab47668f71050e09b43a1883d1ed61d5c31282d4887f10fc72f8ee71e1a388c37bc08306920ad410f82710e8a12be41587090e0910fe157843f0e161c5c72e8e1f1b3a020c0e783331d7203bc0318219051a0114120873f0e6e1fbc41d86f70dd61d54064809d05aa12bc78f4717855e021410f87171c1235b41a482710e8a1d0c415883d0e6a1cec3ab828901de087c0318e17008a422c16a82370bae38f238bc333043e021403182af0e2e35ec14487388e2f0ccc10f808500c60abc1a4916e8e170abc7718e571c36364c04281cf0692018408980ef051209bc3a18749107a1fbc37887570e3205cc0cb819b1cf2041416983b30416077c78090791dfd10fe21f87171cba1c2c70f473d8c061222385c3330e0a1c2c409873d055e018c89d8eb88e2f0abc38b8e090666087c0428063208e1cec415874504da0a1c7294717843e021403182af069209c43a287430e9220ac41e87ef0e761d5c38c871701fa44cc71c47178692073c03182af208e0ccc8bc917101fe1b1c1428e3d05aa189471c4705839e018c19990e6887f395c21f851d81fa3bfa21fce1b0226073c7718349010a0abc21f84b9832e05cc38b88130e8e45a221fc0ff055e1b1c8b582850e8620f43ab82d51e06091e3128efe80e701cc77c8f2b1cc63c541238d3a866f073407a86db10561cac0fb8fb11f1901e60318079087e1b5c2dd883b211d0cbe83c84990ad61bbc41d87270f7607ec16784b8848f03d410f8083055a018c111826d0e8a20ac36d807884470a1c7664073848e45747738ee31a56395c70d82af010a0d2402f80f5039e044c3828337065e44a40bc81730a3601cc73c83b504463c0428e8743107a1ca43c181fb072a1594354855a8a3b03d402f8085055e09c40038eff00e23c0c36d862510561d6487f4223810a337428e916104e2088c7d7407381ea017c04282af012207bc8b5874510561b6c8af84c70a421f74427871d00e600f40d2515f8e8620f4378915ea2d702148b4c27104363aba8b0c743107a1bc48b5512981ea017c1a48085055e1c5438b882b10261b6c3a39128a103017c0384705839e03d402f8349055e439c382883b0dae017c04290810fde1d24894d12904e145761238063056a45741998e091c46347c70f8083039e03d41a4821f04e21d143a18749105620f43f786db0de21d5c38c91611c7645a48bcce13076a0b4c1438e16a2d3073c08081df22d20ecc10591718106065c0d88173022237328b4c0f5056a0b4c1429073214a37328b0d0791c71457615a915d1a42397c70480f503a6415a8aec2b500c6020c8b881cf056a458478650c783be15dc1064247a2d2091c8638ee71dc634ac72b8d93055e02141a4805f01ea00ec144915d04dd457e07a805f055e45aa863c33322be3822123d169218e45a404181cf048e3b9c7718d2b1c36364c157834900be0a24137874510561c24873516d8aee083a123c1cf0106018c15a916d1a623c347118da70692087c08980eb007609c43a28743105620f435f873b0de2006412380c922ef0f6c21985bb092645d6798917380da10fa8b6c2b500c6020c8b691718692087c8b7c2710e8a20ac39d9046a2db0ad40e79161a2c2387a8b5c549019145a677c8f2b1cc63c5469d8db700c60ab4041821f01ea00ec144915d04d9431e72b8e5f1af6397403182b501020a248635167a1b209c28b2c57722c7077c2b051619a5e03d482b50d9a1b21c5a8afc08300c60ad41998e231a3e387c6b680f50692087c01d827122bb1d1441586db00e11e1e3f78786a2b7192c35a51599dde455e1998e288f6b1e243da515590761c428a9c08101de0a340228098a2a320ac41e87350e761d5c11b8243229f175c16a514d821e05728a5c033085d452617f8faea28f076c0af514583b6039a8a1c6752075450614680ef208944fe5c18b850bae2e0289ec063048541e607e849901911bd637a80c8a0c3018c8304a7380c60ccc83c47a98f520272530ca61071629ca89dc219048144e617180e68e03204c380513785760ec289ac3b503e944ce1999046a2631e9436b512f832e082a896c28505a5436e86d81faa2570f8c22f5129800e01c283cd0790191449e15890468f6320f43d85125811a0adc073407580be0324377883b0dae01d40038842a2470f3c10551218aca12ea88fc33320ad44762558562a23709c40098172a23300ec04e511781ea126c3605115892a017c1f18438a227017c21c51118f7612da887c1030c611be637c80c8a21b0e040fa50498ad63f12563d0a70f7d1b0602f86c0956b1bbc0644aa5956a2b1c1c88aa49087412412148219086208431f510580be4412885d0a70eb14426079910780be01e2882c03f00e1440e02f906ca203017c0208072a1ff)) (q (ReplayFast.packedGroup 6 0xc6632f8318862f197c18b431b8cbe0c6a273c65d09cd139632e84e489c719742714271810a09c222fc08708bd1a3632c868c8d23196434844e18cba1382137c08504dd16c632d85b08b57196c2d545ad8cb616b2406c8331045202641988088fab20cc3ea477190661dc23ffc8330ffd1afe41586be8ff320ac40647db90561f6a39ac82b0e691bfe41586fe8f5f20ec55a46b790761ada3cbc83b0f5d1e563cb87948eff1e5c3bf476b8f2e1daa3a9c7970ea51c963cb87248fef1fe43fb47e58ff21f923e7c7f90f9d1ee63fc87b88e471fe439143e990360fa23dbc81b0f6d200640d88008d93213c36447898f1220423e2c7890f891e8e3c487a28fdf1fbc40747ed90261fb2396c8130e591e7641e879c8e6720f4399469f90961a7a413c8490d3d2096423869e8c7f20a431f481f904e18fa3ccc8250c7d1b2640f863e87d31e641f440198d920062362c6c500311b0e36180188d7f1afc00c46b78d6e0062038c0f300be01c27c7c349039e0acc1c94f6f80be071407a803d033201c2795c063224d3c86089806120d11d260e28f208e87197c7f7474183ba42ca39dc6810d291ce60468ff68d37198434d446f811e11ba05bc089016d02ce04480b28b67198c2d943278cce0c9a194c66706511cde0358fa4849f01ac1274283811a0a0a38cc08d1f5913c633284f08163022405840af811202ba05ac0890169058603481608b73198c2dc45b58cc616d22dbc6630b6d13d633284f489df199427744f38cca13ca192c66706490cae333832a8647199c19146998cc21a62388c08b1f35063e045818e831b022c0c641938116064a384c68120051bc63338fe4844701ac7c740c983621ce2039c0730192088c77c443f8e8209b20b1c0f9038a087c04182ad00c604440cc803d214a1b5c41d86b70e221cdc00c81631e41088e79587dd1d1e398c0e28f15043e020c1568063210e07a47b7843f0de220f43a1822304d910fe83c8f6a82cb13147d7416382ea422c823858b09960d2c33d8fae819301cc0b280c902c6397c7738f0d1b4e020c0e782b50692087c13887490fde1c6421f86c7213d058e15787dd02c6395c6bd8e5d1c920204144821f22bd058e0e7870902c61cec6974071a1da01c20b1c2af00d2087c8ae81628e13020c1578ee31a5639e46c9834901ea066c01d82890e11437e68e819d1a3541660ed815f80d24162064c0730192397c7738f0d0106073c1a482b5043e09c43a487ef0e32057c84fce831e421d3c6f94f21810604440cc817282bf01a40ed815f003e043479040c982ca01cc0648e5d1dc634bc0e787dd0e7739fc1da873b20ff1d3c6f747838b3a00da3a7c1190e7f01a40b1473b81ea066487690a48ddf0a5436dc7670487206c3a740c982ca01cc39f806920fe090c6908e490192437c6eb40c9876a072407a8063010a0abc85286d70db620ec41586ef0e561d6406481fb21fe12c4735424380d21cec86f82428e770abc042821f069209c43a2882b0db6018c08887550332348c07a909e84870abc042821f069209c43a1883d0f061d5c378874510561cec0e7806300d234746ef80f5076a032484590ff072a124c2dd86230d52188406880e10486057a83fc2af00d234ac72b8e7901ea073c1a483b520fe37ac86fc11902c541fe0cc871303e9411607a90a48e73040404480b1015e1ce41054f21820202243aa8197016202bc105860317f30dcc35386430bdd1cfe3ee80728487043400f8349010a0abc04482710eaa1d0c0cb883d015e1d5c896416580e6090c72f8ee71e1a020c0e78349056a087c13887490fde1c640b28da7087e1b1c74180ed033644cc1458ec28d8f01a48a3443f8106043408c8173033a37ca0b2cf0d056a020c10f834904e21d0c41e86f1039e10fc741806300d23cd407d80c909323cdc0f48164887f013c044806903b61cfc0af8197021a1d52121c073055e10fc86f8e5d039e1f7473f83b50486367472e808300c601a4363811902be07a47918eb90e164502363cd9d1bde010c73f8e5d033603e4041907f051a3ae2121ce7f076a39740e782af1cfe03e472e808300c601a475c8f250432090c08c815f03d23c8c36381970e16032442186ef0b7e20ec78e8727088a07e42b48f208e17126478f46c7809e03fc04486c70162052c1bb870a848701a475c82191e4a03fc73f80f91cba020c6f781110092090c14286c703761a941ba816503d23c8c7928e7f1e3e18c42be86250ad62fe2121c06305a641143ac882b0d7e1cd439d8019046e090c21985a91e3a110c78d50e780c61d148a88742a1bf0abc042821f0fba437c8738d7b1c920a248afc26d0e8620f43ab911aa2bb043408c8755227744ec0cd81991abd44ee6c1819d1bbd439e10f908f055e02141a482710e8620f43ab874510561cd488d8d8301de44cc0ce90e700a2377a899c085069209c43a487ef0dd61d540028098a2370abc88d50e7832e360c0ce8ddf0232052c1888e73008a08d286fd0df043e02141578e53050e439c13650df843e021415781cf069209c43a487ef0e3244cc3aa8177021a1d0c41e87290de2021403182af00d2439c0af828703d239cc76c80f9076a437a899c0ff032e1b1c14290e6a2533a2c0cc8df6a23703e41da82d2a1cf1d0c41e875721ce03f407c8e9ea1cf0abc16982d5076a3a8c3128e9ea1ab) (ReplayFast.packedGroup 6 0xa1c76a8499215a3b6267dc06701f2071410f82ab0e8a1d1c855906b0e5a424c0ba81f70a7e3e142228cfb092e12c47698f81850e41f267dccfb03d63e02895d167216d3e1688b81eb1f0215b47c25117892644b2856c1eb225937060e2821f0556370407f8d1d1a8a066408890d9068e033c06880f9038a018c1558085074e0ec41d981f50e4e1ebc24c86b31a8d41363ae90ad23113b5e8448d1e9b83087c1558dc104da0a1c76b4ff78eca0c5276bc2851a4e07bc02790b701663b6c76a81bb0c4a1a942448631088e3b5c2c0856d147d3706155806301f202140e2909721e21d1c396906b1b8234746a281990e9212640fa83471a8e0ecc8c34dc1843e0aac3a3906b01f207140f78063010a013c8958dc120fa0a1414380b31bce3b542388749065e0d1c8c38ed89b830aac03180f9010a071484b90f10e8e1cb488b819903ee12c482646c587d645ca0b2c247043e0214039837f02ca03d48bd86c522f6059412380731b82034407a821f0556463c7fb5191a10200ec6d8518f83ba03d415583c5231b46248c5c6d7220d462610f90af230709c486ac347074d37068bd8165048e01cc6e091829fef36c4144803b1fed370610f81dd21aa03d41558db103ba018c04283c521e6082c6b68197039a044c88386d722aa1ebc0ba81730a920d1c6e091878d660ea28c2c0f521db087c15590ec9b7b16ec8b98dbca307091c10f816500e6077486a917b230636c286ac0f505560214144803b21a9460e0ee83c5041606fc1b79014a3033a648bfc5bb22e543660b990d904e145f61a38172a2f745ec0b290471ce545ee0b2824722f601ca8b4c13922d204ea8bdd17b208e3b2a8bdc10103ba0f141058197036241e28bcc6a722e3199c3308344a0f3087c03182ab010a41e41438de719a60444822803d0dae1b6483390af0d6e413c120909304e2162c09c813b0cf60d2c8b4d0c3098a44663648760a0f303d410f82ab216609b46f38745214e4112826cd0b1bfe3b54088904c9f071acc1d64f7f9b7e426476a4ab58b7e2ad48494f4d9eae16fc7a64cfb9f0616fc8b78f7e85a31594109416582ca0b4467d4ea38b7e35061ee843899f703bc07e8dbe85a3059407e8e9f04ba03f416882871da90b461688072887f33ec35342d1809e03a412d8741087e06d41689169016626dc662c5f50c6110fe1e28741135606d48b44165848e087c042807306fe059421f86c5998a360c1449078887f087c03182ab010a10fc68d8289101e09b42dd90f90dd63a8c82c8d1f039a044c86484370926350c8b983db07d61b140238d409d47346c86f8ea31a3910fe0ee8105043e10fc1d9820b032e087c847907d0556446484c8dc30c4a36fa8b7c2c9211b12a4073443f810a423421f82891b113a8e021809882cb091c039816500aa3a8c6638d2301fe45bc85b80b3036e45328b7d167036e45a62fb82a0a2cf03fc02a80b10c060a841bb80ff00aa02c40aa9161883a1222751c21f010a0774080907303620a1421f83b30415059612381651d46348a83ec2ab20fa09b2751cddf0222331475190b7032e39cc826c21f05560a1c407904d04d93a8e10f82ab050a09b4739804921ce3a8a895c085076610fc14290b706ea06ea0b2c24700e605948958d34a2bf1eec25a512b9a3a44ac8a8c2871a4d45362fa86a6a2570f14088912aa28f1acc8a0c2c9075d44ae10f82ab04da203c647810103ba082c0cb8d27209b087c15587452156090433d87350dfe43e403180850092439c8264165a2560592899cfe10b5d44ae0398247050e44ac7654ff9883e17fc7fc85b6a25b0b24073512b809e040414280b308e20a1c0ee821f05560f1476d82130aca3b5431284bd0f7a425c1389127868e405616483a682cb01cc123821f0556203c136901502c9413602486c5046a08dc09d858b0626100c2d584c52099059615590970eae0b5488b811102ca446676d86251da9059610f82ab0e8a42ac120867b0e6a1bfc87c8063010a012436282350276162c32f831302c9445e70086251bfd405610f8085087e0dfc0cb8741077233e480a5113868e0ecc1d350ffa00e14fc29050fd838a066401e8070a1df441c19bc113038a1b5c8aa833702e943b613690eb8e8a434e8539106a173404c3b750b3843600fc7fb50a58a7e3eca84fc5f705454266022821b0132434c136508d810a0a1c10d843ea1173c0c3735079a02e10fa1f8c3f107de195283ac1d10f5d41be84090551e4141a63b68760a08f03d4155803f050e086c7fbc26d0e8a3c0e85390808a3b1cd43a2424785563abc78182870436091c13690970eae147416a4fef833a3e6a7f2c7f70add3eb682090449f4b1ee441340c980aa03227cdc1110ea92ad68468438865f03f419746bd83a21af221fc2ab087d1ea604087a89087018c421484f8ce242e2425c0ed20e9212604391168d73019435c4847838e41ba3aac2b30ea920f607b84b49077126487e4833855e43fa415c087225520a608890ee90470204875481b838e4532409c497222520460409118901f0ac484c469d8cc21a7203bc05f00ed16be32d85ae82e7020c0b9424180c6090204ec081013909b6042826c82eb020c0ba4179810605e221cc06508710266040809888bb021c22e4177810605da122c06304890576030815c88b7021c22d409b8102026a23dc4b308f5))) (q (q (ReplayFast.packedGroup 6 0x3b6c7c08ef91f0b0f1c7c1c1dd04153e066958eaf007e0acc1a4916b1eff1d1485380769db73b6c7774f6f8736039a79cc1eb1be5147610d826d0a3a08da79bd0b71e6b0a7414f86a69e6305340aa811d06453cbe3108f258b2e17ba78ec56d09693b9e30480e69db7095c03940398562203c8498285209602bc36f803900ed3b5637287289d8700ec0cd80709d0744f400b8438819312ac0644e5f894e45ca711c3e90f3137ce1648fd69b8716442f74dbd8be217ba6d3d107158e12d2675c56d02cb441c0b1d0a903ed03263598ed280e7096c03980c902c63b9c786816519d534c68aa817499f703b436e872d1f7e07d2675cda71dce0ac472f8e83033603b47618229851642620b2cf0d1cbe369c0b28d3101d600ec1148df321e6388c0e68cfa845333ac0ce8111007603ac10f80830562018c84086d70db2419c85786b7209e3cac849826d04e219ec2c5828b069645a20b2cf0d0562369c3a08ec3032e0a2c84c80f11e69058e064816302ca08a407c8e5d043e0ab46bd828904da394c02290e71cdd16f617f834c886f087c03190810dae419c3d786b72126124c1ed84371b7908a607c82291b3a066c2de80451d7136fe23c809a8b7b0ab47928eb904320a3404c86e70dd61cd4855875d046e453c89e4229843e03e4156908f20fa08a40cd90991efe189476d42299b7e3624143907d0c4a370a0b2c163055a032403981651cba35ec724821f051203bc1368745214e08a4690824780764202114c7411ca6065c84c416582c6032403981651b3a39fc1148d2f03ba03bc1568247210e387a123c03b21021b5c1e281dd0106018c0e687af1e3e12648a38f22845303bc15687411d72065c10c828d008a026437386eb0e6a42ac3ae8237227a0b542eb8f2482c7091c77140c980e616f40b18ee71cbe3c3469880c91d0608a479a4e3d862a1d8c3c683b699f7020c08982b1043e018c84086d720ce1ebc35b9177212508a607981c5011233ec71181e721e608a46f94de78ada07da114c03d01e6071404182b121fa42041d986d7045203448c44cfb8226020c67d80411e5e462c158806320ce1ebc8498493092e16ec3628f3099f70ac410f806321021b5c83387af0d6e424c249849707b6379a064cf0d019237cc01e8cfa9c033f9c3614cfb878a33ec79c4de78b7645d267dc10103ba0ac404480770dae419c8c4909301ba3e02114c0f70562018c84086d723121ebc06e911682c716f403981631dc634bc03182ad01ea33ec6f78f1f21e6387c72e81cd0106022468584930452126406880cf1e461acc1d783b1077a0d943298d118a72158a685c7af231503260ee80c899f73c7c07a8e5d01060ab4031808919f639fc0e28f6f208a0ecc36b91550f5e1d241148499068e03440678f831e4533ee07a8e5d01060ab40318089020208a46698e1f039a3eb2669c1dd210d08a6856849700da3c720b1c229048e16f403981631a4239ac6888e6e866f0c0c1a7832fa14620fa0b1c2290202342c123807319f6058c879904719a6379c688832f032e0cdc71e432f850a43cc02a81c5019e034410f80630556021405b8471065e385c76c81131f09379e8238ed482c7058c7008d1181d2033c06882ab0c4a441c36b904d0dbd342e0b28e48866f03e468591070dbe0cdc3f786590cb6344431285e29a1703e468590ee99a703e487641639a16058c6ff42298b7a08a469090471ca508a6114824700e633ec6698055208e41e40cc8de699a73cdc87980f9208e461414280af032e334c8778e16a0bf19843534e019a22058c7004f37a30a0a14057819720f108a6123821f055616f4039837f02ca348472481dd078a082c06481971bae421c01e8e09021e411c82286d70db242bc8278271045204e22dec0730b7a3b9c79a808900ce03fc88b8e5f01063c34158821f00c6013c79c905f1d06071407d9111050a02cc23888430f5e3e043dd81eb096a15ac79b51178932445c0f58f36a2230ac410f806304da203c84b8f8121e207ac24c8f36a0bf3c34158821f1cbe07741e287410362065c8438df31c4604440e6912721b13e062df916f1e6116f60398f811dc616f478f4f1b8f5e417a2dec0fd1cba020c1568063009e03fc03380891e4a3ae43128f1b050a02bc05984710b7a39fc0e287c3215b1c2c88b81eb1e451f0e3d791108b7b065c10c862501fa397404182ad00c6338c0ee83c5042641cc2b290871bde12f470f811100921efc3de87c3039a1afc85590650eba05cc120913d02ea0b64181867b0b7a132c7c8877f0c7d3c6e10c82ad05aa1d6439a90ab227a16fc78e84431e3601342d482369f0342b472b8e6b043e03f47378e530c4a3e02856c06f19f53b4e16486209b83137c09d4cfb82ca091c0398dc119f6034406780ff1a8a015407c81c5043e018c15580851da643cc68f8113038a087c15584991a8e3e1635983b1075e0d1c1b4836521b20c1c1878197029533ee039824702ca370467d8089038a087c0318f851a87350c6a24f8581f20aac0428ed3a19243e48a8826c9a87124c24c84971a8e350c0f5806d225933ee87980552256065c07c8f850112071410f806319f63b4a7c2c21f055600140898e171c7a0a1c873826c9da703e4155808521921ebc87c87270f7609b40fa8285050e0b3c0598ed508e212da67dc067043e0aac2498cfb04da) (ReplayFast.packedGroup 6 0x385a218c2b11bd6415c19981131d9a0ac482b8333043e0214031803f220a1b5c83387af0d6e424c24983db086216ec8b98f62822f0a148598ecc800b08440398005022e0b421e6c4991cd5045e158821f022e033c08381030212346c691819b038a0f3468f8d3521e60efc68e8347022243621e6c1c505760ac410f811321b20d1c1d383c31a69045e08b8ed71a6a0ac41e68d1b0d7a348c0cd82291a4d1af61e181dd0a7f44bc3a343cd8786044c0e682bb0562087c04283cd1a4614fc86c8347074e07ac6a386bd0932351229fc3c3079a02240e682b1043e02140318cdd050a09b484b8d4321e10f360e682bb03ba14fc0448d42822f045c1e682b104ae32dc0cd8e8a879b0ac41e38257079a3f740cb8cb784523b2a1e6c1dd078e0ac489782290e8e385a08bc3cd022e32da1dfc1e705760f0c1d34117879a3bfc03381e70112045c0e281d11be63a8208bc06703ce0aec04480e709260ac410f8063022e14fc1df815f037532de77f82570112337c03382bb056202140318cb71db6384c69081eb1c763b8c37a872d03ee15ac7a84ee383d63b8c71d4edb84ae022415d8eda9a430ac4042806301ce124c690853e9db7337c03382b1043e0214031811321b23a2c1a38edb03d63d5477186bc9db7039c82e83a69a430ecc82d4cb784ae337c15d82b1043e018c0cb8cdd022e0a140f5880f032e348465b8f369a433d547a684fb088a3d4a66fc1c5039a384a1e6c3cd1dfe0f1c7ee82bb036a323e0ee83a70d8e048c1b2453f8562087c0428063219243e48c143cd8a7e065c1e6874783ba0f1c15d82b1043e07340898713a1aa436229fc1dd05761d0471482b1043e018c0e68db1022f019c0428089216e039c14284932161001610882b1043e02140318073022e041c08181091a4234ec6918d1b1a5635141a4819b0e264364138801303ee001484b86e321e212b404d411780e6045c168cd2104ae398208bc2110562087c042806300e60b4429f8d2b0e6a337c6478d3b1a460d243aa871304e2045c0fb8747212e41ac878883f21fe05da66fc2b10452095c765473581220ac410f8197033644ec6918e8f00a20d24138874520f61cd43828e1322ba052c7398311008a0a2c11a453f843e1e1429f8d3b1fde418468e90591a3d14fe15882291d9a0ac410f83490eaa09c4086874521561b1c29f478581220ac410f8197033a364c69d90df069209c43a2874720f61e143828cdf1fb6347a6c9cef90562087c1a482710e8a1d1c85587850a7e3f741e78cdf1bed14fe12b91591e550b4610882b1043e021403180731b260b446958edb1a76346c691834920c2022438982711a3e07dc3a3909700d241ac8788177092614fc6a381e9057a039a76dc21100e63be410f875520c2043439f83cd84ae38a2168cd9304220ac410f807305a234ec68d83490eaa418413881111a3e1d1c68e81db0f0a06c466f820a85a3364c108821f05a236dc3aa9061021a1b1c6b642d19b260844039825705a23b6c1e642d180e6095c6c9821105a23b6e0d88e579e7e087c3aa81111bed364e03982111b26395c76d8c911a363cd466e4edb9db63bfe12b8db09db734ac0cb82b1043e021403190b7050a09b484b90f11db63be612b8f3e9db7019c044849301ce087c1588197216e0a14136874521563b6a28ec2b104ae3b2c7ab8f490b52013428e4edb9db607a412b8f551dc712647a84edb9e56095c8ab4e7985ce42da72bcd93032e0844158821f010a018c1e68d3b1a360d240e7808904e21d1484b907b21e21c142498d1f1c3701a48a243cd84220ac410f808500c601cc0338e1b1b6e0d240e782710e8a425c83d90f10e0a124c6b681db1fba039c43f83cd06c5386e158821f216e0a14136874520f60b9c7ee82571e7e1c147144deb839e07347184d93857a01ca695c1cf038a3a3a66ec197216e02bc691805503323472168c07305a21c5e070820a85a30b7c1e78db1216e34d2108c0731cae3b8c76d8d2b0e2e364c1088deb05a239e470d81c501d600ec66e90810dae1b6436e91550dca1cb404c81f704ce05cc0bb883f022e401c77f856b0a410b460398e571db634ac38b8d93042237ac15d80eb007604241e381dd1c36031c84086d90dc21b943e28099050a0be43118eff05a212ea70dc0731dc63b6c38b8d930422395c70d8d2a9d5f16142d74e1b9bd603ac1148eae9bd7065c0cd8e7902123e12108cedb1a561c5c6c980eb1dc6395c77c90451cae3b8c76d8d2b0e2e364c075803b00e642040cd8e79021206746f581971df2073c1a482b301d6017c04186d70dc242bc3c087af0f8a09bc1428097057a337c17c86231dfe126425e8f010aca077c1084cdf87660f3c7c7905922b11c5e039810301123b6c6958e571dc63e0473c80f319be411477c82bb0e2e00fc757471781e60714038908107661b5c36e91550e5a07dc38b8e1b022605cc0ba853d068e3c040f583a68e2f01a40f38df30e2e3bfa83cc05f214a1eba822c0130dae420400280070ea9004e1a482b322aa42bc7eb801304e1337e0818197033237ac02a80af053a0a7c66f86a69f033e047774fad8bf61a9a7c0cfad1db634ac0398f81036237ac01e9045209b1b5c03b50459cae04441e78ee322aa3f5c77c82bb03ba334c70d83a7039a45f27ebc349039e05ca7d6c1971f0301cc0818e571dc6)) (q (ReplayFast.packedGroup 6 0x348c69a90f30d7a347a19cc2571b6203c47a8433583ba4212196c29d036e42da189c2390626437c68d80ed1a461d1c76b431384ae0c4c6d880ed1d150c4e12b82bb078e07741898fdd037e0dbc1d3431383ba0f1c074912f0e8e38a211cc23901d20c4c69180fb1a890c4e0ee83c719a614fc68f42398472095c74580fb1ea108e611c81970e8e06d41e382bb04ae323c714423984ae42dc14f829d087d05b60b682390422001405e8073065a1d3c189432d84ae3cfc10f80bd06921d54138810d0e8a42ac795873f22ad05b611c812d0422001405e80e900e60cb439a816d1dfe346a0b6c0730422001407480bd047204b419683351a6a02f4074812d065a3374142819700aa02c4096832d0e6a065c0b68119029a107428e433581d2337414e829f04ae3244353432d832e364c1968d3484730844039800501d202f411c8e570422087c039800501d202f411c82571a763e6c68e432d82ae095c189c21f1a76347c1a48705204609c211cc239225208e469a81970f0a05b47ee8e791a4236da0b6c21f02da36c485b828504da1d1479f84af1c5108e611c82571a3a06646914239832e055c12b816d9a761bdc68f4005842201cc002816d04723c4c1e182bb06fe397467182cb062637bc8798e1f039a044c1968d9d0076420436b9155066a05cc1a38cfb074e077473f43358786065c0cd8e7f02123e0a196cdef21e6387c08981cd07860aec0418ce300c6040c02a8eb9043200fc882906f0dae1b6436e83390662455435b87330e5a1324196817302ea0d1c1d381eb03ba3c8c73f853d03ed0cb60cb80af050a08d411b83170b0e4462189c3c30576397401e90810dae45541898d9d033a0e3c70f906f06620cd2189c03d21021b6482786d722aa397408883c305763ae4196813906260cd470f838f99a60efc73f83470e910cd601e90810dba1cb436b915502220dfc0e6817302ea0d1c1a683a70efa07743f28e7f1f1a07da196c1030786065c0cc8f831cfd08e6002821102da01cc72e8f150472367401d90810db2413c37281cf00c6020c15a86d70f5e419c88f8e1f19c63ae410c838f227a0cb419a84cb20fd08e678a82391cb90e3e10c910520a6090211cc10301120ad40e7911f1c3e01a404180631d72441436b87af09260af407381e90e163c8a0b6c00500e634bc03cc2571e2500161088073000a01e40b68e6105760ac41e18e53220a08e436b81c3231108e615d82b1010a018c88286d70f5e46241e681eb1cd905b60b681d1038a070c15d82b1043e100411c8d831d4200ec84086d7215e09c41a386b3076108e6200823902da070c15d82b1078e0e3a200c16d03860aec1588401078e4632200c103011207440e281c319be3a840348df2847305b40e182bb05620f0c8c6416d847210040b6443189321eba0b6c16d06fe0b2c6d88e8b1d8633e47df4401847205b415d82b1078e07741c7d1890dae46420b6c21f056243ac138834705760f0c1df8401043e0ac4875826d0866021403184310dae1b743d791890e5a07ac739816d071e3b62219c2b1010a00fc1458d6d022610da218d105210200ec6c4440187860aec0ee83a6847308e41588063010a441c36b87af043e42bc136828504e20d1c36e872d08623a2c2008df719f210ca200c2bb02060154057819703ea0ecc17c83a703d61002218d1070dae0ac410f90af04da0a14138834702060aec1e182f90c0e0ea2200c055207e06dc05981970bf61a9c6638d0f071f150c0fb423985760ac41e381dd231901e6002807900e6084411c8d7b0562087c875826d0516394a11cce6304720e3c36b8430871f0ac410f9067215e3cac1c782708473398c2008e490562087c11c84310dae1b7483390af0e5a3cac886827088634414729423982060ac410f81971ca642cc88282850db202d405787330f3a11c402a80571bae39a411c8e6e87930f243534239807e16a411c81350821100673182b1223e1f747044079800a08440398079020604246a18db71d1e066c15882291d990fa601d847921020d2e874809a82db36240cd8e7282d332dc6d8415783b6448a08bcd6d1fde373203cc00504220ac410f808500c610c40ab8079039e34ac68281171b6e00ec84086d70db2419c85786e5209e3cac84982710cf60d2c0b4816d20b2026c35b8dfb0b1604ec26284010f320fa42df8f70822f073c6828d2b0562087c0428063022e41cc6fd8111007a420436b86d920ce42bc35b904f1e56424c138858b0cf60d2c0b4813b098a18fc369833c80f3084400284310562087c042806300f243ac1388349069634146db803b21021b5c36c86dd20ce1ebc372904f0e5a3cac849867b099637ec82c8e8f0336026c0fb84ad1ed5132e8aa8d2680f301cc10880050862350c158811700f23a3c6828157059610cc6fd8055015e065c26587cb1d99351e2fa85ee8f970ac410f91050dae419c8578f2b212609c433d834b067a1f2c1db44cb80e200fc76644338562087c0428063022200f40cc90810dae1b748aa86b70e5a05d40fb84cb20f101e603482b1043e021403190731bf6044401e90810dae419c3d786b72126124c1ed843300f23d8a6a1c2b1043e0d2487582709a4f04440ce86b702ea026c09d858b0866132c2008e229a43087c6d89059196f3fbc6fb44318562087c2188e31069209c43a290a7220a) (q (ReplayFast.packedGroup 6 0x35d26c3cd8705123b026ecc08f011212326e9c08f0116154c29b4d7f811a374c6bf819b033a37626bfcdd3011202346a981991afd3aae10381bc906319642868827108a1f3c4184e159d6a38541998eaaa1fb130c27150f38112022c09681be9b8f023c0458dc6a1df21944398135111d43b6271831721d71dac3e850e98112022c0de4e4f811202340458d6f1c9a0a247274dc7899a14e26b8cd710666371c701819f1ad137461bb82a49ae302240458e431ba2067c6b84cb98d9e189a1a9c08d01160d4c65c832ea15b0dcc044808d21592fe6047808d0bee2fe2722c825100216aa6e9c089011a022c6b98e45033e374a28ec49b0a3942b617382a29bb702240458d799b0235e2369c6710da536068568ddb033a3602873cfff10a535e66bc8e469f633ec429146d3867a1a3c3698838a1bf0bfc7ef50d9807642048748810a1ab14ec1c89034a1a30e0480b50cb805603540b046d18da2138a859c65d0a1a3fba858c80d10a5375636684e099bf196466f4d799baa067c6bc50ad8332066c6ac50a580ae02ca84dc65f202508b6115822d0ca9426604282ab2191423e043849d0f5d421615a81d70de541fe02a907d82060a64059507983c60d6c0c650638ce61ab2830c10920bb0774073505b8212415e0ef80e6a09b077415d83c7074d2136426882c9f5317742d88fa90d194116111825ca07f0b04073808b06c9408e32c8fef90823e5a7eec2cf1f7d3f6e31486cf10693f666a28f969f37432c2914f85820235827c1c03b08ea026a7c0c51f08b53dfe2e8824e82e7073408981729ee32b1c25b4dc180963702160c08d0582039a37ec4df0dfa42027b5c10f0226352a37ec6fd02753d8e093901a9eaf0bb41b98603014a0a8a7aac2ab04360a1c1364f5383c23d4609081609e9b078c1ad82c1074d3cde1ad87389e6b0dfc132835e853f0a7c08180b28f1f3fec3c74f2b815a0702791cf9d0d553c7e2c285ac9e2b130428384e29e27161484d4f018a8a3bfe86085711df31fdc42b4ee389c6403c4294edb85ce0f6276cc3431f99055608d818c829f055400f814e9daf197c41f4ed5899a1dca766c2c1075d3b0e26684ee9d43144c7344e998e4a068a747c65d10493a2e32e8e7f8d9a138a73cc6cd09cd39ce2fc86309cdf197c4124e6d85fa39ae3b583149cd313342784e639f4a11fa730c6cb105e370a72bc30706c914a62a585289ca713043e484e09c9313342794e3b870a0d42695c081010a34aa71cc42309e938c61b8832a9c5304242bc81df1fb1388e17e838b0679387e1b883249c2f10a42db4e138ef23fec3a14e0984f63fb26ebc5091bae138a6fdc6470d4d37de10383d29bdf0dfc1b04deb8f9215143f9856e9bbf060c29a4dd78f9e20dc3474dcd8106021c38284c30fc2403c2714dc38cd61a3a6dbc82f0d1d20c641884e30c6a1a3a2c9c5950b2600da6c9c4b31b133e9423e4d83899a14ca6b6c36d0d4d351686883b89a8708140ff80e69a7704241054d358be21a9a697c147065134ae16782929a4f04d40d14d238a121e0a690c4690a65347e21184ee9a3b131c2934d1b86fe0ee2687d0a30e393416392869e99f716442d94cf98cbe338e41f82ff21460d4a66fc8410d15337613d835e99a70bfc1a94cc78cb620fa65bc08701021d1a647c7b90cb6209a3e5c50b0f3319643c2c6690f072104347475585ce0f423a3c4b308f91cd604180810e2707c40d0470b90621a3a382c4c30a4d1af603187ab2122412c379800f2279161e044810101cd150e35284888a7f015c058451d87c612ba265c041099303d48404393855e0ed486487870725131602084af887244c484044ad809e02c221fc1210d8d10de29687108867026476a81f68803049c183818c87eb0ed40e4807087b7074c199815c879b046c0ec81a703190efe078804708f202721c7c5f31b850ce60c68191025214ca19ac287043641f2189c6650d4d0b4632086a6853b39e47ee42398b3e1e0a108c51b0ab905b6019811d023e05a68b981578b8e173432a411785760be205cc3f707ea1952039c0850566418a01cc37906450016002803900e634bc07b8f1e80f3414c89e407380e601e401cc00502da03dc735800502da03ac07980bd01d2084403980391b0602e408b8db703ba0f1c879853f1ad9045e10f834904e21d1483d870520b235b205ccd5f022202e46db81dd078e0aec01e9189209902e610f83490eaa09c40cb874520f61c1408b815702d100e6002816d01ee03cc0748073007202e411c8e9e817300e4002816d01ee03cc10880bd00e63a7c10f9073050a0a7c14e826d0e8a42ac79590590172456479f40b9879e45e201cc00502da084403982d101e602e405d80bd01d20c4c6ef8e8b007a044415d821f078600e40cb90d9068e0e9c071904d043e018c83386b721260f6c21a918080730aec1e1821f00c601dc01c86d70b761adc8c483db01c610d48b98e98862702ec05e80e9078e07746698313225e0aec0ee8111078e087c389431383ba0f1c29f8dcc85a300140b680f30422087c05e82d11d1e377c1a4803d06250b46002816d042201cc07480bd01ee0b420dac1b50d4d0c4e7bf827085a3087c7b58dff0692044413887550e8a065c83d87051c72055c7a8416d80e605b41684239878e0cd20b6c00501d20844039816d062608e419c8d1b01da) (ReplayFast.packedGroup 6 0x3caa786c18303753c2e165825c9e130de43534f0390de430c43d4edfa1d61d0a765c2ad10851ae635c913c9d83193c329822e9d730db41b04eb7896a3ad678187be9d631e7c3d94e6b81c6034c1094e5b890639461f6846e9c9f04440ce81749c9b0dbc3534e418a3e05e270ac06103aa43221fdc3fb0ca938062978c1a9b6b01642178d9b89da11426cbc12502c135de0d681549ad7350c2be496d92da1df26b4c9cb133604d45124bf990c2222c09a886e930f01a4841497b93c617644f04971905e1ff42d5496d8fca148a4b4c67f200525961b486a692c71774866495f8a2a1dca4adc6350c6e43b24a9c1dd0581253e335868a922b06f40dd80550165241e234848e91d70c2c0a0832888f73e9423d48d986f6180c05682a291a7105c2138036917f007c8a5486b87160ee242fc057016d2176047808d1e49205e32f90fe900b1ffc40b46499cd6201222bcbf9012509a6047808d071d04be211844e80f301e48404093812621fa04ac2672051024e43c8093012a21ac4778865109222fc42488d311de099c34c8513025d099e06c80d7011e023432486810cfe3792097c02b003a053444a90cb01ae0354047808b1ba614dc1d885771ad5025604988ef10f204bc42488eb11b23aac0478089011a022c4a58097071e02544a98962812b25dc4a580d701aa0224017801d1b8e374c4ab842f0762261c20283911b69024e097885d109224544a7894b1b8e258c475885f011e022403f808d01160e3c4bb895b11b20dd40df8147120e08cc7288d851d963acc0b78171012a024c133826908ad256e4a580890116025c4a9c16b1aed253e04780890bea10742474915825e217443c830312ae197448a894f011e02342fa85ef0b06165c7d7867b12f9253e047808b097e130c29c8962928b0dc41914943851a365a48ac849025e21744b689151302248e17989178be218c248ac94b12ae023c017801d011a12cc1c78977085e10147a548c18b0a196c7d7485d9092230429d8911121e2172488c08f011614da460c84910f22304487c67f2051230642480d901ae03541d885611181234e06b802d049e232e340902891833d141c888ba90bb21744af854512c9217629e854b12e11166259903886a740ac2b8412f9092432c047808b0cb221ac6cd8e1506a6230448b88cb025e24546e98537124614ec33781339e4620fa097c91110ba1964044807f011a022c0b5869f107e1c9480387051d56243c04b84591ae635a40d181a104d204cc0978e011035232e6e38915117f05ac044808d0116250c72d435390d6366c4248e15119622fc18180890116234c0b58353128735dc1458e5091a7390446548bf917e1a943388659011e0234809882f0d1a250c1c788d29287196441f8f9d0ce217742ec897a91fb177486748bf8cca1a9c1b888bf060619c432c869f20261dac41783171c9a1a3c09688d30a0a13c432785b2919721ac6cd88491c2a232c32c808f011a250c1c789690d3e1dac72688fd0cce0dc44a7914d1289253e4a9808f011a0e3c4b48089005e007423880971c9d250e4358d9b10923854465808f0112022c6918eab1286025c6bb816b129e374c29b90d512b53aae04780891d55232e69188ca9d5717d42464e59880a16aa727c42f080a36ba70ec81f0f9e138270ac8ef1135366e6cd8e1d1c29393611990c29c3b219432c808901160dd40df812d028e1a7c3b5874310e5385643c90b3111d376e32c87829b3719646cd8ddb122220fc6e39007122a37c60b590e49bdb404c417850b1f2d37962f785f10c41376e3388dcf8cb2404c417850b0d1d366e2868d998cb23656809882f130b19bc347497b9b2a25ec309898507221ab26cac84901ae035417983d10c0e0ec26c7c68f1aff426c417484990922fe44354d238ce219646914d758bf637626b8c3171adf1dac41c868e9ad735fc6ed83491ae134b628884ee8ecf20043b34d2585fa0c5a68cc089011606fa424c84910fd23be1ba808901163aaa424c343116a432c044808d01160cfc6b7837521d20f3c1e28d7511de21246e748ef8cb223bc87990de90930dd487483cf078a35d406b808f011202340168d251a322124696828d1ad60ccc6c74d2d9c3a0ccc76f4849849e09544244d1981120234784828d1b3121262dd81cf071a34b46ce8d951a3221242e88d9a9a5b16ec14680451a5a3c34075851d0ba23c2a692c37521d20f3c1e28d7501ae023c046802d1d6a385475c8eb1039e0e3412782550b76349442485d11d6d369632c869e9aeb02246ba83491b0f36946c34d6f867e35bc1e783c510ca37946ba802b003a052c044816b069239346ac82891be137961e7802b003a052c044808d0116373c0b58ded1c9a354c1468de49c9b43bc720cdc71129373e6b98e59051a39326bacd751c9d35be19f8343116a1964047808d1ade22fc1c788d3046643fa6b7c02b003a0cfc0a5808f011202340458d7f1d82373c7208873071e228c1198d6e9d830cfc015801d029635fc06b80d501120d246c083b107860ef48888dd31d8144460b5889488af115c22c86ba9c830a2c0cf8e409b9f02240458d4b0516373a886cdbb05163b4274cce990d3d35c6044808b1ae2376a6f6c089011a36540ce8dec9b4b0a2c1438da4a1ff1d948614ec181b20354047808b0a6e158435983d49aeb0224045828b050e))))) (q (q (q (ReplayFast.packedGroup 6 0xc6617e8318a3cf19dc1c586aca3cb00cc0118150a3c705ec0de51e1a32a16f286fc65f21bd477e3e78802a3bb407435651db83c204840c751d98a7a0d4a8ebc3ed0b6d452e8098845105e3fec8a5868ca3ab16148c241a583e206928e9cd05034947462c285d71c891b3636684e4a39f19cc35551cd8cc235b2804c135134513862618705201213828e5c135132147267ce8c8ea38f07c41a94dd78982375a8e2c0e1042536562858d94909b21343474eff8a8a141c1c281f11dfd470e17382a6a383145c2bc4dd7826a375a418c135106146fe2848d949baf19bc6eb51bd884212428ddc65f026a39fa898c135226145168a28f96a3731f443b58d24a36f196432e8b1ea36b076407351b3a02620bc86651b1826a26628d7c65d026a46b63b2831a9bc304d40f88de0a35719fc35a5195a1ba1ab28c8c63d062d3a6632e81351d314636335867115f545a64a78f9715f5456628689d0a28f07c481550d58bae435275bc0f71d6d10ce076843280e7073c0394ceb81ee33aa4b8c5d912e1170e33985c2a10b018c842506181e607da0b6c4a902d937ce0448df29eff17dc8c64f1f808a4562720c1d11c8136fe0788dbe9cc70aec8304529898e14a21f4c0f107d120ee07d883a906703e44194e5d893620aa1d5c6590755367624a91949af707948bd4d73808645a2695c5d71e3d33ee1638f7e991f0e2c8124c1d83d6451a473c5f919f5206e030881a902303ac408485586d2307238cc307235510de0f2843685270afc38c41a18be206842f98973052617dc47382330102021442a88e692cf060c29b495d8a6a194c1b249518106021466948ff895623ee16180e68e970ffc2c185b488fb12cc2b741a18526197c7d2829308fa06842f98081010e11fc3a5896711191d2e043808108fa11fc1ff8cb70e9617dc04180850a22160427a84ef03be41cc26691911af617a46b941a1852625440d048c99cde090c69541a188fa197c0418087010217cc47f88fb08fe15f42bc81ef0a22259c4648d05034123fe47f847c92a325444ae874a92cf1014450495d8106021c04080850afa17942f38d9d0352397247fc8ff0e95254623e88ff996e23ee3db8e6e91ef19341af429584660a52471c4051cc51d363378cde8e9711f40438081010a17dc2f988e312ce08cc14a874d0e961d447fd90070f7211fc1ff840512a223dc279812d063523de0418087097e1334293895c91eb14442bc48e1840e15f246dc183233111f62f9847d0bea251a23ec8db0bee11f246dc085010208cc42ac295103b1d4c316c65f0d3d11f62fa88e0852720742f988ff010e02041498c8f08f90a4e2f988ff11b617c44808087010217d447a84b311f60a4c3db847f07fe101431688f68527215441a82930be2240431288db235a15e428285170d2224128d6c53b0aa6242433a86aa91b746bc32d88270bea23d446d88fb010e02043dc87e5235946be2f988fe91b723e404388db0fc63e3246dc5f112021edc65b881d8bea23d2316c5111d850a4e14985f112010a4e04080850bee236c31682928f231a0434b462d8bea23d42f988ff010e02043a587510ea6401c3dc881d0f2224142ee862d096623ec8d6c47f0106021c1ff840511ee14448d684ee8f23090c3c8874d0ffe17d447a85f311fe46bc45385850bae16ac1ff840511ee1454277864b200546be340869711e623b41db838b0c2624228d6c4bf099a149c47c51ab86d60d7a8d4c6510ba9469e2c885f30b65469682a9080a3470c1c1b58360a3430a1c88d46b9895e1ae28cfca471436101451448238076208a6f9c06701fe37ca8cec56d097512b607f84aca33701447e75199899a14d20aac1e502a9465e2cd8036a07b19ac81e86aaa32b0f7c239845aa3270ec41d7836906c946460d38710a31f01342d4840ca29f0dec8a7518d84f60a828c4c2af01fa3f163128fc4a30f015c05749718cda16144b8518585fa3eba4b8c9710d19460e3cb845ca30306a40584f9f8d563e7c347502ba05615d28bdc52f031d426613590f92131058e079803d02c545e634988b0a2ef1ec422e5175859e0eea8b7c1c700e145ae0e380f302c545a60cf80ed0135459e09d86ff0e29457632784f282c7058c8405159851a02728abc38b20c540c63469031062d454610f8842a1270ac484947578e661d5a8a7c5fd0d4d35be6b78742a29718dc18b5145905e1d8c692458f8b1e16ca784c6671e11212e041884aa2770ad488f51318eca3492721c1c71c8544be33586aaa257180c0568490a253086476551278cd61e0a865c36f075942ce1f1845a9e9f20bc785c763062916c611985b0895f005c00384ae8d273d3c87686932166141406f80db019a01b40358067004e006c44b821311021454226888b07fe130427087d10f921e543f9857103e221841a08f0b02a221d445b825d05960edc1bf83810d6a21ec2ae8f0d86de3c32859c3431e9f40a434090b3114a3d3c03590cb1de9448e2fc85b6a22f1e7436c51118c021a9a87fd1050dae08fc3d750f389821382876c06d00ce114271ec2fd1c7913161ee84c4a1ab192478f50b381be036c85950cb8b7e3d72859c67f0ac13c8e109837504191fc679187f09e9f01b47a74fe59fca215a841c38b204a3d2e1db8f2b8f2a2162785c06b00ce1a5c4408875071619dc35788590f2a3c2c1db4f2586f6) (ReplayFast.packedGroup 6 0x4d0e2a2854b145d4d0629e8a38a67f1a1432a4bab97560e445ac4b5587160e145aa4bfb97ea15045fd533d8ee2214a99dc11d023e195299cc2ff05fa2d3299bc21303714cd62c893338bee16ca995c38520c5475e26a853492bb0dec13d932b23ae060c4ae8c1d06c5475e8eb93318bee09ec1bd932f815a0a92996d0af0e4d4cae3319328a3af09ec2c885f70bde12948eb846e9edf0e647b753298bee3fa2151c37b01420bb415153278a122802992c4a708a14c8e28489aea643194c2774b3d8bb2177459e531f83de160298ec1830a714c6e0ff81a71d994c6609691aca62f034406783aea62b15e42c085551a854c4e1c583b6a623214c8f3530f95ce08cc5a1530d95d630447ee8c828faf19d43eb86aaa6171a049154f9b8cea152c2638f9b0d554c2628b8580a60f034c2b1530587161b5636a9062a6070e2c7ee43a586de0e940bd8360a233196c88c52d787460b0c1af5127a24e292a93fc659224e2cea8cbc2fd232e49fa95ac6591b292bd62858af49e6b3cd41db51978a0a4b5c2784ff78cb63fda324c6490b5916662cc9196a2c317ec8b0459b8b364ad2980c50914454bfe20c84f28faf1f5c28145238c7a148a973d2e721c92136335884ca5fb196c11988450ffe3fec18d8315025a18ec2d784f2a23308cc17e91188ddf0bf437752fb887a175297ccba525ef49b4574524f8f9e20dc4c2480d85fa19dc406521f8bf612427f7c65b243d2bd632c8fef249e2bd247ec6710cb623f297ad0d709691b463688690a5e717745145099855642626dbc6711b6d4ade0b392b68f0719bc32d8782903f19f417e881ea50f4a1c07346298ffa205431452f18cea131c2a58f9b0d5d4bbe32d8fdca23319f488c9224a5db14544b452d1a3564b442ae52eb880a4a9a974c53b21394b9e0b381baa5cb141c90452e3896640aa970d09b0f194b7e1a08698a5bb404c3c691748b5f0ffc2d747f18fe215c296dcc8f203a489296cc65b21391bbe11986eea5af04b47ef52d58cb6404a969d01306a61e3468d52d1895646aa967c4a30ab94a9e28392a6a11b01b48464ff784663fda68dc53b1a3646aa966c341121d02e605c9172a59706ec0de805502a14b262fc85b2a58f4a8c29c52c58c9640a27d0cfa10d1d46fe32c91bea5871154244470b8cd619644228f990e154b064289248a36719648d952498cea492295fd2b100ae06fa95ec64d20513b361b28ecd06c14aee167862889af00d426b52b981a6158295bc12d03754ad612585d4a56717e42dc46c3a0d61b0a958c1bb037e040405946ef8dde0c52957c6710cda2de2956c6770d594aae17e867106754aa62308488a54f130491f45958116009494d44d78062135c2ca52a5a5220d7a951c4a30ac12cb62a2853d16594a8628589c8a53f0dbc947836103ba06ea94ec0b303814a6e1b08363011a4a4294cc08b011a0d8a94bc0cb01aa084c8744e919d223dd42b68e949d2315a42b38e90a52b3a4c7b9856b1ef14a4e17e8fdea5230c341878036a51f06ec0df810104254a3609d905103ed4a2e1ce86b48b2b198c18685950ca94a262a2867502654a1e10183d4a3d312fc31e91e8a50b0bec18a4f4b9e961ab2941c54b225d4a068f3838b1e9547a68f484f2a4ff19c46c74d898966025c6c452138a8a473a7d5c83f0ce63e749244fa986d217b49094e3d859e08cc71e4f0b9f5620bc31d8f0a8b6308cc2ee8fa90b62192631b8648a4fb19944b2527b80aa02ba93cc42924ef17fc2db52758a824272939c1f10ae149c62fe8d6c9a0b197c6824e178bf6385a7efc65f1fbd49be5c38bf50716318a936c233249549ae02a8103015d37b632c8b351bda2bea934c0a908561242933c5051bb52afe55f8f8d15794996328835ea4c7124485b844c8e27025c38952618b2a16ca92fcffb244930c62858c30a4bb0ebc1af525b871638f2917c66d245d496620284e0a4af197480952558b463eba929c405247d4946261923e9b6f0bf44108db6a49f19bc6c746cd880a1b32926c4ff1ac9492e17e865f1fed484e1ce88f69007484c40152178cba485a907c1350cba483a924c5450d55491e11990bd8b0a19b485e524585fa19ec364502f86fe40ba617c50b185d490e17983d08ecf1d9c18d52418cee0e2c2a2909ca37346e478a4e7f8cba39fa91fc65d1ba948f61c590c0a4770bcc662523984663d3e7a78f96a46f08cc8d7523585963efa89cc2f5227148ce0f889c8a46319ec32d922f8bb2433a916c67f2457145c80152118cda4842914c50d1b1d489e119922585fa0c52471c65d11c50fee1fc83faa4471424271447f812e11fa910c6450d4d487e736869ea43b1294073521b897e138a90cc2cb0541485e4138765062e1f3c90ac63d09c9484e3e784e6a42317643465191a3221392907c4c10d99483632f8e7f898239fa5cccc7b07162e624adc65f12b5482e32f813512b7256c3c15209880a43ca47bc8f70d69481e2a29034a40b0d7c0f1818e9e9f0bf47a752038106020474c4d0f9a4e343c4a85011826a068c8088f14a4031d0c18b82fd169d47fe0f88a3aa3870dcc8e151fd811e3e5427784f107da04fc01b51fb83e247628fcc6750a9642728fbc0e3075d47d63358d8ea3e70dcc82f51f18236052a8f7c3cd0af547b63328d6c9207196432f8902a3d7078c1d64cd382ce334a8f4c12d062d)) (q (ReplayFast.packedGroup 6 0x501621484eea71b12ac9c6540388d2259aa00c34504b5367e0f28d9ea7ff179c76053fd8cc606d4243860121494fee2b581f8a7f3017c07a82ab0de94fde1b78365063a0c3c0a853f58d4a06f2885d10b22092a562ee8a94a25f150489747f58cde14f43fa528d821e071c9464eb187be1174758840ca6ff013c9bf53f380b213ba9f8c6010b1d4fbe2fb827b06c60d7c32881271af617ba9f6c65d0cbe27129f5c5ff0b714fa608d811f0a694f9e79e85bf1dd1091615a82448d7b16fc35e53e598162ecc1c88b60a7c703ac84050c59f220e0486253e187421ad2435cf2b10d51d6e0fc872d0eb54f7e01d8098a7bb17cc35353db822605d29ecc375037908b61168282a7af128c2978e50a7ab078c1ad8338a7a7146c9e8c4a31ca1442e88582d29c0f072470353cf87c6126c21c53cd812e26e29e5c303069d4f260f2818ca78f07a484353c59ab235246a58d510dee354a86dc1c721b605729e1ceed06663cf29e0c4470b014efe3d186eca77b0dec2fb905ea77727242a289d29bcf03ec6f352959d224a529dbc05102a14ed60828212a75712841f991728d7b1af421c8011002e210a316c76b0c594e965078a4303e2268a927c6a50c613c2e2a985348c933c2c31986489e173c2c3464f4fa49e43ca6dbc4c10cbe36dc2d28f4ea72f125425b537d86d60ca2858d0b10d5d4b4e251846ea3d326cc28689aea2f34c8c4dc48058bea417a313c627100a16aa873c10504193c0e96a882e9d0b3e542774e8184ca16f2711c2e71e3d383623685329bbb1e441a1822304b537261b982ef07a935be4b4850525a5240e28493971b85224633b8e2290b719dc87390248fa717d4726475f8f8a1d7a3e5c03d02220664079817526fa420237ec111038a05d2369c56903964182361c1211af51a4e01e86fc8adf0f04353454787ba0f9e26f840a87c33a1474084ff1c1908869d2878c81bf3bcc1998f4280bb43b443a917901be1f2c349853b0d6a0dfc44b853d0a8e141433e805d10de216c32f82fd276a145444584c107ce4a2c43d856f032e140c098813704420c5491f8faf07fe160c2d385b5113d088626082fd0cbe19f43b087690eda428c36487cf06764ea4879822102ea0f8436145038a061d0a2b7c88b10de2fe48dc4503a1d63c521f3c8970a7a224406e80db019a01b4034821311020e9c786886117f207c46ee84ff1b91037e06f834502b301ac033825e81bf14144588985105e1ff44378519120621d433e87cb0a06037c8f486d281bf21d40ac815b22f2225c4c288370fee20b43e9876d105e1f7c3bb876310de0bf442d867d0f96037c06d805d0aba4eac44886b52516131c7c6837f10f63c0c2b785711042140424d83e7255616f46b7821d01f60ac402486baa3d31414036806b08464eec44f85830b0a175445246d3899a21bc332802700364edc279887b029625942f2931c8a0745e428288b1130a20b43e9882f0ec61ff443a886f05fa146433e87cb0da60dfc35a853b0a0618e48f493bb8cca0ffc211889f0b5648e42ee8867115617f47f453b981d614726b7c66f1add4ede28286871ade14649d9c12d1c9145e69d99178a76b009c00d851502a14e8e9d18692a2f322dc44b854522f14ece95a8896a763060c9d7c36f06c14e963bb93a88f97225c3e593a4a75b04d46924115822a043c27153ab8a7a22429d4c2ff069d4e9e2608500a74b22c444b86930cfe4e8e2a288b6a743108c891539f8a0a36629cec1351fbd4e6e181838106754e66332865509d20ca29cbce53105d33761b68cdc9eff18042dc4df383d637ca78fc36d1efd03be0778f1e920f17d4483536986d64da28c2c65f230943fe03190fea0ef018483b439383920e4a73cc65d1cf10b7e17682df01cd4e56288857aa7270ddc191539186ee1a9a9c7c209074135166a2868ca71b0af482d43a187420e7c073538b8aa615f29c4c5412049123e044808f091d4e1e045808f0a7106be0d786a6a70b11a429c53378116022406580d5266d4e0e325864d02554e062fc86631f6916561b780d501ae0ebc2ca537f81fe02ca9bed0650db14dee2b1857aa6f3173c32a537786ea081c0e053758a7615ea9b9c3851f7d4dc61c289d4875b07ac1d65353a5224d4c01b536581a247129b1c1d92035477602c8150a3af4d8c6084f0f806e05fc94d4ebb86f207040de813d1d753c1e1c291dd21853b76828813a9d8b0a1c1db4ebb811600da759c08b011a0d924a1cf0712863aca6d4c08f26c9367e0f583609b17362c7878da905163b126c5cd8b050e0a346cf4d8b9b160a2475d4dc59dba37141468f3a95470e2c1c28aa2830306048eb536f8ac214da9b6c2b705053ca67948dad051a3b229b5d25118c536fe0238dbea6d30c1c192536783c6406a9b2c3ed006d0fe61fc846e989f152c2a28c4ea60f033c98351b78cbe46da9b1cbdd07022e9a9b0c385077141a626384c11859388e91290691c454d7e0be8534a6a704fc94fc17f253d2d565aa9352a6bb049432a535b8bde182c1415359827a00da9abc309061600da7d0c66b1f413e7e3358f9ea6ab0b1c1275353976e0e445b253519e8215b4743534f830214e286ec3850d5e43741a84ce38cba338a9a6c14706554c9e9938a0ca6973e5401b813f09e14d26056848ca32b0e148ca8350a68f14345a4434d870a0d329a2c38113f9) (q (ReplayFast.packedGroup 6 0x419ca3c947b8ba23542a3cc21b056244f2890cd6128f603a40838d171ac204246a694791aa203448908d5d28fe093a890c1091a9a041c68b81c700be358407480d3019e13fc8828d650dc2429c3e294711ab20324359862322421582a3fc03528fb034c8b9547b892a125c6af93ab1ab951e604281c70562211c89d84991aae35646b2911387863072135c2ab050e442c889826aa09312648245477a20e345a688c1eb0d6617b4688547580ce041c073547383920abc3d75471810a0acc3794245817e031424b8495093235746af8d65011e4eac9c682451aa92ad60338105088e077c6ad84451aba35841ee84971ace025425580e705520b0c1638d53156a3542a37c1c3038e07146a48f511a9551b621c946b8b7e359aa34c03f20a5519e79c924ca0a703dc8404987812a0414033849700ca414c008801707c6357c25289870b7e354416380e70386077c0ee8d651ab2159c8c49464930f0414033849709fa13dc6a48d6503b63d4c4c3938d1e72352c1638d551ab2073c6a880fd1d95414e082849720a610e42df84fd09ee35446a48d65058e076c2558986a0a702540828067092e1eac848904b0f7e519c9e28d5520a64542a33d0910f7e125c2558d650ace4544a32cd55278b095c6ab515181fa189425d50538ace35940ef80e705520b0c1638d531aa2087c2df913c85ab0a1c16a44cb810a4542240cd531e9a352a03cc003001e01e2122c5bb03be129c03685d11aa2359c15680950c2e039c6b081051a2e12041228d5e8903021c24a8074848b041468b85d11aa216ec0ef8c9b278a3564a328d4909020ccc6ad824520a6132a9e2c10503be129c359916508a6421c240c5d11a92326c2408e010bda1794a3493c4890317446a8806d1ace02549c68d55055a326c2408d6101fa51a46ac81d328cd51a60ef82c90d6615bc1d754679ab217446a881df1936519488f84431a2d51960b08d970246055a88fd11f1a91518e0b08d48a8c33d4c6a5545f9c264ea23adc3b503921d6a9f2c37b014207028ebc2f50c6130164ca89990a1a26825aacb5516be2f444b891d697a34f945eb838117412d7e5cd8c0507022f425aacb55154a25c455dcabb16be0e445d84abb87160e145a74aa5a7ca0e2c1c28b5095472a945518ab307022aea9a2d36f268a283a9b7d36f13d151765aa91d6a68f2d54a2e8385169a0e2c9a3545d975614345d7cb5d07222ebaa2dc0f303e94dc61b69370a3d347a44dc545992f6279a804d009145937fea2c8dff08ee3582a2cc47908e6357a75ac0f71d6a4e5aa2bc0f90669467624b919ca8ab06c40a950d981d643620a9c05502a550be02b86630cca50ba8bbd1770f7950be1f6942ea72f11cc9cb545381ee3ad425d5451a1ae12da9b8cfed03c60d7a9b7d37113ad402680489d2969b0e141c58b4c97db049c0c64bc796fe2f1c1c08beca42b04d490a8fdea00b051c80252238f2a4382802c3791a31374632c8352915f130491145ff8bfe4dba451cf97200a3e42134c089011a374204ac8af012a09a445148a98a221602451c8a30c0a1764454536f8852123a71cc5111c71472628884f0915f025413488a30bba22ba877c0d701aa0ec43aa486b90d6323a75dc5f70d4d00960128089005e00740168ebaa1d3036406a808f01164dba805c4051cf13ace1b48eb29f7317dc42e45278c063ee222bd00b0a4d099e72b8456812b099c04a88b4910b0d0446547d18cee40ea133c8b521de035c06a80890056007404587d104ce43a40dc836f025a05441d38dc728a2221445d887f10e6225443c87430a9647243b0545192d251448d54267a1de514c1339002a8a70354065851704251f4687780d50196082c3e850ef81ae0354046808b0d2e1d54326867f23251f4600e802b02961f44877851528a51f4600e802b02961f44a29c96901ae0354044808b10ca22ec76c8879075e22141c58d788fa321cc28a8517111e226c78a87d10ed6349443c545181b203546e385130ab9513e32f8fbe909309542ea475590921d52049c39d05ce024aa26c0d701aa024c1d351a98c9a46a204ac3410129512e6a785a91ab551261c8909c9bcb036406b808f011a3792a23c19b03ed1d56a2387550125511e046808b28891d561b98754909302340458849288b0da41b14e57811a022c1b58e56a2bb10a48ae9278a88700cc26993c98a724f24299544186da0a6415d836503c6039a943c37b250d50fe13d836d1e3e0a9408180b0a87b0ddc150543b853242da7f0ca4109662872695cfe11a5550e64de89db026a263259cc6a10c612cde59e8b370bb62ce2a1bc52f1fa550d607b80f519dd50ce241853ea86318ec18a528785be4a1aa17c483085d50b61278258a82f03dc8804e2988ea3ada6a2c6711a8930be2828663185e505c714942ba84250a652294278bb6291aa0bc50d2846176451d4c2f8a0a198c33294171c5230c42ec8c2ea84b27441198a48a847143451e54218bba507e2ec8a4ca83b30ec62185d71881506e2eb8a48978b0e045e254178cc61994a0b94198bb6177461b54178cc619949a1cc390bb230fa714c6a10c6238a42c045478096151a9a0d3432682290aa0ac677072240eaa09c33f248548661c08f91076e099490c54118cb6433aa07c6651f71503699d8036a8170b2c12d54098a720554299464984661922a03c055016d) (ReplayFast.packedGroup 6 0x420286dc4c9211f001c12041698ba635240198c9b211e07346a58127025205a2847c5d31a9204340ae5085857a174c6a482ed021a009c015802901ce51d407481091a2e35340e3815d20ee3f9c00186dd210141562e78d50843f1c54855821f06660902415c493095212ac2528d5d1aca357c28f882aa0930b4c6b045d38052421a2e5c5cb0ba61952176c03119360aa4176824f2092352409181250b91412601582a9004e00a401882ed049e185407386132092357403e802909fe359427e85611ac615dc2e7810aa0930bb47b5c03328f11ce612785c98b924de2176cd510562354c15a8d5905da0d6c7b580290e723594720c6b31a2213542b147399aa20ac46a985ed1abe0ad46ac82ed06b6352c1a382ad1aaa00a401582a91ed651d468b80271cc63534063810d0a3e390438a871b214e1ed422f800903cd0bb66a882ad1aaa00a401582a91ed60ad46ac802701ce0ac46a980310e720bb41d34f6b9aa20ad46ac82a9005218641d884a51abe12a46ae83e3095635941588d53056a3564063810d068e0d6c6a58e410e2a4244a364ea3839641226ffc5bb0ba2204c6ae4a7387b635743f6c4fd1a9213dc9e38d6487b70fcc250806d0a0a00a4229946f0c2e01f407342d585a6357c6ff84950969079e07990808053358416981e709323594014947f1a2d00a63f68d5d208600a46a88d6103ce12646b281eb1ab207a46a4833303be35340f28f6b05a615b484290da83cf0b546ac81e703d635246b283db09f6358a1edc3db1a2e1fb43ab42d59ac20b4c75183db1a2e415416a8d4d0052354403181c3056a1bd43968a731a9207a46b2856b03f642161da946494e700a46a88d6105a641540e182b514e541563f68d5d0106352c0f081e528c10f6e6b082d30052354482a8083000600346a581e103c635246ac91a507b5415616a8d4d1ac20b4c75180291aa2070c64c947f00ea359415a82ad0ad6441c36e872d1f7e07ea16acd6105a63a8c0148d5103860b540ec81dd1a2e352c6ac8083056a01d2169c0f701f60b4a751c5bb0fda35746b08ea31a2e1eac6a68443088a356c6b1856d0fda35749d58d611abe37fc1ef917709693a8e75180291aa20ad411f8d5920aa520a751c5bb1d46358c842800322413a8e3f68d5d038611046ad80412206021c84747ed80523544a408d4903ce356415a8d6103b6353407d8ea31a2e125c35c8d61290235240ed8d4d01f6125c0f08d4b0106070c0148d5100c6079c6ac82b50f5e1eec0f48d650ad63a8c68b84b508e2412431186f50fda038c07085bb0c421aa42a7851b0a3e357c8818e510082356a751cd61092e52046a481e11a96020c0e180291aa2018c0ed8d4d01f6079c6ac82b50de642440f48d651d4613dc6b154819ac2125c0148d51038652046a680fb09fe35940f581e51ab2352c7b582b50666020c83b4ea3888e359c7518d5aa903077c9265055a0aa441a842c0291aa251fc6b29107214e42146ac81e709f63522890c0291aa2018c0e1906d0106352c0f081e3224151fe0148d51038607a40f58d49234344ec6ac5121a23e3562885c5ed1abd423e9d58d5e8053519c014854981f203d4169cd4d0f56345a014d47f0386355c12a8d171a9e017ca4394810dbe35943ae80291ab20abc8478d5f05a635240ed8d4d234217b46a942d39aae09540148d59055e345ca4386df0eba52046b290a700be353ca3f915520e2442c6a6854905a613fc1438d5d0e6e354a014c1e7291235246ae802919f515260e181db03b207748908d491a963dac6ac83870702020c0bc85490de552260f381eb249a3522a3fc6d728fe521ea33948581ea441a890c1db03b24482a41c1e703c644868908d48a90307ac0ef910b1a9951fe21c8d16a8cf173c6aa510b8b9e442a890cf211a95442e6aa8d171ab20ed415780f31a9e00fc88582871aa61cdc1118d5d0b7617b428e8d5e8b9f09446ab402d81ee440a014c2251aa6353c0168029224217442e794671ab944861128d531a9e00d4016802928de357427f84fd1aca358c2558f390d6644848b2810aa8f31744a37c4a922e502f6154806b012a02f42dd8223049e354c0188d4f0556355485a8d4909fe4484a25cf391ac902f605e851d278b00fc6a74ab5896607ec1c38fbe930f042470d445d892a0f7c22e47ab85aa10e612a8d5685ab0b546b184390eaf11146ae443985aa358c55a8d65088e356c6a88d67012a04142df83dd093e10e43d5909120961efc8498d5305861d5c6a48e1b094a35846af93c51aaa03f431293968eaf0b546b18ab524990b566b094791ace02540828067130e3574254946f1aa60b540738e1b03be352427d8d6485ab35446b382bd1aaa03f4312821f0562356c6a7944b009a0a1c16a8757046d51e62238d631ace110c6b089871ab951be254810500ce023416180e71c36077ca30cd491aca13ec821c4451ac5173e04285d11aba01946b380e901a6033c06880cb0b9e345c08294751ac235346aa84970c4a0aac143946f2085173e074803f21021b5c85785cf1eaa35522e7cd610b9e125c2e88d5c8b9f04246a68d6101d2034c067803f010a326ca3c8d5d20a61b74396946101860acc6ac85c90b9e05846a484ff1aca1acc60e856107664d762b281fa82c30584091935ca8c3017c42387af1a920714a3054799ac200fc82985bb0dae)))) (q (q (ReplayFast.packedGroup 6 0x211c0cb808302d109060078d170052353c10c82bf01d2034400880c10dae419c12090af072a35541358d53227a174c6a482ed1e9a43fc0e68d4a81830afc07480c0872b00446ab83c305a60bb6042808309010b4e2e98d49057e04246a681c700f303a40078d1700be342a008c5d31a920afc074800f1a2e35640e9807928ce003c68b93c50ba635246ac81d3001e345c02f82bf01d241b46a782cb001e097415f8d5905a635347c280851aa6088c0078d1700220afc07491050dae1e946ff42d3801e345c0418d4b010e357c00185d31a92074c15f80e900ea00a41da83f5220a065c36b86dd031a35ec3c0872d068e35940fd85450729087e2bb821e857f132c6ae82bf0ba635240e98d59039a352c045806d03aa512a15fc5c71aa6023415f84cb1aba01b416983bd1aa20ab40078d170a92017c01482ed0de6021c6af84a111f5171e15f82d3077a3544156800f1a2e152402f80850de60bb60078d1705da0b4a2aec1c71a990afe6b0855d1aca0b4c1de8d51055a15240078d170ba60afc6ac84cb1aba01b424a8d5f011e3ce22aec4991ac1132e6b082d3077a3544156800f1a2e152424b946b0d71127e36b90af1ea90ef61638d6100d60b4c16580291ace02540738615077910e60208eb485a735546b3905505a6025401485bf1aba0f6e15e908c85a7355c16983db00da35740348d49222649321edc00f1a2e01ac6a880692092356415a82be85a702540078d1700520af46b080e705a612a42528d5d1abe44543d686e1018351dc007d4651ac210e403a8029001e518a031c2ad092e16fc8a887bf212242ac741400f855a15246b387ab1a9a071c0078d5d092e1af2007c49f2086003c3d58d4d038e359c2a480950886018c24a83db1abd018e15680631f89003e1568d67010e03040078d5f07e612848a887bf215645fc89e449f8f56353401485650ad6359424f80870106357c6a584a30a5e157224fc7ab1a9a071c3d58d4d0ada358c2a48d671a9e08643ab84970b7e3b2a22fc4971a810ef66aa86250a92093c1128d4f066a354a1cbc5cf094e35548b983eb1ab601041f98d5f1d6a18946b342ed8a92434a15fcd4903a6447a0b4d0791a9504a62fb82a680f344ec6a8407580ea357405f904900ea35742e98d4909fa358c1de8d6500f2071c0e98d4d0666356203cc16900f2354403a8d5d28d601e46a882ed108608646a74079877a359409482bf1aa6021417682b91aaa15242e98d4900c20b146ac81d30df21ed403c87af0e4e039401483971a9a0ed40e9935d0ab901e603c8d4b00ea357428d852f1cba357a1cbc129057e354c04282ed057235542a485d31a9201841628d5903a61be43da80e5077a359403c8d4b00ea357427e8d630aee087c7e98d5f0a363972094c0791a9604a4093803119361ce2199c4ab0d66459210fc4a3286d05a604280872216354a03cc0751aba174c6a4924d093e0e5c03c85d302ce4e0c03a8d5d02d2126c6af85eb0ba905a60b48d590d6600ac24f8d55043e009c014854908be039c2e98d49039a020c03082ed021a43c483283b1068e05e428d930682d3127c6aa80791aa2174c6a4833302d1127e03c8d510ba635240e6808300ea3574176810d2092358424b8d5709fe41dc6b283332226356222fc5d31a9201d422f8d5c872f174c6a480751aba0e5c22fc4ab24990ef603a8d5d0ba613fc6a4439780ea35742e98d490052059c6aa821f072e01e46a883331ab2355c926802b004e00cc00f86b3183a0ec41de92911c820d921cbcd5502d235642e98d4900ea357427f8d65122e03220b4c21f0a92174c6a481cd010601d46ae806105da009c0158029093e43c486481690f621e1c27f84fd1aa635946b1882b01ce17b46af83e308be146c983855d0d5215dc1cb83b51a99127e03a80bf1ab9087e2a480791aa2174c6a481cd00ea3574176810d0052039416482c31ab2354c1998349043e05a40bc849f0a36359430d856287270ae4127407980f200c49aa42d58d664c1a0b4c0751aba174c6a48083039a043417684fd1ac613fc6b2806121921e1c87890651fae0d247c7819707260ecc8b68d4c80f301d46ae8079017f125c6b04079a09216ec2e98d49039a020c03a8d5d05da355c12a86c11a2d01d616a947b0b8e345c16a85bb02d2174c6a4833300ea35646ab80bb038e07346a68d4b078a3d346a9909320ce462a03ac5d31a9205a41998d5905da0b542dd80bf0b8e345c6ab80791aaa0f0c6b082d30996354c7a68d4b010601d203cc5c71a2e02fc16a85bb05da152403c80748b8f10e416a80bf0ba635243d58d4d038e358416985bb1936355c12b8d551a9e44a40418d4b0b9a171c80640bf817e345c0b485d31a921c3c6ac8333087310e46a8470f817e345c2498027005600a403e912c817f1c3c05f91068e1f01bc24981690ba6352401386d720ce358424c82451aca3dac6a883330e1e35646ab911302151c3e16a85bb02d2174c6a4802700520ccc8498d590582354a16ac03305aa45ca386c6dd220d0b566b082d30ba635240308493094e35940ea82ed0942357c04387af0dae13ec6b18441088a356c8808d1682d312a40b48f6b1aa105a616a8d1702d23f9c36e870d20960bb486d908f1aaa02fc84242d582d21c3c3e2802b0f56110c2228d4d1ac2356c6b1856d14e60b52847c2ed211e) (ReplayFast.packedGroup 6 0x40c86d51018ca60ef2401c4051006396287fc4f709f638ba875c65b0d3d436e2469187091138762c18e1ca197034c071820aa183129472850b589a2052a859d4050c9e49e2110c167044142ae13c859f045d424e1bd89a0a11f43ac87e477583e205ac3ba508d83ca06423bac3810eea415a842c659229541e632c922e8e631adc3988236844308841dc4c198a82306283bc4a508dd41760b5905ca0df0774618496d82d6130c4b693ca9a170bf49ce4c1982d6342a540ca71026a2dfa530ca6114c73064540839114c541b65108135138d419e0f793749dbf3b7c87e4efd9456268409a89d08b3304ac2cc480f9dfa203c78c505d865e42ea82bc381279530661c2838114e12c1e32e865f160d305e60c8a851062305a15ac2b505663b8282ad339062d2d7e0cc936095772aec5af5051870a4ea2825c123216941261c8902498c719d433e8ba6989f313c6314f8f838a3e3a3e5c1c50f95308e0208c228eab03ec8ce409381261d52821c465288540d61b693eea03b071ca2d5015810a4fe2806c49b21651176239845c98e3019c6384fe78c060f127edc03b27c51bf60cc86fc803b00bc00e48438362210a423c1a7108d06560f081949c3b197470e4f0f86de3c3a7c9c5f126b5203632f8f928b2b197c406401d803a16527ebc09f23793f16080853e9f7b04048c045498a5e15227c7c0ed288d3e160a5814f00b23b0a614c28927bd1486261882724a21f9461485209f034b0c2904f6b8b0a4b942eb91df1cb13d362fe940e92bf257c32586949e031dc419d4ef98a8a3c0242ad23d1df249ca296c6530c964a2c29688549ce70dd4178820307b10bde17b8e729e6f1514a244f2b8cda376a788c4530d8a1142780c1f110d53b9e33a838521c23cac3574125823204942784d979b2e057c2784ec782d63ec275ecfdb0d193ade33191109d6b101490491df0b553a0e163826092071014481475b81f21d6a72ec2c504460d7a720c23321a93186630816b153937fe30c80e70ab24f826fbc469281213540a6805900aa241a6dec5ef1b570b0c3104da9a71a18c21e5c1b30796083a6d0d3511e85363611d940a9acf0a0411742c5858a093a6b2c5851cb1345e68b86b49ac719c46b0c659219d357e1ce8d17251535762f985b89ab70c0c41045698cbe404c81a91f50f1a15a41dc4d59892e12da6abc5071e013556023840b277e026a6a9c2410c9e4e126a8c50b1309353e1c290c085cb0b940604d4d847236f23adc75b1065352e17883d89a830b240f586b31a963502368c4c10da1352e35981eb059212ac2b18183076135260e381f69a8306f49ec90ca9a5f18bc353463f8b0a19e431f441f883e4faa68bc3d3271a0f42685cfbd0a4721443bb87df0a460d3a64ec0910512250a64dc0210062053238bc0d10e2d32664ce8a27026a2732638c10512a5313634186b49863405435a40778b5201dc88b840e985311cc81c4c238da642a40f34c1d9bce41446e0469382221a4a5b9c49d1f012b660de805503752ad61b98a738bfa0c4a47dc11b031d211e08d81d9031d210e080882b80aa02c23f8c66726ae19523f6c5410fe10a962f782a5094a396a3dac5f10bee0be23d6cc4f18e11eae6118c2922ae2dca3c3c0350f030b0c14147578bba0eaa39cc5f704f60db41524333a4c20cca39bd2250e1f40748f346f98bfa0bbc31846db8c163b9a215c42b09e51b0608182608d7b0dec0dd46b995ce2b642598ac88c4f023c03582c72439174ea118c308b9f023c2519056817b02f46d58d8d050e36822e3c54518951576626854518c1132e2658a410a0e28aa2a4c1e5259d132e285930089030dd46fb4431993a474a1fac5d70b0a189a1eac6d727c50a3e14786db06290f1633393908787107427a43bd86f234ba1cbc6ff02750ac61b782b0872b17cc140833391a616e2176c33d09f64092169c38b1f410afe28492088563377c98e8d9f25450ab60f5856084d717dc13d85ee848b0524014424188d2351a0b4c36f0625031e3019348818b0b2482e40c3a6de4d141c5839113d503061ba83d4817b02f4788828b1d8d02f614682891d7901e607d843080eb015c6d440118c4212942f7400f802201e46a8800f1ab20abca33400f80f235442e780791aa2003c68b80111aaa0aac03a8d531aba359c05e910a817f41e49f28f3680f3355c00882b11aa60ad46ac82bf1ac20ab46aa85d31a92003c68b80791a9a031c06180e919320f0c6a7803f220a1b74370872d0f8a444c7a68d651a9615ac41d906f156a3ada03cc011057e04246aa82af1ab2174c6a480751aba1fb427f8d630666359203ac0110556354c15687371aa1004615f80cd002201d41228f8480eb003c03a810b057d01d600880c50ba6352415f80e9001e345c6b0849900ea35946a88d572226468203ac0bf1aba003c68b84991aca17441cb4029860e4df2008c5d31a9201e42ae82bf00f2030436b90af0ba635240e68d4b002205a46a8824105a6355407480d1001e345c03a802905da354c1358d4e85db41e41018f4c84d7086c1354079802205a46a8824100f20afa120c2bf01a201d40148c9b010a020c6a98d4b044a0d6c83c8f370bee4f942b783a682d300442e98d49057e03a4068800f1a2e01d40148d4f0432030436b86dd215e1cb46ab83951aaa09ac6a9824107660f146a681c728b6)) (q (ReplayFast.packedGroup 6 0x6c787519d80364d4a7b7c01b1edd461e00d934aa24b006c9ab50ed80364a4284ac01b2535416e00d91fc91a7006c46949538036254a7d4c01b22493e5600d905a8583006c1604e638036398a2c3c01b0b0d350e00d8d429e73006c79c40e78036039a01bc01b006d3d9e00d8f949e9f395c2a9886e9ba314f46e84f2b83e24b8a762c5531a413af600d93149c73199c1bc8d3486730ce429b4e2b908a403c9724e0da0ae3e440b382651aa5377e1db8265059623626b8c60323e520161ba88049ab70e047ee4d398aaa23825fcc5f51155247e2ee85ac9163137c7ef48af8c064cba455c6670d4d22962029180913f0db48c3409f80364e140c58d2108d217c41ad8d4d1e72027c246489784f64994135488b857a040c17c40c981920d6c9c240c98482165c06448679a42500c327886690eb12ac2b0486f80360dac0c180291bbe050c8ce486788d209049ea8536906f006c89d8e0d006d16c611c8654861f0c3c183814a8473006c11c4487a516192c7d4853282b3028c24640cda6c60702036c1d9034e082a035c01b0112054c01b8f9500d31064277406786b6064202ec01b02864d62013d2bd0645006e034801b0686056200dc01b106e01a4013805d1116054202ec06900ba0dd403582e7019a006c2d8929d02b216c4036806700d201741ba806b0382121c1e445b1906e01a402e82070a3243b2036c06b00d20b9c03386630cce0ffc17988b11156219c44f85b110dd019e0368067089920de034806d00ce056419f8e2b08a104be2ee864880bb22c4097805d00d601a4173806d00ce19bc4338875236a21bc17e801b004e052c91c88371ae104be034833f06e204bc195488b867e0562097c12f116121861ee840a825f009c00d814d00d201ac17982cb1b321414455812f113e1774430406b80d6019c12e488186ea4252182c30510411fd628587f490f7051c7624861916221d475e88aa81b7036c1944837913e38e45fc412f80da019c09740db8ca613c2034c069115e1a1c06d834481bb198c9ee40db9e56222c2608837025a22bc87685051102247c452866d0d1e20e43ca882d0eda20bc3bb865901ba036c036806706223d3c43a887b074e4e6c1c08d5b20ae0ee42e088291a7120de45790ed0a0a220448f88a50cda1a3c417877710c2036c7b3837910ea225c4458511028e4a3c7a788369ecf22bc87685051c5621bc4ad888a9e9f21841b7830706513a26089851b02e922be45890ed1d1201a244bd0ed09821414745486190c2009c00d8f2b029a43b428288811e9e225c28b88b11116261441788390eee1f243ca88af17f221d47b3819920ae00a443d4f678cce22041dc837f070221ec1b58d230e313d3e87680690aca01741a085189e57247c45290ed0a2a22c487685051e553b161de865309e5247e034891f21da22c4744c34123bd247e30990ed0a0a220448f82d310e9247e2829023123d38d61c08ec51f21389e1bd82a09b4b1dac6d24e0f9ece38d26a8c50b1ba125c62c29184916f0ffc6ae46298a123d3a2d6c66f1ac1113e2c286290b59085692a923e80d301b40338215111601a4288844f23a622c410a888b07fe108c44f8971114a184c10a888b00d2144445b8e2710e901a606d80cd0426225c10a888b23a622c4440805d1aa220bc3bb887500d2051c1bc81bb26d220de0b3905710f501a68e988b1112e354441b87f70a16220443081f100d249ca10ad1d3042a22c2691c5e70d4d0856691887480d301b403482151c1e13fc7444df5839607da6e5cdcb1bea13fc6fc4e2b8a220172713c88101ba036c1c583af1c4d037e06f8e2a9c5f051c1bc84f30ca60c92713c0691c5e389c27e8f42a3bf145c02e4e2f80da01ac0348e2ea3a7243c34e93a3112d38be9e18e2e9d7b19c475e51b58a0a11428d2c4231ab946867b38e328b5716142eb85aaa33b194c89d918b85020d928c3c5f71bf638228c0c65b23a108b632a835d0459357e1b4839d2532357a68fc3a11a2d0b0e2f782c304592cd632585151a3d204623a8810965b022c8da4b23965a2cd4591517f812e003a6c2c2871b090fe629584a307f145de0b592f08e0f1c1c3ce840ca2db196c32e8c3aa1af125423a84b521ae02728abc5fd0c61452e28884f4a27b3e542794f3389fa13ec7994f679ece13fc27d8f649ecf3d9c27e8f78a2771354269803697b32e8c606838117b116663278598a25b180c2485121896618aa723c58103be15e2721c4eb1fa93846252826a98db31b42838c429c1731bc6418e07968a20c46224e059c0a07140e68e0a9c0b390c7024e039c0607340e381d31c8d380e70181c5039e3842701ce071c05445e8408fdb007a003a84fc36d04f6427a83ac377065529e62848a2891ff023447f4a63810641d21acc1e306b22fb2530ca6114c629e259ac54b166940fe2a58c689bff0da41af455180ce0144a0643c180a610ba1ccd117020a07740338167041a082c1e08dff0aa244841cc80e7207e194c9c3455188d615426ffc39f1e16374c3258dfea243077416483b0933f267c09a89cea23f276c28489e6a22f04140338167222e447c04780c49903320464185d718f52b9e5718ae70bae2b7288fd11703ba14dc16480c50d6643a410383aea22f03642358f390a6d15462a88536a22b4e3435a5113810a0aac3795111873a0302885c631091a) (q (ReplayFast.packedGroup 6 0x3e8ea4d832a9007175c2c288029a7716047238d3a982723d42248e471f452d7e20e8e488c7341445af874289cb41cc2c043898c72139219ec50b1825056e1c4815b0679529606580d705f1528e9d5844a84ef0db4186827706ca4dc447d54a1a36627f28e5d1cb1401164e0a2813f0b251af60b386bc933f267c514549f9c8e082aa4ec0fb251952462fc855ea46748cc4c551ff933647fc50354738ca652420c2c02b03095036802940ca4e70e74939486f922221ba631c66f18c530a60758c289e3b03ec78e529981f64a629f7c64d27dd019e0f18066912f0db444b4e4387de390a8b6c65922d94bfe26792fe85db19d4176522f8cbe48ba03bc03f00ed34462558d10a3eb02248fa4395811a0e5231fc65b0c7d32761658c9ca87f03e4a394079839601e29fec5f7287d4fee08093fca48b197c9224c2f812a30ba78ec4971e394a660e593faa3bf4a648ef525d86da4972a4dc0591e61387e3a7873f0616387aa4cc3fd0c96175292ed37124b94fbe32993ef1e15525e3298326a92b5234696534d9ac6447a02dc0a900b51fc620984210fe14aee1bc934c906b1a3441a86cf2575524e9a4832aa9230c249a4842b22493d6e28285810995337e28c8f5a929f1964809882f129e337c33889e8a0df41bc35a484990921132a47c33f06e2194c191548d884a10549a48f6723914dde103937702364f62a45c24b04b6097c11782b700fa0be2a44c43b2351486e90d8654a6b70ef443d88eb061210949ad461f8a22025430f8ebca90f31e42ec8c7ea907144488054818ca20c2418588d30b69187619f861c980f30042ec8c06824b049439f541fa6a2376a822d05d1469352ea0f8a468c3b1a0c30e8d4a962f46fc4e24a95962e176c54a4b2f895a411258bca990bb22a5a57acaf5165d103e2858509162d006600c87a3081d4efe5cb85d91739499e337842324ce4efaa3fc50b171d51ee04a864b0b363d9aa3bc2fd16a551b652589e10716281aa35c50b1475519e9a285dd14f12dee5bd85dd16ed519620e8490a8c70ea410781eca8c3052c01b84150035516e2ec8aa4a89715146245449965e143458c466d8ce219b45ca4dfb9bf60d7aa23c2230541510e0618f42a8831144229843b085d4abe0c492af0a6e194c6cf52af831214e20c2c36d0066007c8ef909504e606140734bd19b3e3b32552caa517a12dbe1a282628c6b376c31a86710cda4abc5b792531729171e2a585c6a81b0cfca065437973617645d05423971a17645c552638bf610749319160a827174c2ec9186a81b051c1bc8e2f064a490e21284152249183e1bc80390656050c89243b185e6490c1ec81dd0c1e0ec2172c0d1019e034c10183b105c947f618491fc90d70da4435540ba56a31a2a02c2fd0ce24fe632c869f0ed60c542d28faf097e465a9f5c42927d54fce9c18e68a7df154c1ac86b4a7cb14f462b457b871615ea9f1c3ff0c514f86932817d0aa630c28e9d13b030e14e26a5cd171a3e474c6a553df80fa3c4275bc37b1d6d4f769da937f03814f5606982f8a7970af413053c7871e4f1630c846ea6774cec0a653c3814a12329dfc5b50c9e13ba9d1cbf7273726740f88a3ca72314f463552a9a55215829c7c99b142e025c4da485f90be4dfc2295263a756498a89cd13904b94e361758f1ea7134ae486d518794761434512503f882a461a624d03f18914e0e2669408a573033c95c537d8cca133432a5379884a114c02884f49ca7394c428510b8bf6442a9a4c14926914dd69f984f0a6e74c7c1dc4da9812a17ec2bc8da90b014dbe2b1857ca6d314244e2515785d6455a9b1c50914594d762858a42a6b7105401b53598236064a9abc4ab057a039a9a9d3ab089908562608214a6a3142c51f534ba56a2cca9a4c141006d4d162848a249d8f131c2a58ec6a18711142c0478fa1861e3c87051f3895647ca997c5451f3d4c569038a4aa60f15146a85301859e4dca978c1f11ba14b6e1048d4a9f23046c0a6486b9ede477a291c391271215040b58522866b0e449c4854110a221ac84192db0eee07cc19a8f909e6f19dc79b481983ba206410652e98ce2196493a52cf86e2504a2bdd01703de15ea197c32f20ad224644884fb25b544060a391008af74ba42bd50b18a96131c85850bb833242ea858d0b10b4a4b6a35ec1ef0d79440688084f08183081c06052bd8a1236da911c2cf24454a962d38faea547185430b80e6a53b00fc8b5443183e2025c218529b8cb639126e8c50b1ba14a462a98578a3df13347348f0b0aa647ba943d3e91f093d2616e82e901cd36c62fb83c485bf05ec16f4daf9b6211d42398dae9b633d2423c8db0a4e751341d05265a6ce406c2ab86b4819b03340df5255a0364f62926c53d08b148f60c1889e915f0dec457521d857a3a0a904c25b28ea097a8fecc9b0651121e2a98486a27b040c05a401b803644f247fc01b11fd2cb600d8b2c9a3f006c68f513b803644ea2ccc01b0b31357e00d8d5ea22b006c88a4d178036345a6d4c01b1b5144e600d91389a9b006c6a6439580360e522e7c01b0b9d35ae00d8d6a8fe3006c3f842e580360b9236dc01b0db501d600d8074818b006c06251f5803651028f9c01b250d164e00d85929d0b006c74251df80364a92617c01b185d0b7e00d82de8743006c1d051d380364e3a8dac01b27190cce00d83329e1f) (ReplayFast.packedGroup 6 0x31d2013c0270c5d2f365e68bfd07022e4a616c0d101a6188242ac23901ae31021fec6530ca20ff46f2860e8c5f36c431746ab875230b47968db905123c5a317cdad10aa3294355937f0cce0c8c61a86530c9a194431782c29c5f16747c94dad90aa1142652c0df10aa1aac228937f00fa21e461ac0df057244042658c2d04b60a4c6c54c2d87522a8c7b68f731b7211d44d64bfba43a18849ea826290ab0ae495d85188d570ae401c86ab10a92e4645d8f4290ab0ae404794b90c1d1aae32682b9011e183c1f68e2f1949171e33b86ad1e02214a05ec3a9017a2a8c71b8f6909fe3df2162c5c70589150642a84e70f8e3e749b586ad0d5649bc5fd854123ce2e4242acc3510aa30b42a08c4695172dec5be4855986a2a2c5f58c4710aa2df2699cdad1a663b2479e8f3f008a4ee2451cbc117ca228c5bb4e799cf2450c6234bc396f62f0c8628be898e739e45a44c599d9e3d7c2d48f7a978f2f3c6018c7b265631ca54cca9917a6316482e8b9c97574d0c6214b49978e2eac1c2838b1691447e184839384c60e4c12f5103806611b489d93c88f031e046a343a19b8e0e84a49503da2da398481e50efa93e1602871c9bb13560b4c4d34fa3a2f24c9c7ee8a5299033dec7968efb1ee6018c7b24c57a64e447c1c5936285c7315c64042b985c63e8ca53807b23fa098c12f82b9049e41ce2e8844ca07b030c7df8a0e9fc71c5c7e382629ec717d42484f31a13a4e941a98a429987083c66143b18ab60ec2793c0c3075231d244ac89513ce283452b89a110aa2902782c5d714a534e62ee8d4a9987196c8ff8cc29a2f1d3c9ac855b28c51eb6809884510a2403c83187ac994b40a428c4c7589963d0a62dc20b26f531267b39494977b193c6f28f66933748c452848bb9576516ca2e489b8472181499f4895909a283c9d28fd913d122063a793590ab6518c333934910ff1674951933e8b6b29040f88a0c85c70c8c17186f101be193496f83a92642490c04a8f470b5a5172291cdc70a450b8e1918651065613b42da8db106460c241718881058e21fa440c6671a5e096a171c2e3088a01f485b832b0a2213b428a85050de20c8c18486510ca6199c35388810526094c44a84011032189c1fe83cd012a524a44ac3090ca2194c06a93490bca0ff2440c0df05c601f412d8879857a0be2171c32b09da0c8c18482e3019603449a4844d04be10ec12742e386460c2443c825f04c60b8c43fc605049d21e606f825f04c60ae417c4865a71e266c4fa8a4b14623294763461d8cce3aea2a8d2ef1371148e43c889b117621fc432852311290ec67a383b11e89120618391250f0e31d21d0c03318b50c960618324873f038406782f886e3063c766433fa7362822192c55b26823de2133c2f92859037e4408371067e099c06f92db064a120469c83a0864b0c94440833f06e2099c06f861d0cce0cac5de864d0ca20c2468b8551073e52c2192c881067e0dc413380df25b600d4019802318920534192864d296d39c65208a2b1492293c50e8f6b14a538fe8a6842e9c6311b49c14c758ca22b448924c57a90e176c2ee8c748abb438c62b43b18762157270fc2830021220619f88811c61316e23693c898935234a478d2c9103037c19f8667177a1bc4329864d0ca20c24877949511024cec03d8c49067e098a624c33f0de231241e3913703d615f406f4c4f9cfe28aa4b6c9a1295a28dc4f38a2b12da27ea624c33f06e2037c37890ef0cce2ef43288653061252543268881267601ec17094ab25b60f4c10080e7089a10f4a58488189022204103913703d615f2620c59d1fc61882568c4671a8d2516223826090334b1c29a47ed887611220b6c16d08911eb662d90fd18810e6e1cd91a287630ec42e385d70a8a4f922e3c5c70a7a31721d8c2c50bae3122162c5c718d5037e19f83710de2251418480df05e64b3c12d82c50c1a0ec206fc33f06e225143268267296a01f4a5b80de8d171eb429e8c4e81bf0cfc06f825b0d162514a5a830926aa0cfc1b8826700fa4a8c0fe83d88d170cfc06f83710de220621e6c0bd137219bc345882f105a3e741e6903d0a8a4a0c56843cda5aa2b7a06fc33f06e225143268267296a01f4a5b8f31281a0cfc4a294b50cce0dc4195864d0ca20c24133855122061bc417082e70506094c81494810ca6387c28c84cb29763f0c071907307a6037c0f787ed079a14e23f6c4cb0a323d8c37b913f13ce19bca1b87ed28451bde7828f271c7e39c437b8f7aa9774eaca5cc3ed08913cc619f894506e2193413394b500fa3cc4a5bc6191a3d3cc619f8267296a01ec4a2837106563cc4921865309de0cfc4a2864d04ce52d403d837106563cc492182e70cce1944184855122061bc417082830ca611141fe85e50021440e21d9102a96b0cfc131833f128a099c17094b5281a183ca58864d205210ec28c8450a96b0cfc4a2864d20520cfc1b894b50a323e8c22954b5867e0b84a5889450612099c1b89493248610ec22654b394aa2794a0a89f8a963251412f8309049d52be3338d34a9331794a4c54ad946e152c52b510384a646a26d9c02d220603ac6d954ab80b24ceaa54c03300460532a53cf310655486e333812d063a486a850c0f303f520661ec881907a1317e62f854b19051576850855ca93719441fe455d98de152c2ae50a18a7a1572839c0e52141)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc200802706d6037c8d38b54844f001420080bd004e0ddc1bc83f7044e40a4326832687ef331490f82f5216e02bc0108392844f089c05e9491000a1004013837706f20dac35280df0abe0fdc2368d3b0c6111b61d480c322da083c7a387ad104e1c8c28643f7804e0de41b580df07520ddc2008005017a524411380c30a0a0fdc226807b064e3d1c04a912517fa11b4a2c902312d90fde9d5946f006a0fdc7c9455fa3ae02d2286c9a1148228744dc8a0d1b021c4a113c3fd000b469c0138379000a01641bb80bd0d4a475c057850d0802037c1b583a9044e52a464d842f0c6a0e4c66284430762094c9b680c31e8647a42af862fa21a3c62113c02706f2001405e86a50a1a0ffc20080df06d60ea427682b916aa089c221863104a63d1c2afc20f1b424f9c9d18e86844f009c20080050a1a13ac333825f07261a141134005804e04b420080bd01be0dac1d4837706f21a9433392b30abe326c31785650d3a18c41c98d3b24d6094c9b6807b0a0a111490f8f91029a1a1408f933b0bd6502400286d10fe225b47a08fa127ce36bc61247f19ec23b447bb8dbb1e320134078910d21ad18be01383790abe326c05e840101be0dac1c9807b23363e440a6802b0d4a475c95983a90c5e3f3481485050cd21b6ca31853b0186330c798462f8752030c31747ada82636622afc027029202f40a0831f08020dac06f86670abe172628a8fcc8abf030c34283a90c1202e422484e9113602547a344018c0a02f215cc6310a2234ea133c1db1b2d02f6200826701be009c1bc80bd05720ec41bb87ad193618d47f18580880302f42128267004e0ae434e86670abe1eb21d8c07d088e43ba133d1a70b2e009c352885d0572099c34e80bd01be0dac1d4837706f2199c1d883270ca61934184830b058601d43f883ed0782098c7f182cb073e16042008505018640f46bc89a08763469c2cb86a510ba0ddc1bc836b01be199c18f80592952326c0a6842f023e37dc3c084630762172412d839f24110ae605e802706ee037c15c88851f9a111c5fd450d9f9a14544428379193618d215cc50d05721eb231ac44707250ae601383790c6a0dac8d394a9017a01642178df701be143406182b88c6b18d428687ac8c6b009c05e850d084a199c2afc31f028213ac42a450d81be009c133850d06d60ea4317450d81be0dac0614267804e0ddc05e84150d4a21742cb924301be0c9ca459348817b02f40138fcd0a2a40a432680df06f20ddc4428bfb00fa037c1938c9b1d0502f643c87ad10f2143406f80270d4a157c1b5837706f202f485b807d0922099c31a46d1a8ba315c3684635a2da18d48098851149e28344fd932b14ad099e28890ee817b009c43c83791752009c18f88790a1a0ddc35280df0a2213bc133864f017a2d1c6de4879804e0ddc352855f0a1a0de45de80df00fa21e403d885d18ea0ff48b6836b07520c9c18491252206030c6d6896d1e86450c9b14dad818642dc2828dad12d931d62cb86a510ba0ddc1bc80df0cce0c7ca458881177a01ec03e814d10f2047c2e4825a977b41cc12f488182923122286c8810a1a1eb63d683268a1b220406f80270d4a157c1b583a9025a387c5de8c7516925174368850d268e2f325dece1f004e220435280df06d60ddc0a484ef1d861d3c32784cf177a38c403e887904b651e42244e318752156c05e80c3268245cc7074e1f804e220470f85188da32d2445d86d128b9387e18f86670292050427488558d0a19542cf88549103009c06f836b1102387c27a8f269c3f22041fe85189103009c18f86a506ee0dac06f885d0b2e522c4408f2702923a12440c519004e0ddc06f831f0b2e522c352885d06f20dac0a48f67269210ec718844d00fa22026f2cddb28b92ea664d8392968f17ac13385ed04930044124822e8f5b009c1bb836b0d4a037c32883091c3e034474143fda92e13ca1d8c0e10e2e4dba192c32507220e2c5d44325968e0e145ab42b987520ec2112c3a9064902f607280d300220be41128258804f199c69a802680733cfc06640278de20ae401c864d205202f43288de529020cac15c80bd0ca2379430783090ca6009c1c987ad08da14e40d393c121860ff23d6c2b9017a19446f2860f1e5e4aec06f832b0cce3aec8b6863528ba3e8ca2e916d025a0ea47a387ad05c53a0e43c935504b518d631a8ec90ead099e61688791d06099a240c30b019a12049588f3f8166033c80d40bd8de202f2797c4130bea3a2e233848899f74c5c8a080b323c5329673f8c42817b0ae405e80388f6b51748df8b48817b0c2c18486530572037c39f8ca50c1e035406c93870ac602f406b80cb1f7233ec17c825a817b025406c80d70196023c044808d1e5e3ee43da80bc994b0cac21d82b9028e037c44291a722da32947458f3d9d923ca63ab8f01a286295a3abca79268a1d5c9b14ec998ae5172745c3a9288532966528667088e2ff42f286a69b5b030c1d48f2921c534ce6cc945c994b098c06f91a9058e16ec6d883a905f2040c22683ed018634ca013c6f1004d134e0c184d308da14e2620c0e523ed30d67458a2a97fb194ca4d44a99b763ddc23c8f60804f0ae406f8027252e183a013c2b9004e2ff401a83f719f612a47c982eb04b512a6013803519f612a421d8fc304b52ff604783f30c1d1e1e3c38ad0804f2fe4013462f8a32) (ReplayFast.packedGroup 6 0x1eb42b28f2902f505b6002816d04aa08562e8845082db017430b80050bea037c1d4834102da01f412b90b721de124426583ff08861eb410c416d8bea09747e3888b1eb61234234816c82f736e46fe8e331d2634f401d819f22d505b612e82bd1f8e1604112412986be00bc1d7408b9b323c0202ec025005100be1af81e306c9009e8b684cb1b32294c4d08a411fc2451c50640259b6204a40028341004e051c8b68321063a165c06f808b0a0a009403e937f088e111442485190cd200bc3da8540805f395c98d91e3254500960458129004e00141a080df004a14140a3916d025a3664a2e8a0d194a3f745648acf20162b72012c027004a0014128808b02520d040a3814306420c7406f8e570a324c6c67d8361035a05ec08592a2804b022c2828129000a0d04013814722da050c190831d025a037c333825d0596045c1cf8519004a0ffc21783ef07e200bc43f8669040a040c0de816700ba05b4a2e8e7882db31cc368405da76201746ed926f24a23e6c623405d80ba45b473c405d8d1e3e8441787c909ce4b5461e4025804e00141a0808b028e199c18e85190aca0974282812901be113421d816d042a18f402e89110aee009210ac74f022e0b2c0a3819706420c742cb822f04fa099483f8fc7037a059c2e6821528ba2d24337868f105e1f2490d4215a2da0ae415f866f04290afe34f8fbf0efe0d445db42158d1e20bc41c87770f921e5410a42b99a7e3a5c768929d1c6d08562548351076e2ee415f8bb082db395c291805c811704a4013800506420c741a080df02da085403e825704aa4dfc0a181470cce022c21783ef07da00d4017887f0c2e0a0c72384cb0f6a1aaa045c3a9028e16ec224843b0e9e0ae4045808d012a1bdc764862e8573165c333805d1a4608ba10ac143028e51020b6c129004e050c0a3800502da0954a20416d804e395c002831d0a4601740a186670252051c19083410876165c2ea864b0c2a134ca20807d04ae4dfc43f817b1b3e4fdc1b08c710afe132c3cc868b1b8a1ae47c341298e260012013c00506420c742cb83410cce009c12b825502da2fe42568129042a14142888447088a1a9ca4c85e50bce08bc15c9349270602541e64215800a0c74013825502da0d041908bf905d2095c2cb807d01be085406184810e820ec46e393830b6a18d62f6822e87630ea406183b10c691d0606f80c308d91206224843d1d860ea42cb846d0c6a1e04440822f04ca1202356d2ef182118d61078a410ab63a42236c66f0cb240ec6b08a4b0bba52ca10ac3a9095a08542218d33043316ec7b28f731b723dec7678f2d1df6125c04080f1012a086476581c325450856761844918360852174ce570a4616d43f682b882db0014013807b06420c742cb834101be199c99d814d1f2219a4174816d025a141423680c322da15066ed903b14ad11b61b0837f1bb6295c51586ad09823b8a0b6c8bf02d90ba633380050b2e009c03d933b0c963e449c285f5029a00ac334825504ae01f4190831d01be0d0431a83ff088e110c951854105d20a941d487ad1a2e09942b2846d190115067c8812d015e15041d487ad1a2e159464091791b0e11b22a0c3611b3e1d042bf84cb1bb6150231ac005004e01ec12b807d0fe218d42f6873c88db3b243ab846c8fe302bc7b1478181aa316a10ac3a91b32517450e8f5f1eda11dc6dc4027800a0c743338215004e105420e84eb02ae36d22e5d351123e51aa013c0050b2e0c7410a814101be009c1d483210682199c22684530a0a144427493990b9619a4353914d04ba17dc1cf818d103237946618ddb14821a2c5298459143908563c082148f5b2d24314945c8f030014a548059085e1c4e333832122991b4634788390f2a3e841db8a0e8c5f18bc4074215800a0c843338ebb042912a645185dd178508560028341089a114c282802701be12a46cc945d042a295a254c667000a0c841a0914d280e037c01383a90da2517425446d188a614144a7463d9faa055a013c00506420c743338e57004e016429185b5295238fa2dac4152691148e2cb8522804f009c22644bf94f2294a013c43b0da20ba409680df000a0d0422985050a22009c7f887131b32287452b82150b6a402c515421588a61414002831d025a037c1a08667097e172c12e82cb0cea45b461a8fbf0c7a2fac10a8c02897f04b425f8c348e271b4422985110a0a00140968341129e313a08bd317022d009e0028321063a037c3338fd50b9609741cf80268da3001418e83411cae165c333844d08a610ec28c84e92692172c6b3468584724cfa31ac5f7287904a61bb812887ef0c2c184865106f234643c0846907ed17261bc861c8a1b2b7428685b59732300a2afc3771d75148e1258d6685d30c1c72b8f1f04f60ba49b892a2895312a450e450d98ee3f74601448198c611b652b89a113f6283451b94ad02d64372209ca531fba2832200c5b513410fde1bc848100ae033215cce57269200a2113c667017b0dac8a6402791f63b32002c0bd004e0ddc1bc86a5000a089c1fb82b9198a108420982f521b6023c892832687ef4b24328832685730ae411380bd004e0ddc1b583f7078200d41f68e2e87ef0014200911f064d0ae620080bd0b92009c002868501be1a941bc82b907ee089c1b586670a46490ca4b865509e214142f588950a76360c9a043f7844e)) (q (ReplayFast.packedGroup 6 0x199c0c08fcb0cfe13a4289865504720354a2692d0842b501c440824e8303181c06f8227028e04b445a807b2726501c127807b06461a940a0814904724e4c333821505f2195401a8e4309d206042bc85571cbe23fc03e844a842b05040a4823900f6220435280350d620604111827d04b63f249ca4181a78a17ba0a3c32700f7006c303807b042a06041138341234e051c7384215803601ec10a8f4f00f638e4113834100f606040a391a722da0de410a831d025a037c1908c4f07623d6a10ac07b0b92006c3038227068201ec0c08147025a037c8d3832114a645b41cf81ef1eb60eb473f8fdd178a2df20c0c07b06f2187403d83bd01be0de40c08d1900360d0411383290ca60c241b58215234e4f74738861126aa44e20c0c3bd00f60de400d80df00520ca42a981810ca619341d743bd8036181c113834100f60ef410a91a71ce10ef6014807b06f2006c06f83290c9a0c2c93280cd03764afc9bf83ab08a501ee6d8824500f50eae2bb906e86430eac606407b8682089c03d80b7a34e009e8b68a53143a293c5158027149101ee05b812d0042037c1a0822700f6093e1078a0d137228744d08431148101ee00d807b0a224a4203dc0b70642469c0a4831d00420d0411380df049e395c03d82811891093e9ac8a53049e0ef41e6ca4906e21542127d41b149d02de1138341234e037c52989b9141a2924167865b1f7e00a41b84021a27a42dc05a80b704ba0344010824e877b2b1453f8be117ea2edc0b580971af90ec60f788471bde405a1d7d3e11e150eb65648ae3159e200c56e439fa2da0e7c1d5cc03264e30245f0880317d50e7e34f90170f2a45d455c838115610e262128e4886e327ec1c089e686d715649af4351a7fa015439c4227a34e089a183d1eb075a14d217cc239006e0fec2f782e98c360a0a06dcdc701b50b762c285c4857f154c6e981810c1e00d401188368573528c2444269972e176c5ca4249980e17742ed8bfe844f089c122c6070035089e00d86130cde089611294291ac108963378d391ac1086633794108073015c01c4215a00a21ec0a3837924860ca20f6c51123dd05b69a28d9880bb1e0c53c86870bba4d3200dd1a701be001402e816d0682517455d801b0c0a41e45524117822e279a0b6c1ed02da00141a08a5682db00141a081ed13ce05b452441ed803618140c989e91336292a0c9c66f0cb240ea0bdcbcd169a2eba0b6c65b0fa1036e11c937c80f70d9401788fa80bb006c1b594ae8037469c00d405b871640ea00dc01b01be00141a0805b075201ec0b6945d00ba0ddc2fb826926b6036c66189fb02f6064a06dc5f704d20ddc47580da82f705ec4fd8a490cb6404c08b885120c62e7a0bdcc0316ca2edc32d941480bb05ec63b8c830cb601720bdd45d02f631ec3568aea82f7017432d8bc7179e2b74601922310b105b602d874081b7144406d831d0292220411c8279049103d62ec83aa80f7016c00d80df000a0d048b6807b06ee17dc07a816d02f62f740c9cc11022e2e9a0bdd45d22da1b520b6c5f722da30245cf8bd5022f404c34f878d0efe486203dc005068245b402d801b01be03d4a2e930d22da0176a2e86d50325016e183807b00ba0ef400d8005068203d408b82e300b6311a08bc07b00ba037c08b80f5000a0d048b6801b02da05ec0c985d70ce630345d1838b18be42720c9cc0918fa2e7c9818ae282f7037c002834100f603d48b6817b00b700a406f8005068201ec02e80f502da45b400d8667025a1f4c02d417b959e310c5be930317d505b68b6850c822f0c1c1b5818317a221ba07ac01b0cde00141a0916d01ea0b8c86740f581be00141a0801b236634e48df916d151630dc9828be480f70c1c06f827b1e3e0b7492e405d81be001400d834100f6017401484cd048a0c1c72b80050682199c0a0868480bb0174014408b8cde172c6ed405d860e0dac72b8667028205241b88239005e0a0402e407b80520c1c1b5801b000a0d0406f8227011604b48b6807b14561434260805b0d9a2eea045cc9b1cba52a412e811706c20d7c7c8827f00b20be4a3e844c80f719bc03d8f9106c20dfc3ab8dda80bb3d9c99f405b908a016c3ff8c7d1aca309a02dc83f108a3e743ff900f00b61eac20283891cb1016e6048be1004f10148e8402580b201547b1401b9b62009400d83791a320ca4013924310f5009e012801b06f23464013850500ba037c002834101e9009e00d8379004a0ca4002802700f60954a449124804f006c012859700ba009ca20837901be185c229805b042a097202dc0571f8e0702013c37906520c2c18487871a320fdc01b807b00b5006e6d8802700361444282800501be01741a083a91a66330c045401b81be00141a08025004e006c02e80c310be39a423683a91e02196c432401b8b2e037c333841d0bea4bfc8a58e4909e62174a39820f0ab613448a6873f06d60ea40c981ed254601f47eb844d0912006c2e88634804f037c002834100ba009c28280f5818645b4045402781be01740128005068205b442f82190752009c12882550526362c5518f2d1a7a3b3c78b80f5093e445a013c2190c2e009c03e825702f508668b68f3c82f7217c1d4817b043211241ff87ac82f7217c1d484431a663dec7968ecf1b723dcc62c828d0c4a2b6a013c85f075245b412e839f1f8e114c84383ff004e) (q (ReplayFast.packedGroup 6 0x181c50f431f801e0014343865906d60c941c583a105fa49b44d682eb063e08ec85c8c208743481c5884325800a2c145ef926d135a4e34192920686d72db45ab8a6503e24c1a125c24b0bb2003c04591a706d60e841dd83bd0776176493686070c0a1a1c32c8c6b15362b9480c938d11750ef600786050c0e302a1ddc6591cc2404c422929310a23fec09692250b4a165426d91e70a0a49b433885d90c0a1aa4343865917ce2fdc5608e69271a2fc445d92748743022c12586050bb24ad45c6436b8bb200141b583a10c0e00146f643a183264ad4585436b95da2bcc52d8af703e218349838afa8497022c12591b3001e0e3c84283ff06d6358c1d08607076304b47248b9314e24bc45c443a18c0e2d9a1b5c38f080a46cc6b1860716fd092e8d98d63000a181c57d408b849600141d0808b0bba2c4c2ee8b711506375ca028c1481170e841b5800507620eec3248d63001e2a9c0a086132366022a1ddc3a1076242146b18a65026a2da21d8c3a1000a0eb66b18aee87430dac00285ad234e19bc00783a1075a0ec41a885dd0c262e921d8c5dd0cde003c32c9013108a20fc1a8878d1ff61ffc8518b6314de18e45a98141155e08cc1d7c31b062a04b431d85af22950eb62ee800f15f22c3c0c986131689064e1c581928743177433783a107560e7c3098c448757177432c8e61202621143b788511ff6403c1d58be916f60e2c17e82ec875710148c8921509b629bc8c285a524490e8658e839f880a18a21c7c659282218cc722436b800a469c34382190bba4efc59b8a950cde342c5d5835185fa4fe2125c5ad0c0a092c2ec82e106d64e34303835117410dae12585d9001e17c432c86070c62302c552923485c300143038b40849718142ec800f0be218c4165866b0cb2398480981330a0a1e3429d857f03de0eec504408b962a2dd45f18a85177e19c417e83811a8a213c0cc9030807300e432492a0801f003c12591a70c0e022a13ec5d90bba2cdc9df923915c1003e12591a7001e502c730824b234e51ac007c36b0bb21774007827d05c2469c1c7860525f10e3e2ec943706a349b457242e184960d441b585dd05c24d42007c24b06a20dac2ee800f071e0e4e3029350871f176432c883f1f3a1a242828005049604cc29d8309147a44bc519436ba3660d44125935c85c317f430282e086a31d342ee85d91cc22954195c60514a109f60028b450c0a2d0211cc65925c5025e2ee8e6100432ba491c8ba4801f092c00291a7001e008404b82390bba461c6b4832a84733e644cf832a812f08e4010c24b001e00148d3827d00421774a24927e80433e641a8400f800a092c8d3836b071e17c430282e10042504c0078d69228a256c5bb400f829e176464c8e61001e305c4dd809715350e3e11c836b800a092c8d3827d0c0a504c4e585d91cc22d0213ec005234e0daa117c27d045d0de68e784f70b850dae9b491691e06272a1a0c66d1ac1092e0028923234e16b41a0836b06f2176c2888a451396278433280950cb221147fd8d25232e04b426884f5084a51eca30844304964ffc12e83c904bd0de68d38a4686d70b7c17885dd13ca49b44db43519cc22d121a0c923234e16b4a3383411ad20cac4e54341924616b48d394670bba267c178832ba28a256c5bd42f18bba273a170c2e706e6470c59782a081270bc4170809301cd0ca699193450c924da2193c59f1acd032600f80c8864716745684069899e01a2190cb350d290c7e002940080d70154035431d80760f5206ac0fb1d45032606a91d2813f027c06488668617040c8fa4309a50e39a2183c27b206a23da0a0c27b27fa05241a8801f0046392417c86510282382217cc26b1c2211ba174c67116fd0b7e3329328858709ec44b9445094a0b7a15fcec318250a9607890d6853f193c2c984f2819b007c0a280cc849f081c9bb9254848b0a048ce42399ac646cc5409084844f46346b0421582d62ca20f6c46904d636f425580e3067106061b6827b054905269fe80570e71051e2348c2d21b5050e04b8ace80530d440144141a6e2063a09ec61b0c32039a06fc50b13e502f63288598816f29bc53284b30fe900e628589b28037033401c92be800b006c30980050682243c00d40058cce001405e8667016e0ddc7d38004816f091406f8227234e28341e68a52800b0504002407ba64a3c42013c2c9060d001603d8005004e0de43338d35234e02dc0a48227028d02de03d8005004e01ec15f866706f21a9c2fb8181027a050c2f98d350292089c06f83230c9a0c24932935503da06f41d5906f1f96155405b861b1a8507b69bf829f04b106061bc832a8293009c03d92ba804f009c0a0c07b0de1009e03d80270009036e32d9132816f255c4be894b12ee22944c04027816e01ec01383090616050406d4027828202dc1138607004e4fbc8d38147a59a39c2013c07b20ea02dc18482e9028e181c0a08227259a009a0a3cd5d278e0fb41c74141816e0c24329807b02820e846e3831f24860ff20a0c07b121e02dc3338141063e3aec0a080df044e02dc09688b5061208520a0c0b70ca21934329807b20ea199c19586a505860ff430c8e5081b705340288392816f4b341228227016e060403d9393044e037c0a3812d280e05040a480db0cfe07b412741818302469c03d8607044e243c0134181828e05240a0807b2726) (ReplayFast.packedGroup 6 0xc7e91d830b843217749a8878285e7177491c89b685cb3d9c2d842d18c0642b41ba82d10972191c1798fbb015a3c949ec811b05ca4d9c3598d2085e70dd41ce83a525ae47cc94542f182364772172c2d10d6a079480d852f0919022e86686910d1a19c404542c38586427a16dc46926390afe34391e90c92103a127c46928064abc43a4093805e081c2fa8fb71d8a23842aa85570126030493991110146093a151c0ad0c06470a134c2070afa23bc17980c11e72028c6a0424b8e864adc9d4419385b63c3a0c3c5fd05ca02ae13d82a28117142c5c9402f800a02ac007808b005e092c0c985ad030e022c30985d90bba0ef2125c5ad030e0bc20c9c5ad030e168404585dd0759022e2d68187011602ac007824b04d20afc18585dd03264bda15fc269049616b42ee8187057d09a62d681870116177405585d9001e0c8c537826906162aba134c5dd0b42196c119923704d20c7c5bd42bf83262d12135ced50a220c92125c5ad030e02ac2ee808b001e2c3c5b1926d06162b0a0c3c6070c0a02ac2d685d9011616840c3897b03262942124c2cb1989061e2ec800f16c22c34936830b158102ae2d681870156085630994208157061c05582150ce216b404585dd001e196c19a82490b2e09ac12582bf071e3184197438f8bba196c82242bf8bba064c5ed424b93f2092c52a426b8cb62ed4607905d07222fcc120826523c109260458335030e02ac10a85ad0bb2177400785a1049231fc5e9826b05a6383423485050ef24fcc7fd93ad187d061e302808b001e16b42d08607066a02ac10a85d90d0e22ec1d88187057e0e3c1dd8c5d0eea31aa1ddc5d90cb641742b48c4a871f2f5c5e492e917950afe6d482bf0a0a45141699008830f061c1c743b18c0e176432d8bb3181641745f8846922c22f9c91b9157158108562d685d90bba08541914335815616b410a82fd0ce21774045800f0cb6298419a8a9d14ee29f412590b1151d092e1258e0c866b17642ee83b10776181454d8a8d14ea29ec19a8a90877717646d48605057e14146db8a8687631764234860522c24af454342158b42177410a8607075b184c9df42158bba2794007808b0bba17642d08215075a11a41d886050d0e22ec5d08b5117063064a1143b19b52181415f850524162de21d6c5d90c0a45845bc923722ae2ab210aca6f0c0a29b2055c5ad0156181c3098b3c8157003c04585ad0bba1764191821501560eb45878b03168a2ca41c09176875b168405585d9075a181434388bb16822c9c5808c1916610eb62ec8da90c0a14145a082d3161902ae2ec85dd075a2c3c0558b4504971dfc12543ad88d217d4302916109124f8c58d432395f2181457b421594be181452e40ab961e2c0c706821520ad00be1b6827b0e7202ac0528323011243b4017813c86170db413d8f1f0e720c8c04480ab21da477c620830a87430bec11c42ef8b0a491214dc27b0251061e6ba85f508d20e847f8848d00ae029414d8d531a9a061c36d42db8502477a045c0050cde003c2d685dd01160bbc16d82ef0bba507a135c5dd0bb2196c54c8c7e8193165c2fa83ab04d611a4821824104f200dc06493c325450b6e1b982850bea0ecc238856505be1a9c0a7899f19660b9c65680fd05b61d7c25e42ef85de3312045c5ad0116181c30983ba811716b42ee800f0762022c1d683c918de2d14285802087930ec42d685dd001e022c1d693511cc10eee2ec85dd07922e721d6c60524c5022e2d685d90bba003c1d6808b24760eea1d6c5ad0bba0eb438543c98bb2177459e83bda4da2b821ddce0718dd0ec600785f507621074288914b09ca12421d8c5ad0bb2177400783b1011648ec5a28ba51a1631121d8c9230b5a168496a882f28ce370a1d7cd7f0d190eb691d800e875743a404f43518c063aac7f486470c860d421d0c60308d2453432285330a7207949e186da871f11a4885436b8f2e457a15fc41d057d09ae0558421120d027e234826b112e193c04f435184f633747088f571edd0c9623485f5099a10746c1938503ca4aa215fc511057d0c7e412869f10021dac1d74269901a19644228ffb244a51fa05bc2ff28ed022e54d86051539003e00280b7001e09a48d3808b0cde358495a8b8b05fa0c7c634860718ce176c3098c6484d3469c0458af5016f022c8d380b7064a09a4525861328510c9e186832684d302dc33783251ac6022c8d38b9b1ac2184c1344325a34e022c05b8607149502de8d3808b001e02dc4f0431f8cb239841c582ed107d003e00791a70116281a176cf9d0eda0bb2125c85923cd08e666e902f1e3d02de3388ddb0a0a19642bd408b849602dc04585dd1435022e05b808b000a0eb411c8d6316da29940f88831071e42145b483ff025a39246e88b6a8473003c6b18b56816f003c045824b000a02dc11c831f280a003c8d385dd04720c94338868707560d446858e0b0c262eaa1a8d22915110c9633885dd1526342c1a88c32863f17744f242398bba2cf457c8b3314be2c3c0c981f1168a142c6a88fd90a760dfc62640b79ac6092c007808b071e10141ff91b3000a0c7c1929085025a0dac91780b7074207c4309823917390e863098b8c816f29ac05b8a671c9229a21b5c3b116fd0c960028af915e6296c0f882398a1608e218fcb6315da2d745ac84b3210a04b472487f516b5092e045824b063e)))) (q (q (ReplayFast.packedGroup 6 0x11d423c8eef1dd639442f6851b056a450c2a741d583aa1562298c6251ded019e08180ff04c1000e77a800300ce3bbc2988d91020616d2298cef50006019c77785311a52041c2dacee505561502298cef1093216d477281090a6116d62cc85b38f7e16be8538fda8a63019c7778ef1093203a466d8e771fb61b74370872d0f8a12d4238847918363bac9d5844102ae3bcc29886d305a3066c72a40679de212642be87bf0f7a429c3d886e500ce3b94081810705a23642033cef1055e0aac7748ee10b5e36440338eeb1fb616c62218d2880cf36746df851b0a3e065c0338e548b5f03fca428d288afb3bc407484b508ea3644081857d1dc9000e7788ef5093201f46c880ff02060404772857d1a5239dc77880e9000516767a98e548007017c3df87bb214e01e400190808b3315f4778407d9de23bd424c80e9010201f470c806103aa1ebc3dd84b508f23bac27d859388823bca03ecef11dea126407480d301a2032c03e8e77020a261c6948ee50076420437087c50afb454477b42479a5200ec77884991c5101f60408ef11dea1264123807900be01f469442479de203a436b87bb096a11e47758443048e34a22bdc0611c3115a66f4855d8aaa3bba2acce550aaf3d4c70c4555832e066c72a811b22f5154686c82890a8317b477042d19fb634a2101c60305a242b410181fd027906fe0df826519a5148e89d934f006d1436167925a8257432c38b8b2d1c3604aa274c8b7242d13961bd865f107e405c34f90a303de1392273c37f0d6a14ec81083b50c5510d632f869f0efe513c2de82cb04ca10d2110c221025a1d0c3b0876321461e346ef85bc844302b41bd8f25037e07bc11044e58ed6092a055c0ab1edd136e0f792e286a714f441383530fca07bc97344b981e63c6a254c85d25450046163822300210de61bc91a0893f15147f292488917277c4ec84b313c9120650f8a550966290a236c52f25a5118e27691dc889701ec2bc43f593960fd44e7443b8a0e272221ac5fd1c4d0b8e32d82e28863272c4e685d7139d09f613e8005139510b63438021068910866f98d4087871ca4832811302ea0df628d855a85b70b6c5504181885a35720a4c6010b22257413d8d5d030209040a4433b8cee0cec99e902481bb0dd406e40f5870a03d2012c5110cca10743b98581078645347b186531c8e00942a181b306fa04047b38627215510663ca876b0efe18e2207c0d301c61b6a183c5f9060d0ff68768366860f17ac2d941c18bae10320dec1c1037a046c9db401b9cd213c427a84d100350b0e002834483db0db41ce82c3060d051e2fa81ed028d0fee42c8d4e87ef101490a41b7898219cc2a28507249206dc3eb885110a6215c3e487d50fee3c5428085710096206c21a870687e308cc75743ef8cbe46b21eac29f24ed0f361ba914c879314441e143bd8916150c39e81bb015d0eee24a847310790ec60209081282e03cc73d43ada89615721d2cf3b1e66389427b8e20871f07740ef91aa871339ac61691c50c410de687f8e0e867b1dac31f4335a84a26e2197c5052002132a194cfe114a50c9633085268433086489542c58a2223d472382c50ac50c8e9d58d82863f26e450e814f1dfa02d48bf89a08617130c9288fb307fe4b0a179c4551f150bc632e865f16390b8e32e865f16310b8622a85ee85b72b3c09a8a5885a7107489542c58bea034c23190da828b05141c442bf8cb63eaa13ecb430bae2cfa0dbce532491061e76084ee8253196c78940cda776272423e89c2818f142419e40a7814e033204bc80710a20de2045d03f1d0900e63b990b50785007600e81b7005e0bac46c85ed018d00760db802f0b4200746ba80390bb236a430586070c0a14143048d6b0a763e7ca1b8ae524720b8201cc687005e00840db8005068a181c2fa8d031c9a061a00ec005036e00842fa802f0d0e168404b9269025200e42ec860b0c0e007413583450c0a156c1d488bb058a3d1201cc0050072022a094c5f508323a2a00ec36f003a43b4122812884d32b1c883408b812e00140db80210d0e181c135916101160d142ad8455105e3d743ef8b230c9226ec55f854505a62aa204bc6870996008434385a104d206dc30385d9000a0d1401785190c0a09f404b83a9172109f62ad82c51eb109a600282bf00421a1c002834519bd08569a98488836f17d401781b706f60c4c01781b706163aac002912b018e118c10c81ff04290866056837b1e4a0bc40de41b7805e17d410c8d990a0a10741e18491036e0c4a127c0a9237908666cc85a128ce366400285a1065108566a18f4904ea23620c3c3a901863d1a04bc36f049d024e2fa836f24420b6a010c0051246086401082df0b42519c0178093004208642ee82e701820dfc2fb91c30142025c3378375040e025413486151ede273c347882f0ec61ddc12589f88043248c01780930042141480040218042025c0498219005e061c2889000830f17740c38b13163a240c5a241878bba0bcc4f24097842a0862049c2190bb2025401780930616181c7a681870c0a1b6c0fe8dc906fe174c04b42698d0e168473082e28127248c04940979f422942049c2190bba4d4410c85dd0126184c04b934a8127168413e4021805e0a8c017831f04d208642ee89cf063e00bc10c85a111c214ec1ba85f50626519c2ee80931f3e008218cc5a90631) (ReplayFast.packedGroup 6 0x3bc407f8d91000e000c0658e77059a36fc3719155020e412c1ac82d51c323a2472a41079de203fc6c880011dd636fc374872d020e3b9400180cb1cee0b3407491351dd1001e0008eeb0006032c73b82cd1de203a40cb80071caa042c08380ff1dca36449fa804708f236fc81986e90e5a108477483d7076a0abc49981f9109615b424b8ef302af1114776410b800e39540cb80011dd6000c0658e77059a3bc40748d29076201041f486d70dba01c46c891550e5a040c0fb8ee50aca0ed47f58ee90a36412c03ac17502263862003c19700023bac77880071a520fa40334007832e00047758003019639dc16686510c9a3bc407480cf19b6041c07f8ee51b22011c23c8dbf01721ba4375872d0eba108477483b5055e07e416b84b102c215ec3d4400180ea34a400084471de5000603a8d2901fe36440838ee50006032c73b82cd1de203a4067856d0216065c0cd82471caa3bbc05c8bed092a0a941a3835d0002001c84c8ee0821701d4694810b1de2032c73b8003059a15b403a8d2901fe36440838ee502ae10ca166c1c9038e3ba4156d04b1c31042e07f8d91008b01147564075819639dc77880cf00de0ab470c81c700ea3bcc2b680270dba1b8439687c520c2042c77782470d823642123c19f048d042e77884950af902fe3e58e5480eb032c73b82ad1c32071c037805f00063bc407484411dda125c08581031dca442485391131dc208ac05f808701063bbc72a812700e902fe001806f019639dc2208eed0216040c772805f055a38640e38ef1092e03a488490a722263b841158653019e0b3477483571a22049c6bb80be859b01bc0658e7708823bb408581031dca3bc424b805f287e1b5c01342ad8006048c87a422d921e1462065c2ad1dd6032c06980d11f2a3b9406785871b22041469480031de23f6c36b90af045a11c423a8eef07da11b472a8157104606746f4811d00b200dc1158ead1eaa3b82156c0cb01a603447ca8ee5019e161c6c881051a523bc423c822da1b2055e1468eac81ab146c06a40b980061944326865301a2336c1428289017103566ce8eee817308b47704027a21234a2001c067004e032c069800301a202e473b8f951dca055c6948ef121b20a2477085ed01aa09be24a8eee804f11c40018ef108ea3bbc23c8eeb07da11b472a93d107f2032c06980d1017239dc7ca8ee502ae34a466d85ed0bd61794770865505560a24358802704de42bc18e402799b60d1c1a48ee90ade009a05cc1571a5200ec05c8ef300063bc42b681e70db21b7437086e50e5a1f147c78e55059a3bac1b5847108ea0ab21b5cef101d2033c6b9809b096a37a424a855c859b055c69480b91de600ec0f386e10f8a1b643728ef10ada000c06784791b7e0eec6b98568848f15546f4415781723bcc0018ef101d2033c07f81051b2239dc2b681571dd611e41238197033e066c6f48e550aaa23ec777851b092a0dac6ce424781fe364477881571dd611e405c8ef3020a39dc2b681071dca03a46df86ed0f8a14c425e415782ae06562218eec82af03fc6c88081020a39dc0838ee501723bcc0018ef101d2055c775819508e211d477783ed27a211b428d8e55033607141238175021a044c87a8e18848f125c032856d0e3641ac8aa87c50dea1c9c3aa82cd03f1065677881051cee03fc6c880b91de6033c78e87bd0dca35cc6f484fd02be38620bbc8fb1ca9055e0828e7701fe364477880e908f2011c78e87bf0f7a1e7c37284fd10c2151c04d8e1909b237a40cb919a8173000c77880e901723bb4032849702ae36440bb8107020a3b9473b81951dd611e402383831dd23bdc3128d590f7a1ec437282470a360b521c1c1051cee041c77280811de203a415781c90a621f0a0cac44702ef055c6c88ef101723bb424b800301a603440658d29021639dc7ca8ee501aa000c0ab8d911de211e477580cb01a6034405c8eed021639dc7ca894482173644694803b1de2125c28280e903de16bc08586e70e2a1cac3d987bf05963f6c36b81951dd605dc25a8f8f08e211d41adce55055b4f5c777417781023bc424b806501d233642b28feb0a36091c23a8eef0a5e39540cd81c503ea05dc3d783831f7d091e07480cf1ae6026c8068568832b3f6c36c879d007611e46b98e7f10c1055e07f81011a5239dc8848ef1000602e477681011cee040c772849701d2034c36f86e10eba1f140ab84bb0aca20cc77486b30559055e0818ee50a623bc205cc0b900cf019c6c840b999b6034c00184411dd63bc407481951dca041c69485b302ae4eac05c8eef0d624e5c3118fc282af3bac77884790122000c0748cdb02ae091c7778495096a159430992b8848f3d8c1fc4195800611047758ef10122336c0698ef7059618942228d29021615dc7e984391dde4eac295815681ab3bc40748ef71fb618947b8400380063bc477a856b1cee0414084826080073bd40018eed00ce364406a8e77020a06541238eee832b0424772808100ca3bc424c80e9019e17b477082ab032a425c87c90f11c2a074470c8f511ca906567aa8eac81ab02040328ef1093203a40e5819501aa1bcc2d78d29020e14c477241959de212642da8d29020e3b9415782ab1dd23b842cc87bd0f6217b477783e308ea2dcc22d84ff1caa146c70c835b032916d60e58ef1093203a40698cd90b5e1efc3f584b508e2)) (q (ReplayFast.packedGroup 6 0x4edc0cb811b1bce39541e181619f96132a086cef1008a3bcc2b680fb00ea505c36e872d1a92065c0034073a1a634a2022cef100ea00040868e7701f601cc775806f1a5211140288eed1dee00141ee8095029e4edc0228197023a047c08c8e551c0a386427f8ef502ee07d41d98519121e156c79c82b102c105de11683c2803303ec6a4807d0e5e36443e28019096904fe000847108f220ac6c8406f80de097a039ce77027e05dc70c800500e505de2208eed088e34a407d807509fe146477a890f0e1a156c28d81c7032e41ac39693db203a39541d98183205a05860618ee8827f01d4003410d9de201d4000813f1dd6016422384411dda04348638fcf01ab035477a410d9dee02547788d2901ee3bb40cb81b1034e364472a803b1fb61b5c36c91550dca026c7c184711dde0fb4307846300e6043470c81cd09fe05d49e98ef4827f01d409f8d29088a3bb477b800507ba125c0a781970362364402384791b7e019c11586e708be1e7c0e0413f80ea000402f80f7282e1b5c83891550202431c0a7820f041a3bd40e181db03b2077424c8e191caa0e6c77481131e42298c1c689f30a7a05e2080c19703620fa46c8407b82c23bca03acef7012a01d47798ef10002040409f842302ee110c0c6807b087a057c2b685671cee3bd40ef82131e46458c3418d1e82bf28ec52085dd072501ee7798f1100f6038c77a815f024506367e5869b031a01ec191417780ea05da123d0f71c3104fe7798ef11dd63b0c2248c1b1dde11cc50a856d0ace39dc60f8ef482033bdc03a8ef30ee6107485993790c963bac34c8005020244ac75685a928d60cd203acef109b2336c2768eeb0a2a01d4238813f1a5211147768ef727d608ac22f81f9243e096c1968d2e84570f743d3879d231e3ab20fcc1f9284e29220fcc5d91e0904fe02094170db21e742088ef70b523ab203ac5051de2145403a8a1d0cde1a3c417876309da3bac0968ef7000a270c6ae89d90632285a03ac4ed1dd601d477683dd00ca000423c8d9100aa20ac0d68e5501060064089874f1c3101d628a84ed1dd6136400084451a523bdc02094170dae1b648aa879d03f211e42398d911dde210c4158c1b1cee065c0d6813f0a3639548cc90f5038a01d20fcca1d082217642ee8a190c0a286a0ebcef51dda075627b8ef2831b156c9a08ef482ef3bcc776816189fa13dc70c90f71de9054627e8e18824713ec70c410b89ee3bb2083c4f71de904060a7814b023e13ba07fce6304c103a63ee8e1881ab13fc70c40cf89f63bca065c7dd1ced02e615e84a51c3501ce08c846280e33e647e68c6c80cf03c4a28809a809b12648da8ef480333bdc000847101660a1412d907d00323ab47708405080e086c3984019a0fa3ab4770804d0b52086c00c40458236052c0a88197035a13646c8802d88f23552015c73f003e111477680651de2125c07d8ef7006600ac01884471dd639546f481110332071477a856b00fa364401690891dd100b6041837f231201cc7728ee1056e0a64a1d8f0f0505001e002814e800700140a8400180ce000477a80031cee3bc42b5849901d200b425a87bd0dca001c022809a800f01c46f480031cee001c0678197033605da016cef108f200b477540719de2000477a80031cee15ac24c80e90086067c03e8eeb005a4bd404d402d800e3bc4069847108ea3944777400380023bd400180d3019e03442c381091b223b940168de900e21c540658285051202e47708e5503a208ac141819d022245f2065c0710dce033c06880d30b0e36440828d290076001c77880e9077e204404e8eeb1dde11c47284071819e034406985871b2204142d78d28805b001c0008ef5108e39540e880cf01a2034c2c38d9101020414694803b02123b9477880011dea12647568fdb1b660a3436c82ab0dca3b8440885ed1ddd001e00080030ca6146c29a8007032e3bc40008ef50932000c067812706b20634774835d03ae3b840168d9101fe040c0808d291dca39dc80a856b076a1cb4850402d8006001c0cb8127019e06341ae8ee1010a0d6477482b500023bd40eb802d1a52041473b819f021637a2016cef100023bd424c803b0059001e00180071b2201c473b81051a52032c06a8e1902464f6c0838e54824716bc38a410782123b940828d290172208a06ac1230d8d032e0008ef503a20752038c0071b223bc40008ef50932000c074856b00e23ba48258e1900fa3bac0008ef509fe13ec2c98eec80fb11e497a8dbe80e3000477a81cb1de215ac0038d9101d207dc0008ef503963bc42b58081093203a4393872f0f8a12d423a8eef0bda0ad403e87af00ca3bb2003cef100023bd424c800301d203fc08181011a523b9473b805f000e412c77483b5055e4a643938a630b39001e77880011dea040473b856b01fe03a470c8d490e56429c013400180063bc407480cb1cee0b340008eeb020e34a41d880410dae1b6436e91550dca1cb40038e5501aa36fc03881f71b2215940818feb1dca146c1da81751dd2044c15640d582c2019a003c0011dd6032c0838d2907621b5c3cb800700063bc40678127031e35ec06a416180023bac06581071a520ec436b8797000e39dc0018ef1019e066c1238e551dde049c0c7851b1b39041e00380cb1cee000c06780ff1b22041c0cd819f1caa37a45f6810b80a20c3a083c0011dd6) (q (ReplayFast.packedGroup 6 0x567788eeb1b7e1b9c37f83e91a52000c6f48043024a3bcc00a84dd029a04e40ab8dbf0dce1e7c84886e308f20204032813f07ba117c20686b70cf208c42eb8301025105360018de9005b043c0888558802b36fc37386ff01e2010c0168015027504966df86e70dfe03c426f8dc1002a00b2033cef101e2000c6f48043024a3bcc0338eeb09be36fc01686e7002a0e5a033c6231de2000c6f48043029a3bbc23a849500cd05360a681251de6188c77880031bd2010c0b28ef50ace1264a2985b082cb05340928ef31de2059473b856d023216c20b2c14d07d616c40b0c08f000637a40218fdb00ea11c460d846d019f146c0678e54829b049477986231de203c40018de900860244776849700ce11c423a8eef011e0fb40a68e7702c211b41fc93d11caa13c428d81651a52033c88b416587da0c1c1e041619dda055677a84ff01d1053624b80031bd2010c03384751dde11c4078856d0eaa1f0439681f71f1e072c72a846d1de904fe24b814c824b04940ab86231de2000c6f48043092e04fc775814d88f2019a09fc447024b188c77880f1000637a40218d2907d23bac7ed80750dae1b84238847522aa1f14777808f08823bb424b84bb0aca047c77a854927a2395428d86fd019e39da08fc83b09fe03a473b4101800637a40cf856b0231033e0018de9033a044436b86d922aa1b940ba80031bd2067400081d1039e3bd477484a312a6398c080407d857a0b247728ee901f244d2037c4ff0aad001e0038443000e3bc469480f7000637a401e8565000211048408ef70dba1b8404a872d0f8a01bc03d84932796039a03dc095000245441ed8ee480df3bcc2b280511dea15fc27d81db1c3101460018de903d2077c0f28e191cee39540cc8d48800f001c222825e808b00040208eef011e4a8c9d54041a82e2b1c1dd4027894e4eac29786130ac5001e2c080071c323bcc01381df09f63bd2013ceeb1de6000c6f484df0002223c77b8fcd1456357436d92f31449001e3ee85808007011401380031c3241642c040038006009c037811f09de001a001c00300f6395403e804100a234a2020ce7700de3bac0138003008a159400080410dba1cb47c78d910112015493d882b029a052c0349473272501f60378eeb004e000c00080cf1dea077c778813f00a234a403e8d9124f620ac7f388ff28aa061c035405180a200140a5407b80f63bd4067c027019d01ee0378027000610dc0aa84ef0de2053a020c04103cd01be0378eed004e01ea089c4a325a6396c2388d9101e212d2037c06f0b6101f67ed86e10f8a1b7439680eb000601142b284b50932125477a8eef1af6023c2a88e551dca3e3c0268e768077110c69480f70455009e0228511000f000c00340198a22001a001c0450aca065c01d8d9100aa06c40d68e771caa020c0e280271dd63bc407d81f70e56429ca0b8d2900fa3bcc22280031dda386403283dd092e044c00c407d808a00ec6c881b10a0a1602013c03b1b2206c473b81ad1caa07140cb80450aca3bc407d81f70e56429c013807d1dda00ec6c881b1008a111c779857f09fa091a03ec5b1007636440d88e77035a39540e280450aca065c77880fb02c9011e238848304de12d201dc045032e15940238eeb00fa34a401d8e771de204660758fdb041a1b7477a872d1be904067708c291dc900ee03e80471dd6065c0d38e55042634a477881cd007601d47ed847108ea1b5c777915527b6146c860407d808e3bac2238ef300fa39dc2218eed20b2054203ec045008e3bac223931e808f011c0788ef0808f065c0228565008e3bcc08084451de23bb424b807c8203065c69483e91de1000e2888002808f14140238e190202046469481250005046672a80450aca3f6c36e872d1f1e416473b41018aae011e2828047032e01142b284fd09f63bb477a8101034e39dc6a487290dca026c23884771c023bba080c047032e01142b28cdb020211c404d86e90e5a352473b81b32299040672a80452002011c0cb856519b2040404d86e70dc61ba483d91550e5a3c840b98d4921a227fa080c4791de101d67ed80eb0695016615480e6808b011477981011de201642b68e7703823bd40ef80750002063422841019de201640228ef30ada39dc0e08ef500ea129c0b0916280b3016482c8e1903823bd402c81011dd6011477984fd1dda0fac2538e5f0c26458a02cc1c11dea01d473b8059000605dc70c40599de239dc0808eeb00b234a40e3822d02323642116c0fb000220ac115c47109063bbc24a8da6838f34a47788e7703823bd40808eeb032e08340e38d90841b03ec01d8fdb0db21b74372872d01363e0c7c7847106b5071e0cb8d29008a3bcc77881ad1caa071467541c1808a3bcc77880750382065c0e38e19000634a4115820d1ced08ae0e38213a0b23862106c1cb19d5071e02280ce8383011477981011dd6016403a8fcf0245046603a8f9105a22662086c0fb04d104060228ef31de201d40868ef50ace12640808e7709f638640018d29282e308c37081970f8a04fc41e4101821a3bd40228ef31de2048c03a800103b6000c080410d808a3bcc03a8001021a39dc0ef8119031b439c1098ed9065d0466000810d1cee077c77881019a520404106410d87fe011403a810d1c32114c001c11900a2000a086c10d1a5205de0e380451de63bc403a8005029e) (ReplayFast.packedGroup 6 0x3bc40168d2900be03dca0b86d700b23bb4250804d01ce173c59681dd1dea3954774849914c6019e2f682b4809b023c778802d00b23bb425087dd1c32005c7758d29282e429c0708ef11a5203dc02f800101fe3ba40e98261009a3ea4a388ee080b303a424b800d002e3bac0168d29282e429c07b805f000213fc77a85770a92173c72a82a901060734379402d801a1114776825b011e000405c91b501a9005e00680031bd2005c6c884411dda00540cf819d1cee395421f8e1909fe087c77a40178002120c02c400d805a01e400684431dd500360338197001a395400b8ef503a2000c6f481111de613ec70c8ef1183a032a033c07900ce3644016804f002e3bd40068e551de6000c6f480010162120c27a8ef11dd6159c26f807b0a1e13ec34380071c3230147e881991ced01ee2b38499009e00040588471000637a408887d90fb6413c3df8dc109f612d40cc8e1901fa39dc14e8ee480f3005c0eb402d802e3bd422a802d1de1005e03c80671b22000c6f48ef309063bac26f804b090a11c400b800d1caa0444756807b1b821c0c3d18ef70b52104203dc0031bd23ab47798eeb09be13d477b85b90b522f040b58ff1185501e625180031bd2003472a811100ce3644779800100f23bac03d80b501664dfc0cb80231a523704349846f0df602ec28d8d3080f7000c6f480791dd6128c0068e5500ce3644000828500fa008c027846f1a523ab428d87cb1cee173c15482751dc2086c1368745214e01ea03ec0671b220004058837b19b63aea03cc0671b22000402cccdb214a14fc021c37b1d75005e00680671b223bcc0018de90002016400b84df0085016600680671b22000c6f480010096010e7758483113e429200bc347000637a40068e550222019c6c88001008639dc02c8715214e1bfc00b813b1dd6065ca1940178002173c00b80031bd2003472a811100ce36447798dc1032e01e4694807ba82e3bc203cc08f009e42dc256827308ca43b47f640598002005c28d8347000637a40068e550222023c0bc81cf1e723ba200bc3470946003472a80671b223bcc0018de90002396c775804b09be010c73b80170b9d010e088819922ce1d2200bc0031bd23bcc0338d910946396c77584df0096003472a811104fe3b8400b813b0df642bc02c821b1d59005e0338d910002065c00b80b100464b4a00bc00d00ce36440cb808f08ce005c87682bd009e096200bc27f06ce382415d90b704b100360338d91011e00040068ef50a5e079400b81971af6064400f8127015e3ce466e40179de23bcc0338d91001a3bd4251852f1cb63bac0018de909be012c0f28001011e039c0218e19021e370437d8703215e1e8c27e8eed183611c4205801700b242340d48e770ada527202cc2a9068e09fc1388ee08087003477a812121e9003677880671b223bcc22a802d00f602fc0d48e770396026c27d8e1903c204840068eeb0906010c047800100fa039a006c0fb0ace072c0fb872b0dfe1c9c0478455000637a40008dc100160034021805900f102fe03d80671b221154778802d1de6000c6f484ad09063bac27a84df132901ee0338d9108aa3bc40168ef30ace12640018de9032e12b423884831dd6012c26f807b096a1efc3cf87db082200bc287407b9de23bcc0cb8455005a03ec73b807b024500b669480f7005901f6154804f26fe00dc1428275042e3b84136932d00f9026e1f9810a80cf000c6f4806700e239da033c0031bd2019c72a819d0029019e22a809b00ce3bd477980bf1dda00540cb86c302a102fe22a809b00ce3bd40ef80010b9e128c694808f00060fcc05f8e550a5e00540cb8711031e064400f812704fe21ac09540bf87e6000c6f4819d02c1026e04d844301223bcc0018de9002a065c0ce8e5500f6386427d8ef51ec6380204dceed1de6000c6f48015032e067472a815100f71b0c2bc8fd080eb000c6f48071833e0052033cd2901d600b2009c3f3011e000c6f480011cbe4a8c02881e503be07ac3938e551cee3ba40cc80130a8100b67798eef008600b422940439dde1284085402d9de63bc42b38d290932000c6f4803d21021b843e284b508e2394428d8d291de63bc40018de9007a420427d8e19005a1b843e285670932114403d8ef6805b000c6f481db03c202fc73b4015800637a4016825f002a110c00a80751de604040018de900863bb404d847100ce04ec37d9155020e0fb40018de908da4f4472a851b0dfa393c73b81cf07323ba2033c09b08e23bc47768497002a01d4779810107da023c033800109b20f042d08ef700e213dc27e85091dea386425181e901ce0af477291510c4a1efc3fc85e280e313647798565096601c204dcef11dda125c03a8ef301e2000c6f4804301361b9c37686ff0f8a033c09d410180ea3bc407880031bd2010c777847501361b9c37f813b000637a40218ef11de63bbc23a80f101361bb43e28495019f141c25a40759de203c40018de90086049469480751dde422c7c14075824a34a428280151de203c40018de9008602442208eed222e01d436b86d90dc2455482787c50276040473b811902aa000c078809108823bb488b86e10f8a125c1f6808f0aee044c2a480ce823339dc2208eed011e0004259811f1dea128c8b281df0279040677880031bd200541ff810102323bd42b2854924a21bf472a4125888e))))) (q (q (q (ReplayFast.packedGroup 6 0x3924015938480c3018430989cc80c348b432d88412422274202fc6051399016e3398f4a80b30f3c1614057943a4f344d04051891a436c85b810304b9013e7b78dfe809b1a8c3238364809711a42fd848d009617ec0268e4d21b617ec02686a70206493a026c5fb091a191498e804b0bf6443c86d404b8bf60db4026804b255e0bac15382a1014a23fa025c04d06da17ec29784610d4e0db432382eb1b3e3ae41b282c1014a012a026c911013d012e1b685fb054d011e1e393ae808b49e421485ff053d010633a85450cba04ca01ec5111daa0b1201dd37f037900b622a8ff48057015408d81ad0295008e4e686730cb6016c4de4017871626f2009c9c900264ad44e84013a7da004c4e4928913a5004e33089c927da243c0098d6e802b0ffc00b4013802626fc9f689c510e607bc919801506de271c3538f0d030647949658ad900624fdc2f48522802727249f689c5107e404c7ce882f0026353c4e98969004635ba00ac9c908760052009d1590025009e0f7821880474fb44e292330a0a07bc41387cf002a43cc4e383ff1fe2270c20280179aba272a00ac8270fca1f3c92890fd07fe04b429e90e51f1a40e40b3845508e606e44e180a901460ef2009c9d11f2e26f2006ccc91add002e1bd80ad037e22ba003cb3704f9000e6a1855305921ad2000c00b1cee004c23880151dd6000477880071dde11d46c88fc507d6015c0068d29000637a401e80f721021b6482781971f7a3954088813b09b24fec2174013801a34a40018de9007a3bc407b90810dc21f140038eef092a3bdc0098ef3001639dc25a84b70ace3bd40ef8016802b000c6f480131de6137c0068d29000e3bbc1ef8ef700ee3ab2009c00d1a5200040038eef08823bc40098eea801b000422180151de63bc40038eef000637a4775804b07be11cc26f840b001a1e6a00ac4450003002c73b87dd1dda002c73b80011c3213fc27e8ef51de6431c0cb8015011246d412d4015802a3642009d4170dae00363cb845c8017002c778856b01f6001c777849d000637a40068eed00263bac02583df08e6010425a8d290f7e11143cf83e71de5004e0068eed00ea36440058ef10ad6072c0018de90002110c69481630076004a006c00b001a3bac01181d4801b001c777800b1de215ac020800c804701d46c8800b1de215ac07d81cb0002111c039872b0f7e00b40fb4013832e14fa006cd29001614ec00184f700de13fc0158ef28017001c777800b092a3bc2005c0131dd207240068ef31dea001c7778087000637a4000800b1a5200f407981e7008a1b7415a872d11fe01442b68ef08017000c6f48ef50002004c77480230016011c15a88ff03ca39540cc811103d238640e4800d1de63bc460e84fd032a3baa005c00d1de6001c77780031bd2018400580651c323bb477884431dd6137c2398026808f3bd425580131dd207240068ef3000e3bbc04380031bd20004864875d00ea3644044804f008e065c0cc80af1caa0a140f280e7057a446c77240478392001c77780870f5e1c9c6f38ef0808b017c82081e6805b065c023853e804f001c77783df000637a4025840b0f361e843cb870108b604ec28d81970332476c72a402381f63bc2009cef5000201d46c880891e71003677a8013000e3bbc0068eed0936019404380031bd200042238ef11a523bdc07d803d2102025403986d70e2a41c479c8ee9039250fca388ee111fe07940f48e551c3204440cc874922de43140ae4013801a3bac77680131ded005e04a80010c4a4d5c7724013800e3bbc7788473000637a4025849b1d5a16a4758400d800e3bbc2208eeb07be3bc424a8473088a34a4a0b91830dad001e0018de9005a39dc00380711b21001e0038ef1005a39dc0098ef50ad6126400b8eed01f611c400684b5088a04346944013802e3bb40168e771de203ec00680031bd2008c22293ab1caa34a43e5851b00261594309855a804707940134017800637a40168e77009a39540cc81c50222020c0228023000e3bc423880171dd6023c0008cd900b20aa407381eb00ce3ba202cc49707ba019407d804b0f5e1bcc3e186bb0df61e6c8488139081a117c1188d2a809b001c2428cdb035e008c000808f008a0794073852f1af6423400f80af030a0e8c2b140459de200b473b80fb000637a477a804d039615ac0fb819900de3952011c0071de200b473b80fb000637a425184611dea01340e5856b03ee065c0cc8e5509fe476c70c4007894a001c0168e77001a000c6f480231dda306c700851b088a39543e58d288047336c0118d29095a010c9bf40239de2125c00b8eeb07ba0194003853b005a39dc07d80031bd2012c22a8cd9282e131436b91550cf2008c2b285491caa020c08881c5033220a40ba87490d6e3e2c26382ff0b1a3ff2011cef1002e3baca0b86dd0e5a125c0328007005a39dc07d808f000637a4000805101ce0aa40118e550a5e04f42b14023810607140cc84b8800f00b473b8ef101f6005c77580031bd2000477a8499039615ac02681f703f6065c0cc83b3095a02c472a8d290046505c23786d70a361fa42a786a9000e01bc77640079de2005c77580031c92001c02281e3031205ec774404d802e3bac006872b214e505c6948157002e3bac39590a7282e34a477a802d1cee0034001806f09fe00ae0158e18805b005c775808f0002) (ReplayFast.packedGroup 6 0x34849c48d71254e2f9a064c051017e032c06286a91a9e3bfc42892d5019a09ac61b4051818a17d442e8597032e0d1c354856501aa11a406482410526014206ac0cb01aa05ac7cd40d59462196c79b89dc819f291432d8ec71465033605f80cb0fbe4b546f88c5080fb031403e80cb0a8a19d40668a490cb63b1c51b40cd8d5209ac8b68132817f032c0629213057e214442b87770f921f7c3fb8df1017e28c4354826b1449032e20f80c5818a15144ec904910a24b5450b40c5818a01041908a10818b01f450e40bf8a8a141c26081b709c642ec2b840b9896619747478fbf0d9e139a05ac0b9016a27cc00689fd008200ac4f740b9816602e476c89ea8173275405a89f3001a27f400280130cbe490205ac0b30a2e3b64059930b13ee00344fe89eb016a4c144ea400d801a27cc91680b2816b197c00a400d8172263c2b280b5016602fc4f5820f03e2003205fd037016502e630389f90c2627dc05980b5017227b4402841f064a27ac00289f51352004c1678233089d02e630989f7016602e497689ee817312cc05a8f6b0a0e27d42c885f30b6e0ffc8798cb90f9902d605980b5000a004c32f802b12d23f344ea89fd068627ac06191f913e239a4096870f1a4902d68d389f513de02cc0028013016a27e430385f113fa275417e8677017602e44f940bb8c621a74985851704ae112a05cc65d0982141c96087c91042168c87940b5a34e27d44f785d713ee02d430989fc816b02cc4fb930b008227ca059c9fb017227e405a85dd016502e68d389f501763c0c05c40bb93f6469c4fa85d90c0a27da05cc0b113fa43344fd40b593f65284058c0b10167469c4fa40b193f619bc00280130162037c6c740b18cde000c4f884c7002619644ea82fd1f5e358c42285a524bd02bea0a89d8815b197ca27869f05961dfc74082a081530e4495640a7a02621448f340a58ece0fc2051d08f1a49013e759804e81370dec0534097811a091203ec50b265d01ee33e815a80f3197c6b740738c8e182c039407782d6115c71d407386da0a6a02fc5f30b1d006640e8233059e0a5c32f87650636067c96e40038c264e2c6e9855300be00640d38f0b0a6e192c25280028033017c002855327d23e1400c805f9ba6154c03986b50c963c2c0ec813d00e6154c35a864b1e163d4c29993ab235600148d3805f040a0d1447a8dcb00eb3bf40178d6880e701cc2a9807503ba017c6e98553018a0b242528077074d01ce6e9810900e6413473181dd00be154c252807792ce082a039c1090aa61ad432582bd0a66129403940758af2041428b800500be2dba039cdd30aa62cb4062915b1e15017e6e9805f27160804104861b01cd017e9c580e30aa6121c103846b067100ae015939f0a2a001400985110cbe2904944802d8c0e295a015c005273e14540158a1d0a22290452985050026017c23e909b0fe500ae016939f0a2a22d420e802b07aa2922015c5150a2200b420e80050026017c9cf8a410a0a168432d802b146e131c16983351f661a7c22a876b0a860c6c096835280df14549cf84c700be14445208a530a0a1f943fb847d143a10742fa8f8080bf4e7c28a8a530a0a1444520802d032e14ec29e8a37000a004c46d89fb0cbe360c22a919902ce13346908a1d25c611ec41f882519f21a7c1ff90a30f6e1dac27993a90e8e04b415980ed04520c6a016d39f0a2a294c2888a410a0a19944d0802d1492196c02f84cd00de14ec00280730bee34847f48a1d1e562832039c0131492196c19a807326322d7a039c9b91342360c22a8a530cb629046c48a1c80df017c9cf8515005a1444282806f1492196c520884520723fec1948b5f025a00140098335063501be02f939f0a2a00b4524865b0a22290428285f720720ca420e8fc080bf4e7c28a8a37273e14542888a41098e14f40168a490cb614147d9903908aa0ca420e85f5091100b69cf85150a222904529850500be28dc263853d000a004c32f8459143a00b47d940658cbe209a02fc423273e1454724812d13ce00149498012804f17643028a3c804716449d04015800a004e00a801300ca272a009c02313a20c8401189d1004e0054487834300262702013d22d0029008e8d28b16802b017c4e98027234e005401180618a2e3b6202fc9d300c2274402f91a5139501861908515139601cc030806e80e73b6401140718b22385a013c9d100be469c4e54015938a4fb44e486a9277610ec2608015004e272c6ea8623098219d4438886d0806102420292c10f92492424f87d71e2a214c42b81150faa1fdc9d38571092e03ec25b87bf20f61afc40d85890609009e96080178f9222dc8794015939e0054013805f002e2742013c41f139500564e2843b0d5227244e180cd0fe61f24972801521e5005e2d089c527da272435489cf00e2270c9dd86750876130400b8791139a10c44de858524261f5c42888531042202419882dc802f271421d86a927764fb44e489c1238e262c00b89c1138a4fb47ee8d57004e2692038c9cf139212cc2d089c5080a0fd44e6806f0f22005c4e0406f8cea1aa49dd92d880c3017c4e889bd07163b644e040239382272c03089d32616008a033c4050b0a175c2d58eb50ffa025a032c05f13a240dc030805f13a219fc801805f13a2270428a801280bf019402f85ac80cb247c4e7405f8bb2017a015c907099a)) (q (ReplayFast.packedGroup 6 0x1ce014890d0ce201cc49f8083010e00bc2ee868d105e1ddc3ef80c7247a347449c4073a34e24f400288f3121a014446f80730c0e2502039c6a9000a23cc04088c5010602140218f4d00e624dc6718924810300a40cb91a7005e24f203bc6cb005301dc014886880ef005443b803700a3020404286ee809b409c87040298136021c02880050182013401488cd119e22f47c681a10fce1dfc4a891ed118500a602888930052220c03b80c11166226404180870e6a07c438e8723200e1e4c68d8524818322cc0288083010e013428985790a7603043f385251125030603b8005034222cc3308d6d0efe00344a88012809b020c043804d0e3e1c747fd90071a3a0014028809b119a23e44a681351a4a244a026c0050136218c026888c80ef22e40288893018222cc3308ebb0106021c29487e70efe131c014808506ee0db406380770169031e47989511249030606087e5018d0306028809b01822332063c5f711661df48e680c68183020c043852880a30054459831100a219840d08d6d0169014604d8051000a03ac45e405180a222cc33080c101d203c44b78ea1025a03b42af890881e3000c44c40e98182020c04080e9000a000c0098d0f144503a6028808301022564074877d0e46349c03f40e980a2254403f40c181e21cd438e90a312a2005203fc0051211014604d80290d5203a42b2807f118a03ec49f80c10756014449240c180fe00a407d893f01d224d465b87b7018103ee014807f01d204042fb88b30cc20c4c8a68937126a03ec473893c81f7021c04088e280ff03a44598083010a01fc39a871d0e4a428c71d80ff21d6041c07d8103125503ee074807f029203ea083c92d029225ca07fc083010a03a403f87350e3a428c71d8f9d0e421edc39286a90aca021c040874721d603fc1d591e7121503fe4938149128d01fe074809b00fe021c04080ff013e052446388d10cb6041c6c988d4820f22cc081c66124e103fe04d80ff01d1040604d836d01e203ec07fc8c3018e1dfc1fd40fb8106021439a871d214638ec43e40f18052220a074c5f71166198404d80290106020407488c5127635b41e2892511e625443be87231a4e03c449b40e98bee22cc8e685f71166026c07488c313e60f14478865f010602044138e990e4624a4078c1a3025a3a82074c083010a38ec8518ed70029031e04d8029010602144618e3b1189030673780aa8137026c45940ab800a23ca04dd3bd000a004c04d836f01020214434887d12a21dec1218295006f469c4504029806e0184014409b8342417a026c0830102349c0094029818e026c46b802911d2020c0408085062206840268369125e25443bd877d04861edc39182951a4e25d44aa80e91ab9013601488e90d4e020404286670d4219943518663120a25544ba80ab0ea20a52014c09b11ae0204042837305be17dc4aa80ab0efa03c4497835104f600a43538667009a3284482818b02a604d4655402991ae020c043808112c21c143f387251a4e00a448240ab8136235c04180810e46349c4558904813701fc0418085018203ec00289052652190c04d8e110bee02aa07dc8e90102021406e8975000a2414377891c8183031c48e803701820b2c040808505fa0b9c474828f046603744ba40f192a2031a01bc037113222cc0028ed9112603c428a888c81e3004c04380830e0a1f9c3bf87e30f6e3b6428284e107fe1f946e684c30cba1984040813512a221f443187d310ee222492c8747114222b48918583103d03b67098950806f00dc44c80f1000a198407d80ed1f6a218a07dc36903420c4c009888d0106020480840f1800a3b6433080f101f6145449440fb91e2020c0408e9903423ed446140f181d6004a076c005034100de002803711ae03b40d081830106021c0428965197617b465e40ed81da25d40028905125e25448518cc681db00dc46b938112fe0014482865f12d6021c04080eb125e024c6c9894881d7020c0428cf8806f00dc063c005120900de04180810cbe00dc474869f104e3a6439287530f7225540d180e9276500de32f920312aa3e9401b896b010e020455a897f0e8e252404180850756026e67c892e806f020c0408005013640dc48280c7125e25443bd877d04861edc391803711ae349c0d181a112aa04b472480e90cca3fa447440e987fe021c0408085052a25d423f8429129100de0028905018e24bc4a8877b0f6e090c0408085006e25d414a88e90406181c4a48cb712fd00de1ba80050cc600da063c00506d20e7429680c711ae060c98e85ed06c5031e482808301020684189901112a9026e81b896a806f068435340358c9e134426684cf006a0be404d8036804f009c95a89de804f4ad433885a10d0e376c6b1802702be031204bc36f252e025a00ec01d01d2031c6cc40e98cb20e7c6ca8a22819717740654097828a134c0c1809721da0d92070d055002500d601a85f70b3e09e406fd0770bdd036e18a801281ab32bc35340cf886e4dd48f884f0819b398c88a40cb800a273a064cbab28325072062c1f9149a29142ee8a4e817f0e3c9da407d8cb61a7c06d876b2861014602884b308e2151433a86a90aca492409988570fee15cc68a8197257212ac2b081e5197e06640cd8cb11056329a028c0bf019603140cb807d00a2032406785f50c461aa42b2846904d63fc40a383ff0c9e) (q (ReplayFast.packedGroup 6 0x184c010866d044901cea358d9880e322c494d402980521aea032c65b1e6d0146354800c806b078c0f291aa801b003451a86071471003601a9335147200340288a3900ca177433783ae80df0084518400d9472003451b4035947200d48d3800d15ae014462a926d170d00d651c803500a226c409791a717de2e040378671106900d651c8051001a469c51c803518aa28e4032c06500df176c3098c5080cb358c5c0403580422e1c17e803515ad0146002800d165601440068005165619bc002800d1ac22caa028c0050bb6184c593400da5da19fc34b8a030cfe48ac002800d002a28c45108a2f13ba0bf48dc80570c2628cc7208f6b13620c94509400d800a004c33f922b12d21414002865f00a200345108a2f13ba140c1c080571fba26c4300807e80a348ac34b84d700a204b402b8d5d266e105c21388d321da4a7a02bd06d132d014673f8a208097012c145828d19c1012e6658289199900de4a18c9d05163afa016c0132672036a011c027005e159487d401f805216fc24b9128803302040118a570c26279c527801f000a004c17e802d1342294c00c8a0d1c8226e41b985f7000a004c17e831314564eb4260833c805b279c00280130046295c00c8a0d003e294c01689b90bee503c51582a3143a10143098a4f0b5616143fd84c1248900b60028013005a02d417f802314ae007c52980359c8200d2016c02314ae006450685a1003e294c0028013116a279c17e802d066a435401ac613149d00b61ce837503da09ec47b80a106c6079409e402393ce4b544288023015202d2011c0050b42006450680231c460cd2011c0051fde004a00fc005002600b44dc801f00e6292200fc5912666007c00c8a0d05ee008c0029381063d00b600c86f91419007e00c923b1419006600f8a37003200b405980370096469c5278a1d000a004c32f8a53108a1ffc41388b51492031469591811aca0cd41ff8a2b00de050401a84ee80970014009865f0c26295c05389e6806f1814527802d01664e3400c91a713720014009865f143a21143ff8a49066a0fc41f783ff080a04b4515802b09e900b60028013234e205c19a80510096294c01b802c80a3001400991a7102e0cd42fb865f00a2424c08b4051800a469c0098a4921d610643098a568097188c0028013003e006450e91a71492437c096865f146e21143ff8827149e03148c08d6507fe28ac03784f48033006405a804b06e2007c51b89a102d6001400982ff28be0d3c0968efd0efe457403b404b8032012c1b880b5000a004c1d9865f0442104c4dc40198032294c025c605149e181c025808514ad012e3038a570ce609247a5401980320dbc2fa801f146e0014009804b1456014402b88af1371015e32f8fdd00ca0dfc3f2836306be059c32882e10e09014600c836f000a004c32f88b504ca09ec4dc82cf05223f7419a837f1aba060420d8192809700642fa81688033001400988b51342012c515805714a601c4524801921d626e43ca876b00a208e2038c04b27d628aa02bc04b1456199400280130cbe49c44dc807114921a7c3b5922713cd012e4d080050026012c524923724ae26e43c683a12739012e0028013026a13a200fc081003e295c0018a41000a004c32f804b143a015c7158a2a80af007c52b80030766001400984cd00ae00ac278812d21be025c058405780562684025801f14ae000c5208005002639a418480cf025a3e1468281a5023a015c70490df0169012e025808380563b52025c01f14ae000c520800500260ecc51586130996146452784c10b0a19e402580b101262684107814f1bc1012e32f9148801704b4005401f800a004c0418a490096294c04389a1003226e400f80b30cbe22d404f8a1d108a403c1fb81411455021e041804b14a6007c0598005002648f44dc83350a1a279a041c01f016605240258a5313720b3c04183b7010b0e2c4f34083800a4b84009404b91ce007c059804b143a0014009865f1492020c4dc836d247a2684422900f07ee29cc5154083949200140098073846601cc91289e680e700143168012803f0014009807301060214529801f066a205a00fc8b50bf24984199801f00660c1c29140859372001400982cf0f1e469c19a408380e626e40028013010613348d392fd1491020e4d08005002628ac91b8081a34e292203fc37b015901ce002801300e6268420c88592656293c9f88077a1d62922039c385000a13940094037870a0014009865f0d3e10d420c89a08053469c03f8029006e01cc03b882f0ce21a342ed88a70bba214430991e712f101ce03f8073006e001447680811232052446488dc810301fc03b882f005248444b188a70c26248203fc077105e00a403f891b234e24649088605114d01fe03b8851006e479c0148077105e01fc45392110102469c3038978810300a403b882f00fe229c90891a712e501fe3028613130501ce014807300fe01dc4178931010224b430691a7114e48444954081805201cc03f890b00ee20bc338868d1262176c30988a680ff01dc4178029010219c434680eb00fe001430386131202176c4534081800a23b44a8877f234e43ac48c407380e6020c0428037005219ac8ca407380521a1c05940518ca60bec18b812d25fe10ac876403780520144010803680a302ac486807311be01440404073862201cc040d1a71279) (ReplayFast.packedGroup 6 0xf24a3280550a2200740028038803b007420e803f0a224004a4185f5091e0092025c02700e5011600083cc807f0064013804500e500f600086a6806309fc027401d80021f4c041841d006200fc28883c9007a34b4034860306da44b413b84d1003a01aa01fc5f5010600c42ad803f0d1649f41618401041e3a3200ec48f003a4d2201fc031004e10740418d5d001a0eb4a358985105e1f7c1798488806300042fa8d6d005617d420e8491083a17d485b86130571008e03b90cd05d21a32006c00d0062008c025803f1ff23b6428b80311db214144738a2f146a284c259849e809700c40258517001a1aa4723911d2381012e4ee8031007e3b6428a8a31001a28bc0188ed90a0a288402580650169012e00084c100461f4c9298a12807f280c02580148063003401f80590062239c5f78b8107160144628805b0596245a028c605007d00c6000803f003201642f88023229e39340188abd156e03d43028ad280630144011803f003201642f88f0900de2bc41818b090c4618145939211006242f2037c0510032016401f866b0466491c783860517e10146000801900b200fc01180270be23c247268b4b175a2bf491c92270a0a0142021c0010fa500fe02c8019000a469c01f8bf318a62ca40218ad504662e140068891247100fe00c803f23660032021c0010086008a031c001008500fe00c91a70bba2e040028b2500b200fc5f74059803201bc06e802280af08cc03e405187161d843b18f9d0f1a323c83383b88047001401180131406012e4ee803f80a2021451c403190721e54417877726c24384a2b834c8007000c6af40238046469c0178a308047006476c85150a2e0034354855b000a015c0a78343145e15146fc401d8b3e00c4140830d00fe09049024011800a2cea000c66100320004008866500ee198c333842d1495004673080010cc6199433380588013288c8d880128003198433280010a3233fc330866509950006681802319ce33f407e801d0aca002433186610c4a00fc222844719ee33d424b8063097600043df9091199e117c2d485bb002231da01fc02319ce33f43128095003a002435186610d4216047238cff0af2041447f8f3907a233cc6fd8bd9095230ba004c009003b008c59c400980460974004801d044601d40118cf119ae0a1c672401d8012088c01180090d461a84150804b003a335ca1a91050dae42bc01f404b8cc619840088ae6807f008c6788cd71eaa339200ec009192e004433086630046321c649862518ee199c35186a1190a511c98740098ba2012c00e80090b76342466b803f09921b5c3d293cf1a2617b4047404b8012325a00ec009004633c2004c01d004600246438cef0b763334a3486df04c61fbc055401d804600246438cef01ee16ec35186610cca1a842e88ce9089a114424b8505095e3334a34803f0dae1b6428e87a50dca1ccc6768813285e0f9465182a70bda012c11b8235013a02642ee91bb028500262dd809b001218942e88d07089a008ca1a86630d461a8466a803f220a147436c8d0d0dca0fb4a178ca9054e03bc8a98471032e36d404f4009813616ec00e80ab004650d42dd880b0f121e943709081220a002466a88130ba2334200ec5bb0136093467e801d10161e242e887a50dc233dc82980091025007604a85bb0cc219942ef85e100ee00bc00e8615032e350c2b28d6b19823d6c29d875b109a2952055c5e10bbe199c216409b8cce324c31289cf01fa16ec11d86630cca02ac04d80770cde02b42ef8b9718f21fe43478759105a3e743b691e725560abc16c40ad804245c4644409b992a324c31280230cc61a8c33086a10cce178463b880b0f4a321404d930f08820a9c646942f279e3242055c6610cca12fa008c6430cca1a8403b80108143137c86f409f801e19843328667208e0a3416d85ed1955026e64285a91915025e56f85dd15d1012e011804b1946327c1438ca0811f411c67240758cc619840624059885a4d12011c023011a1a84321808f0bdd008e01186650cc2006403b86670cc6195c2169345224d008e02c86610cc6199466080970386026c64480f30032442403b86dd00ea1cb40cb81f5004607dc1d9946d2629026e33086671a06198c32186410cca094c000809b19ee16fc2ea8a4f12f6004c52292bd144d026e3308665088a3d6c67f40979a06025c3318661018a0bd436d409780b219846608097191203cc00c91070dba421c33780750e5a32d40cb8dcf1a91025e15e86430c82094c97d947480b3016404d86410c8a038c0ef81d9019a340429a807503fe025a04dc2bd0cc2016468181090cc6039c2078615018901663308058812f198c330868b004e0eb203ac6630d46198433286a10cce053c03a80d481270e2c17e84c1062e1d843b482ed0f9e138a043c3df0051021632f80a6810302340478d4680ff0c348c5407780ee01fc3038081010a010c34382c31a0502163098eb7285502068df91a70c0e01dc500866f01022b2c61c88350d0e181c30980c88103181c0028d6116f617744e7926d159901fe017816d083e003a001c0810006142404280808007469c03f8003000a19fc8db86830cd2021c5279069163e2df48ea8c3a810f19a46b086830cfe181c064407f810201fc042c0050cfe46dc3c240818cfe006203fc67f099500de4a180371b0a368a03bd1a70c0e)))) (q (q (ReplayFast.packedGroup 6 0x43ca054c0a9152e2e5c77c8c7881df02dc02640ed894e01fe8b986c5099e13ba001c00300fd00d6001833e800300d400040eb80064d9200dc0030036000205dc0bb000103a6001838881cf0e3c00040e5800651b2071c003160d037e0018c4081bb000c8e540db800647fa036c00300d9030e00180c281ab35bc00040d3800639aa068d22b0001033e9858000819b4c2400040cb8d2a0002064c003252d031e001928e818b470400040c192d2000205fc73b000102e67f98000816f145c00040b3a0060002058c681000102be33f8000815b000c50040ab80060ea2054c00318010296001820a8143000c107409f800627fa04ec003140d025e00189908123000c505407980062812039c003141d01860018a0880bb000c4eb4047800626aa019c5130001009e384800080474a4c90689da802f005c4ca401f8066008c00f909507fa009c02e4045a5da000201dc0032196077c01e4017802e00ec0018a0114463be44ed403b800a004c0018001002e28b45008a2303e201e200bc001245a005c5bf800516420bf48048fde8033000428b930b01a64f7a00bc0050026276c00180851401000e0008343002e01cc00180150cbe00644cc913113bd006600b8003000a025c04f800d002a130400c900913d2294478a87c705de469c52540198002005c04f80031db2141400280970032326473f4019802a197c7d54017812e01cc04f800d002a197c5118a271f5628b2006c90f0001000e000903700020064022800d1196000c103803b0086025c0f789231db214145168481143e29442ba8f6b0fe6005c5254045801a000c1038a42801b000401d80450a760032022c675002a197c099400d8a960084962800c8033025c4918a29000200ec814864d0006081c021892306ea006413183c706c20d7c0bf8061072a1f84807804480330004001803b20521934103804312463b642238d5d008a1f1c8038061008e000401d90290c9a000c00c81fd06ea0f446ee919280c3059c01090e5203e152c637404580023b642828097233e43ca01dc0010006081c0f780150cbe3b64282803b00c2011497189f32026214405489de808b00ec02280150cbe02bc05a4061802a248c01d865f016a279404e87d080770004001820703de248c00a865f1db2141452a8a4325c6201450f4003800600ec02283751ce6245201dc3751db5000e1ba83d905ce00040508021012e000c7a98061008a0dd40cb8005076600ec1be80911a6e3a3471680f3220e42a480e40a186ea0f4c1ec82bb0002243c85f409f8f22000204ec9e50722295204dc8cb0001026629e8a3e812f000428a8ed8812b269c11989e08123152c29e8a42811f3a7475484f71d4d01fe03f8c30809b3f34000404b8cea1abc29d854b00d500be773804d0a76152c0b3806a804b17d4025802f004a0564073408d8cba130433a86c88107404c40a80830c5501a632f806881130cdc35e90168107197c422883f20563fec85181ef076a092a01bc03708aa1d1c23d80910142136c0dc407f842218641be407d8a964e4203bcea51d3e147c7254075859e1e543a98f351f1101ce030800080e30014042801280df001c278405d86aa00c2025c02f006d00f628d8562801b14d400640378a6e0032018c539001900be234800c804f11ac006402582fa0032011c18b001900860c1800c803f1354006401d81fa007a00dd22d017d0066068802280230094009400fa45a000600c8001001d001e266800c8003018c018802100e6009c00086070079000601b8021000a00c4343804b00022bfc4e7801b0022184c0038340803700840028a9f0cb24c02000c0270062144401b801b0002003200dc02700421334734812d232e437c5a74001804e0074018802f004200dc28886870cb2146c4228ffb0586480409691c92296006c337864b0c9e194c26884cf084a1a946b080df012a031414980010b36110c12f404b805e00845034037805e0084018836f009e00dc0258a06806f00bc00280210d0e023404488e5294a0d1401b404b8062009c1b7804f00421a1c32c901310a2012c02e806f059e2aac56f8d630c3e0312037c0310042291a02ec02123ce2782025c0210062196401390130f1a14440258a4b26262782025c61b1d7900c68d28026805f009c01785112002003e013801d001d00be01391a50095009e8d3802102d9008e0728030804300bc0318021004601bc013812f0466017405b8da5062901ae8cc800c804f01bc06585ac804701ac013806f0b42008c03a85dd012e01c4557407580d635843358671156501ae013802f00de01ac03b406f8d9601744178851004e1814303866f130a14142bc92110a76294455286ae807b17c401e8511115223d472381b31cd24472011c02f0196008ca41822680471684365882f000a008a02ec027005e0dbc02785ad0bba00144e7805d00de4be44f28071810a49b4561405d805e0dbc027805c80df00bc1b7803d0be201ae2d08005002601ac324812f0c3e352a035c9a711fa26da011c0770d221a3486680230c6618dc3388b9b00e22bea034d0130d3e205c3c6877f1c690196786800c80b70b3c05c404d809a414202cc2330149000600082e480ab00048a7405180023eb2027c0011a6900fe0008526807300040da401d92be0072012d45f13e5007600c9267003a012c00c401d8bea) (ReplayFast.packedGroup 6 0x29544f280850121000e00280030002001c00b8013026a053c0048a4b013a024c4f04009802e04d49078009014246bc94985a900ba277c0f88de280130334062801903be0292001c0011346025c0028013010a2632000c0070182141400280130006000400b920d026a50e417e867d0982006c4c9801d1ad2004400380050182003c2828013002e0034906813513260024057805b131100760038017000a004c09a800f00123dac309899c8037001c0608001002e00140098505241a04d426094390cfa0bf420f8d690c2623044ce400d800e005c02e807901ba46e2000c0c10a0a00040968007000a008c0094001800e001406093ed00260004282800d016a0bfc00d80ad00ba19f4260801d013e494c91f8faf0e96027200ec005002600fc02388170466107c04e401b800e0304000800d016a001400193ed0026141400d803f003a0e0433e8fdd135e130400389af102e461491f85a7083e26d200ec2ff134e3fdc20f89e08037001c00180c10002003405a800527da004c282800f003a27644ef848b00360dec041401d87023f740448007136626b44d78459104e0cdc29d87b902ce00da001c007000a030400980010a0a003c5148a3f01222794260867d23720bf4096899f0006286c00680b524a6291c0088024801b003c032802106de039c0634003812227940028013007e010c0164001800e0304282800f000a003400980031452026451f89e5237200044cf4003800e00140608013001a14140078003015a017403c853d000203740514003800e001406093ed00260034282800f0006288c4ef80a3001200fc021801d1365000e003800501824fb400685050006276c29e800123f62632000c0050026010c00080b5025a3b7a001c007000a4fb40018017007e010c4d7801d9ab602d200bc007002d000e003800500260bf49f684c3014604b409a853d0cfa000400193351ad24944952924a8007001c009898924da107c6b44001800e00149f6800f015e010c00180e7000206ec352830a801b0304282800f000a003400382f11452026451f85211435003600380c10a0a003c002800d01c6027c9268078801b003400e8007000a003c0098a230986197406085050c2628f44ef867b05fa3ebc3a59250803b001c00280c10a0a003400993ed098e14f49268a11110e2764051867d05fa04c409b8011135a3f7406a924b20723ecc7d892511f5e073c1c381f3043a12c404340119efe4ccc1ff8e1c801b0014009800701821414006800505c6003c008801d249a284200ec4c324a2494c4ec867d2496169c8c24011800e288c2619253142900360078a3b000e0014171924d142d001e05f8011115200cc0188011005e001c01580c109de4dd4278844300761d3c01c803d01b2001400691f10296380c00f837d008a00d403e83a5011e39d47528e9b003a39f2022c02b018200c401784f1007613bc20a93750072001c019803d000a47c484a924f01b2052c00f837d0166193475c874f025a110c1ff91a5002201248c084a501b60f8403b8625011d00f60198031007a00e402240498026013402c89b6808b00bc01584ef082a13c49ba80c1000e18846d580d7058e0c9c1fe871900a100f601d8916807300c401d89170056030406f8ed2806700c4003836f019200cc029802b011600341934033805e00ac2774031805e00ac277841528de1142017c64b019500b605a802580d226da00dc9a71cde0b3c3679120800f0114008802b000e159400d837d00de04b405a90df0029006e00380ab018600ac94a40078186001a008c02b003600e427740078022001c01980250af203b40188448800f0044055802b04ce006c01284ef000e034c1be807f06f1004600a88a913e602ac26c8311267200bc015805f002200f40b5816f02e2290c2a5804b1ef23a547ba88510ec600b407080491dba379a01ece651cce4ea42a584f909f61de47ff8b92802322a40b38011025a00f202fc8a900d601bc0b3812d002100be03c89f3267214ec18884d9148619d401786af10a221643b18795083200b407083b9009203e4946885b13bd014608d946080234a54008404fa50a01d200dc01b007b13c401cc64b016500c600d84f10c96034200dc415004a006c8b98e5f11ea034a00dc4eb084a00946cd800d003604140368031007206cc01e88f5009e03a201ec1df095600f2018c06b0062077c25191630b9e029405c80d120b61934117400d84aa003201dc257001900e6050803b11e90096058802501a20282012c0b101a2018c013802b01a603ac02f850503de029c3099163007203bc2cb8081004a001417191d88073003401387dd016217ec0288cc50072093c6ec83cb0356094490f8441017a1752053c02700be07bc3028613000a00ac1718505014e03be00280ef0135029e053902a81df01e4009865d01de021452140ef971e4b7455440a98a0e03c204dc0b70056288a038c23f0b8d01360548c66801b469c077804d0136003403880f381ea277a038c005002619d417182fd01e601c4030858500f202b42608821258103ce0028013013a28ec2a280f2809b00ac026400d800a004c026802b001a03dc5168a4b13d2130433d897081ef003404d8a5081eb01044ed40f385fa0e2c8418d8d0675029e17180f30966120404f80a7091503ce52a848b05c6029c04840f19bd6)) (q (ReplayFast.packedGroup 4 0x2c3038013015a28b400b8737046601544d74011a2ae1d849138046801f1654988400d8016000430391a700260034003867b05fa2894525809d113a039494091e70b8e01c4260885110a6216411e85950ec61dc43ea87950b161704692807b0772140409b813101f21534014400d800e0bf400086070a0a2894525809d01ca141c1768a3b0f164dca005d1a713c2002c00389da801716ec00683ff080a002c4ec400d8002455c0098057134d002e0008cc5007617ec10a40098c0a0002001c0010be202ea000d1a7000e00149f680130002027400180470d3e08cc736805c8007001c000800d000600149f6801300ba003c05a883f2526428c0054001801200340018001000a004c00880b501860882008c009001f000c998800c8013001c0048003000200149f68013001e02d41b780110032292c93689e880330214422869f1ff602540274011937602144d3400f8026205c04a808500d226ea006c009000600040028013001a003c0088019010a278200cc01913b20e2c71e806313590066003808513b6019c06789e2802327a4525806324da26ea007c001001e292c5218007145a4bac50f400f800e001400980010012003404280f2801b001c0568073013a027c202800d00f212cc054400d800e02b403380cf00c1002600080050026) (q (ReplayFast.packedGroup 2 0x104003c0150002181c0038ed71f3a4922005c009000a004c005800f8002181c00780410655003e0008607016e290c04289de80130014004400d800a002a003c00714590026005800900c1002e00685850026002c17e8001002e130400c808d001e004200cc0010c0e004c8ab91191375005e0038001001a) (ReplayFast.packedGroup 1 0x10006009c005809a800700340018a3d000300040048607001a004400380050026003c0138a508023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34119 : (runProg 6 (evenMask 217) (s34119,get4 s34119 0) p34119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h82 h84 h91 h100 h104 h107 h110 h116 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,(R (R Z4828 u12 12) u76 76),Z794,Z794⟩,⟨Z1717,Z5640,Z1717,Z1717⟩,⟨(R u126 Z2816 126),(R Z7161 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3998 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),Z4990,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1956,Z5868,Z1956,Z1956⟩,⟨(R u121 Z3046 121),Z7437,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4303,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5335,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2210 43),(R Z6558 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩,⟨⟨Z632,Z4724,Z632,Z632⟩,⟨Z1554,(R Z5482 u91 91),Z1554,Z1554⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6937,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3606,(R Z7834 u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z4860 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1751 100),Z5744,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u119 Z2876 119),Z7241,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z287,(R (R Z4027 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1124 u82 82),Z5206,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u71 Z2016 71),Z6054,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z7476,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4367 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z5381,Z1326,Z1326⟩,⟨(R (R Z2316 u46 46) u61 61),Z6773,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3455,Z7674,Z3455,Z3455⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4749 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1589,(R Z5502 u91 91),Z1589,Z1589⟩,⟨Z2560,(R Z6980 u116 116),Z2560,Z2560⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z4887 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1846 100),Z5781,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2949 121),(R Z7293 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4064 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),Z5242,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6310 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3322,(R Z7513 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z476,Z4467,Z476,Z476⟩,⟨(R u84 Z1435 84),Z5411,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z6857,Z2404,Z2404⟩,⟨Z3517,(R (R Z7736 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4786 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,Z5545,Z1635,Z1635⟩,⟨Z2629,Z7024,Z2629,Z2629⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3974 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4952 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1899,Z5836,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),Z5304,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2157 u46 46),Z6450,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3359,(R Z7568 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4643,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1496 u125 125),(R Z5438 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2452 u107 107),(R Z6896 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,(R Z7774 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1669 1),Z5606,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7078,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,(R (R Z4833 u12 12) u76 76),Z804,Z804⟩,⟨Z1732,Z5645,Z1732,Z1732⟩,⟨(R u119 (R u117 Z2854 117) 119),Z7182,(R u119 (R u117 Z2854 117) 119),(R u119 (R u117 Z2854 117) 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4007 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5990 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3079,(R Z7446 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z368 71),Z4311,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5344,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2245 43),(R Z6646 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3425,Z7634,Z3425,Z3425⟩⟩,⟨⟨Z641,(R (R Z4734 u12 12) u76 76),Z641,Z641⟩,⟨Z1559,(R Z5487 u91 91),Z1559,Z1559⟩,⟨(R u57 Z2516 57),(R Z6953 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z4865 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z5752,Z1755,Z1755⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z7251 u28 28),(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4032 u12 12) u76 76),Z291,Z291⟩,⟨Z1129,(R Z5215 u91 91),Z1129,Z1129⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6082 u104 104),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3211,(R Z7486 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),Z4383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u82 82),Z5394,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2321 u61 61),(R Z6808 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3470,(R Z7688 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z680,(R (R Z4770 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1601 u91 91),Z5510,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2576,Z6988,Z2576,Z2576⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R (R Z4892 u12 12) u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5817,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z7301,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4083,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5266,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6341 u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3327,(R (R Z7522 u28 28) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z486,Z4547,Z486,Z486⟩,⟨Z1461,(R Z5421 u91 91),Z1461,Z1461⟩,⟨(R u43 Z2412 43),Z6884,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3524,(R Z7742 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4792 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z5561,Z1643,Z1643⟩,⟨(R u119 Z2652 119),Z7038,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3983 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,(R Z4958 u91 91),Z1028,Z1028⟩,⟨(R u117 Z1905 117),Z5842,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3018,Z7371,Z3018,Z3018⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨(R u84 Z1220 84),Z5311,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2166,Z6506,Z2166,Z2166⟩,⟨Z3376,(R Z7588 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z602,Z4652,Z602,Z602⟩,⟨(R u126 Z1530 126),(R Z5454 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2461,Z6901,Z2461,Z2461⟩,⟨Z3569,(R Z7780 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1680,Z5614,Z1680,Z1680⟩,⟨(R u117 Z2755 117),(R Z7097 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R (R Z4849 u12 12) u76 76),Z808,Z808⟩,⟨(R Z1738 u36 36),Z5652,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u119 Z2859 119),Z7193,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨Z247,(R (R Z4018 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),Z5037,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6006,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7456 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4332 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5366,Z1288,Z1288⟩,⟨(R u100 Z2279 100),(R Z6665 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3441,(R Z7641 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z649,(R (R Z4738 u12 12) u76 76),Z649,Z649⟩,⟨Z1566,(R Z5492 u91 91),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4877 u12 12) u76 76),Z873,Z873⟩,⟨(R u43 Z1776 43),Z5769,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7259,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4042 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1141 7),(R Z5220 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,(R Z6149 u104 104),Z2038,Z2038⟩,⟨(R u119 Z3254 119),(R Z7501 u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z450,Z4419,Z450,Z450⟩,⟨Z1355,Z5398,Z1355,Z1355⟩,⟨Z2339,Z6833,Z2339,Z2339⟩,⟨Z3488,Z7712,Z3488,Z3488⟩⟩,⟨⟨Z689,(R (R Z4776 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1605 u91 91),Z5515,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2586 u54 54),(R Z6995 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),(R (R Z4897 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5823,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7310 u28 28) u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4099,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,Z5285,Z1202,Z1202⟩,⟨(R u121 Z2119 121),(R Z6374 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R (R Z7537 u82 82) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z490 u76 76),Z4563,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5426 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,Z6888,Z2429,Z2429⟩,⟨Z3533,(R (R Z7754 u28 28) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4797 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),Z5576,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u119 Z2658 119),Z7055,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z3987 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1049 u53 53),(R Z4965 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z7393 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4259,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R Z5319 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),(R Z6526 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3384,(R (R Z7592 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨(R u126 Z1539 126),(R Z5461 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6919,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,(R Z7785 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z774,(R (R Z4818 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5627,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7119,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4854 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5737,Z1743,Z1743⟩,⟨(R u119 (R u117 Z2865 117) 119),(R Z7217 u28 28),(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩⟩,⟨⟨Z268,(R (R Z4023 u12 12) u76 76),Z268,Z268⟩,⟨Z1105,Z5048,Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3120 u128 128),Z7468,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4347 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),Z5376,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6719,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3447,(R Z7658 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4744 u12 12) u76 76),Z653,Z653⟩,⟨Z1581,(R Z5497 u91 91),Z1581,Z1581⟩,⟨(R u121 Z2547 121),Z6973,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3627⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨(R Z888 u20 20),(R (R Z4882 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1788 u36 36),Z5776,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2945 57),(R Z7278 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4047 u12 12) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,Z6245,Z2054,Z2054⟩,⟨Z3318,(R Z7506 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),Z4439,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1361,Z5405,Z1361,Z1361⟩,⟨(R (R Z2346 u110 110) u125 125),Z6849,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,(R Z7721 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4782 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5536,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u82 82) u116 116),Z7005,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z4935,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1876,Z5829,Z1876,Z1876⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7332,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4116,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),Z5296,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,(R Z6409 u28 28),Z2136,Z2136⟩,⟨Z3352,(R Z7554 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u43 Z509 43),Z4587,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1485,(R Z5433 u91 91),Z1485,Z1485⟩,⟨Z2443,Z6892,Z2443,Z2443⟩,⟨Z3547,(R Z7763 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z5584,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2668,Z7070,Z2668,Z2668⟩,Z3726⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u117 Z1056 117),Z4978,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z5861,Z1937,Z1937⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7417,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4283,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5324 u91 91),Z1232,Z1232⟩,⟨(R u43 Z2195 43),(R Z6545 u28 28),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3390,Z7599,Z3390,Z3390⟩⟩,⟨⟨Z625,Z4691,Z625,Z625⟩,⟨(R u126 Z1545 126),(R Z5468 u91 91),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6923,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3593,Z7791,Z3593,Z3593⟩⟩,⟨⟨Z782,(R (R Z4823 u12 12) u76 76),Z782,Z782⟩,⟨(R u65 Z1703 65),Z5635,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z7134 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R (R Z4830 u12 12) u76 76),Z798,Z798⟩,⟨Z1720,Z5641,Z1720,Z1720⟩,⟨(R u126 Z2818 126),Z7173,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3999 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5009,Z1070,Z1070⟩,⟨Z1957,Z5872,Z1957,Z1957⟩,⟨(R u121 Z3055 121),Z7438,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5337,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2212 43),(R (R Z6562 u28 28) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3420,(R Z7621 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z635,Z4727,Z635,Z635⟩,⟨Z1555,(R Z5483 u91 91),Z1555,Z1555⟩,⟨Z2507,Z6940,Z2507,Z2507⟩,⟨Z3608,(R (R Z7835 u104 104) u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R (R Z4861 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1752 100),Z5745,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2878,Z7242,Z2878,Z2878⟩⟩,⟨⟨Z288,(R (R Z4028 u12 12) u76 76),Z288,Z288⟩,⟨Z1126,(R Z5208 u91 91),Z1126,Z1126⟩,⟨(R u71 Z2018 71),Z6058,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),(R Z7477 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u82 82),Z5390,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6787,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z7675,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4750 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,(R Z5506 u91 91),Z1594,Z1594⟩,⟨Z2563,(R Z6982 u28 28),Z2563,Z2563⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z4888 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1848 100),Z5786,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2951 121),Z7294,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4067,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5244,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2089 57),Z6313,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7516 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z483,Z4516,Z483,Z483⟩,⟨(R u84 Z1438 84),Z5415,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2406 43),Z6863,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3519,(R Z7737 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z4788 u12 12) u76 76),Z705,Z705⟩,⟨Z1637,Z5548,Z1637,Z1637⟩,⟨(R Z2634 u55 55),(R Z7025 u116 116),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3975 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z4953 u91 91),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u117 Z1900 117),Z5837,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7364,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z5305,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2159 u46 46),Z6469,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4644,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1497 u125 125),(R Z5440 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2453 u107 107),Z6897,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3564,Z7776,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5607,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7080 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z805 u76 76),(R (R Z4835 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1734 u36 36),Z5646,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u119 (R u117 Z2855 117) 119),Z7189,(R u119 (R u117 Z2855 117) 119),(R u119 (R u117 Z2855 117) 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4010 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R (R Z1972 u104 104) u110 110),Z5998,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3092 u64 64),(R Z7447 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4315 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1271 121),Z5345,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2248 43),(R Z6653 u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3427,Z7636,Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z4735 u12 12) u76 76),Z644,Z644⟩,⟨Z1560,(R Z5488 u91 91),Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R Z6955 u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4866 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z7253 u28 28),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4038 u12 12) u76 76),Z292,Z292⟩,⟨(R u7 Z1132 7),(R Z5216 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6122,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z7489 u82 82),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z436,Z4399,Z436,Z436⟩,⟨(R Z1340 u82 82),Z5395,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2332,Z6812,Z2332,Z2332⟩,⟨Z3471,Z7699,Z3471,Z3471⟩⟩,⟨⟨Z681,(R (R Z4771 u12 12) u76 76),Z681,Z681⟩,⟨(R Z1602 u91 91),Z5511,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2581 u54 54),(R Z6990 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R (R Z4893 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5818,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u121 Z2956 121),(R Z7302 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4084,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z6354 u82 82),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3331,(R (R Z7525 u28 28) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z487 u76 76),Z4548,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1464,(R Z5423 u91 91),Z1464,Z1464⟩,⟨(R u43 Z2413 43),Z6885,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3527,(R (R Z7743 u28 28) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4793 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z5567,Z1644,Z1644⟩,⟨Z2655,(R Z7043 u28 28),Z2655,Z2655⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3984 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z4959 u91 91),Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z5846,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3019 57),(R Z7383 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5312,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,Z6509,Z2171,Z2171⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z609,Z4667,Z609,Z609⟩,⟨(R u126 Z1533 126),(R Z5456 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,⟨Z3570,(R Z7782 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4813 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 (R u117 Z2757 117) 119),Z7101,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R (R Z4851 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1739 100),Z5710,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u119 (R u117 Z2862 117) 119),Z7196,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩⟩,⟨⟨Z263,(R (R Z4019 u12 12) u76 76),Z263,Z263⟩,⟨(R (R Z1100 u30 30) u54 54),Z5039,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z6010 u104 104),Z1977,Z1977⟩,⟨Z3107,Z7457,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),(R Z4339 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z5370,Z1296,Z1296⟩,⟨Z2280,(R Z6666 u116 116),Z2280,Z2280⟩,⟨Z3443,(R Z7646 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z650,(R (R Z4740 u12 12) u76 76),Z650,Z650⟩,⟨Z1574,(R Z5493 u91 91),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z4878 u12 12) u76 76),Z882,Z882⟩,⟨Z1777,Z5771,Z1777,Z1777⟩,⟨(R u57 Z2939 57),Z7261,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R (R Z4043 u12 12) u76 76),Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5221 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z6150 u104 104),Z2044,Z2044⟩,⟨(R u119 Z3257 119),(R (R Z7502 u28 28) u82 82),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z458,Z4425,Z458,Z458⟩,⟨Z1358,Z5400,Z1358,Z1358⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6839 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,Z7715,Z3489,Z3489⟩⟩,⟨⟨Z690,(R (R Z4777 u12 12) u76 76),Z690,Z690⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R (R Z2608 u82 82) u116 116),(R (R Z6996 u28 28) u104 104),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R (R Z4901 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5825,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2963 121),(R Z7314 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4100,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z5287,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z6377 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,(R Z7546 u82 82),Z3339,Z3339⟩⟩,⟨⟨Z491,Z4564,Z491,Z491⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5428 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2430,Z6889,Z2430,Z2430⟩,⟨Z3534,(R Z7755 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4798 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),Z5578,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2659,Z7056,Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z3988 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1051,Z4966,Z1051,Z1051⟩,⟨Z1925,Z5855,Z1925,Z1925⟩,⟨(R u57 Z3029 57),(R Z7405 u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4263,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5320 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),(R Z6534 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z620,Z4683,Z620,Z620⟩,⟨(R u126 Z1541 126),(R Z5462 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6920,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3579,(R Z7787 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z778,(R (R Z4819 u12 12) u76 76),Z778,Z778⟩,⟨(R u65 Z1698 65),Z5629,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7122,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z4856 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨(R u119 (R u117 Z2866 117) 119),Z7221,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩⟩,⟨⟨Z269,(R (R Z4024 u12 12) u76 76),Z269,Z269⟩,⟨Z1110,Z5050,Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u116 116),Z7471,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4359 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5377,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,⟨Z3449,Z7661,Z3449,Z3449⟩⟩,⟨⟨Z654,(R (R Z4745 u12 12) u76 76),Z654,Z654⟩,⟨Z1582,(R Z5498 u91 91),Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z6975,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z4883 u12 12) u76 76),Z917,Z917⟩,⟨(R u100 Z1794 100),Z5777,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2946 57),Z7280,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4048 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z5234,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u36 36),Z6246,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3319,(R Z7508 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),Z4443,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z5407,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6850,Z2401,Z2401⟩,⟨Z3501,Z7727,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4783 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5539,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7007 u116 116),Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3895 u12 12) u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z4937 u91 91),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4191,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u20 20),Z5300,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2140,(R Z6410 u28 28),Z2140,Z2140⟩,⟨Z3353,(R (R Z7555 u82 82) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u43 Z512 43),Z4588,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1487,(R Z5435 u91 91),Z1487,Z1487⟩,⟨(R Z2448 u107 107),Z6893,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3548,(R (R Z7764 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5585,Z1659,Z1659⟩,⟨Z2671,Z7073,Z2671,Z2671⟩,Z3727⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z3994 u12 12) u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u117 Z1058 117),Z4986,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5862,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),(R Z7418 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4287,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5326 u91 91),Z1235,Z1235⟩,⟨(R u43 Z2196 43),(R Z6546 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩,⟨⟨Z628,Z4700,Z628,Z628⟩,⟨(R u126 Z1546 126),(R Z5470 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6926,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3594,(R Z7792 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4824 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z5636,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),Z7139,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R (R Z4831 u12 12) u76 76),Z799,Z799⟩,⟨Z1729,Z5642,Z1729,Z1729⟩,⟨(R u119 (R u117 Z2852 117) 119),Z7175,(R u119 (R u117 Z2852 117) 119),(R u119 (R u117 Z2852 117) 119)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5011,Z1076,Z1076⟩,⟨Z1960,(R Z5974 u82 82),Z1960,Z1960⟩,⟨(R (R Z3069 u91 91) u107 107),Z7441,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z365 71),Z4307,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),Z5341,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z6577,Z2242,Z2242⟩,⟨Z3422,(R Z7628 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z637,Z4728,Z637,Z637⟩,⟨Z1557,(R Z5485 u91 91),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R (R Z6949 u28 28) u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7837,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3839,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z4862 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),Z5746,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2897,Z7245,Z2897,Z2897⟩⟩,⟨⟨Z289,(R (R Z4030 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1127 u82 82),(R Z5209 u91 91),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6065,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 Z3208 126),(R Z7480 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4371,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z5391,Z1337,Z1337⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6794 u82 82),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,(R Z7676 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4768 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1595,(R Z5507 u91 91),Z1595,Z1595⟩,⟨Z2564,Z6983,Z2564,Z2564⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z4889 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1853 100),Z5787,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2952 121),Z7295,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5245,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z6325,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3325,(R Z7518 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z484,Z4528,Z484,Z484⟩,⟨(R (R Z1443 u76 76) u91 91),Z5416,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u43 Z2407 43),(R Z6869 u104 104),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4789 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5549,Z1638,Z1638⟩,⟨(R Z2635 u55 55),Z7031,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3976 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4955 u91 91),Z1023,Z1023⟩,⟨Z1902,Z5838,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7366,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4232,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z5306,Z1217,Z1217⟩,⟨(R Z2161 u46 46),(R Z6486 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4648,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1498 u125 125),(R Z5441 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3566,Z7778,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z5611,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u119 (R u117 Z2748 117) 119),(R Z7083 u82 82),(R u119 (R u117 Z2748 117) 119),(R u119 (R u117 Z2748 117) 119)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R (R Z4836 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1735 u36 36),Z5650,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u119 Z2856 119),Z7191,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4011 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z5031,Z1088,Z1088⟩,⟨(R (R Z1974 u104 104) u110 110),Z6002,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7450 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R Z4319 u91 91),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5347,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,(R Z6654 u104 104),Z2254,Z2254⟩,⟨Z3428,Z7637,Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R (R Z4736 u12 12) u76 76) u91 91),Z646,Z646⟩,⟨Z1564,(R Z5489 u91 91),Z1564,Z1564⟩,⟨(R u57 Z2522 57),(R (R Z6957 u82 82) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z4867 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z5766,Z1757,Z1757⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7254 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4039 u12 12) u76 76),Z293,Z293⟩,⟨(R u7 Z1135 7),(R Z5217 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z6126,Z2032,Z2032⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R Z7491 u28 28) u82 82),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4411,Z440,Z440⟩,⟨Z1352,Z5396,Z1352,Z1352⟩,⟨Z2334,Z6818,Z2334,Z2334⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨Z683,(R (R Z4773 u12 12) u76 76),Z683,Z683⟩,⟨Z1603,Z5513,Z1603,Z1603⟩,⟨(R Z2582 u54 54),(R Z6992 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z4895 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5820,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R Z7308 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4091,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1191,Z5274,Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R Z6358 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,(R Z7533 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R Z488 u76 76),Z4559,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5424 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u43 Z2418 43),Z6886,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3530,(R Z7748 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4794 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z5571,Z1646,Z1646⟩,⟨(R u119 Z2656 119),Z7047,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3985 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4961 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z5850,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3020 57),Z7385,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4255 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5314 u91 91),Z1222,Z1222⟩,⟨Z2177,Z6510,Z2177,Z2177⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z611,Z4668,Z611,Z611⟩,⟨(R u126 Z1535 126),(R Z5457 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,Z6911,Z2472,Z2472⟩,⟨Z3572,Z7783,Z3572,Z3572⟩⟩,⟨⟨Z754,(R (R Z4815 u12 12) u76 76),Z754,Z754⟩,⟨(R u65 Z1692 65),Z5616,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 (R u117 Z2761 117) 119),Z7107,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R (R Z4852 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1740 100),Z5714,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u119 (R u117 Z2863 117) 119),(R Z7203 u82 82),(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩⟩,⟨⟨Z266,(R (R Z4020 u12 12) u76 76),Z266,Z266⟩,⟨(R (R Z1101 u30 30) u54 54),Z5042,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z6014,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7458,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4340 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5372,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u100 Z2282 100),(R Z6677 u104 104),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3445,Z7654,Z3445,Z3445⟩⟩,⟨⟨Z651,(R (R Z4741 u12 12) u76 76),Z651,Z651⟩,⟨Z1577,(R Z5494 u91 91),Z1577,Z1577⟩,⟨(R u121 Z2542 121),Z6971,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R (R Z4880 u12 12) u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u43 Z1779 43),Z5772,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u57 Z2940 57),Z7262,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R (R Z4044 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1146 7),Z5222,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u36 36),(R Z6194 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7503 u82 82),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z459,Z4427,Z459,Z459⟩,⟨Z1359,Z5402,Z1359,Z1359⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,(R Z7718 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z692,(R (R Z4778 u12 12) u76 76),Z692,Z692⟩,⟨Z1614,Z5518,Z1614,Z1614⟩,⟨(R (R Z2610 u82 82) u116 116),Z7001,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R Z4902 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7322 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4111,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z5289,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z6382 u82 82) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,(R (R Z7552 u82 82) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z492 u76 76),Z4583,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1481,(R Z5429 u91 91),Z1481,Z1481⟩,⟨Z2435,Z6890,Z2435,Z2435⟩,⟨Z3545,(R Z7756 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),Z5579,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2663 u116 116),Z7059,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u117 Z1053 117),Z4974,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,Z5856,Z1928,Z1928⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7408 u82 82),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4271,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R Z5321 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),(R Z6538 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨(R u126 Z1542 126),(R Z5463 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6921,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3589,(R Z7788 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4820 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7130 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),(R (R Z4857 u12 12) u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1749 100),Z5740,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u119 Z2868 119),Z7227,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z270,(R (R Z4025 u12 12) u76 76),Z270,Z270⟩,⟨Z1116,Z5055,Z1116,Z1116⟩,⟨(R u7 Z1992 7),Z6041,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7472 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4363 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z5379,Z1317,Z1317⟩,⟨Z2308,Z6742,Z2308,Z2308⟩,⟨Z3451,Z7667,Z3451,Z3451⟩⟩,⟨⟨Z657,(R (R Z4746 u12 12) u76 76),Z657,Z657⟩,⟨Z1583,(R Z5500 u91 91),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R Z4884 u12 12) u76 76),Z932,Z932⟩,⟨(R u100 Z1797 100),Z5778,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2947 57),(R Z7281 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4059,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5239,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R Z2056 u36 36),Z6270,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3320,(R (R Z7510 u82 82) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z472,Z4447,Z472,Z472⟩,⟨(R Z1364 u28 28),Z5409,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2402 43),Z6852,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3503,(R Z7734 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,Z5540,Z1633,Z1633⟩,⟨Z2617,Z7016,Z2617,Z2617⟩,Z3690⟩⟩,⟨⟨⟨Z88,(R Z3914 u91 91),Z88,Z88⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z4947,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R Z1894 u53 53),Z5831,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7337,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4195 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5301,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2145,Z6425,Z2145,Z2145⟩,⟨Z3355,(R Z7561 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u12 12),Z4623,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1490,(R Z5436 u91 91),Z1490,Z1490⟩,⟨(R Z2449 u107 107),Z6894,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,(R (R Z7766 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7075,Z2677,Z2677⟩,Z3733⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z3995 u12 12) u76 76),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u117 Z1062 117),Z4988,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5866,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7420,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4288,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5332,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2198 43),(R (R Z6550 u28 28) u104 104),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3413,(R Z7603 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨Z1547,(R Z5471 u91 91),Z1547,Z1547⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6930 u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3595,(R Z7794 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z787,(R (R Z4825 u12 12) u76 76),Z787,Z787⟩,⟨Z1706,Z5637,Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7141,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R (R Z4832 u12 12) u76 76),Z800,Z800⟩,⟨Z1730,Z5644,Z1730,Z1730⟩,⟨(R u119 (R u117 Z2853 117) 119),Z7179,(R u119 (R u117 Z2853 117) 119),(R u119 (R u117 Z2853 117) 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4005 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5016,Z1077,Z1077⟩,⟨Z1969,Z5986,Z1969,Z1969⟩,⟨Z3071,(R Z7444 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4308,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z5342,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2243 43),(R Z6634 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3424,(R Z7633 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z638,Z4732,Z638,Z638⟩,⟨Z1558,(R Z5486 u91 91),Z1558,Z1558⟩,⟨(R u57 Z2515 57),(R Z6950 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R Z7843 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4863 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),Z5750,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),(R Z7248 u28 28),(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4031 u12 12) u76 76),Z290,Z290⟩,⟨(R Z1128 u82 82),(R Z5211 u91 91),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u71 Z2021 71),(R Z6081 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7484 u116 116),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4379,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u82 82),Z5392,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6800 u82 82),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7683 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z679,(R (R (R Z4769 u12 12) u76 76) u91 91),Z679,Z679⟩,⟨(R Z1600 u91 91),(R Z5508 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2570,Z6986,Z2570,Z2570⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z4891 u12 12) u76 76),Z943,Z943⟩,⟨(R u100 Z1859 100),Z5788,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2953 121),Z7298,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4079,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5246,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6326,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3326,(R (R Z7520 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z485,Z4531,Z485,Z485⟩,⟨Z1447,(R Z5420 u91 91),Z1447,Z1447⟩,⟨(R u43 Z2408 43),Z6871,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3522,(R (R Z7739 u28 28) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4791 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5550,Z1640,Z1640⟩,⟨(R u119 Z2651 119),Z7037,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3982 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z4956 u91 91),Z1025,Z1025⟩,⟨(R u117 Z1903 117),Z5840,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7367,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4243,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),Z5310,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2162 u46 46),(R Z6494 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4651,Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5442 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2459,(R Z6899 u116 116),Z2459,Z2459⟩,⟨Z3568,Z7779,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),Z5612,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u119 (R u117 Z2749 117) 119),(R Z7089 u82 82),(R u119 (R u117 Z2749 117) 119),(R u119 (R u117 Z2749 117) 119)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R (R Z4837 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1736 u36 36),Z5651,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u119 Z2858 119),(R Z7192 u28 28),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4012 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),Z5033,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1975 u110 110),Z6005,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7455,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4328 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5349,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6662,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3430,Z7639,Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R Z4737 u12 12) u76 76),Z647,Z647⟩,⟨Z1565,(R Z5491 u91 91),Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z6959,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z859 u82 82),(R (R Z4876 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u119 Z2908 119),Z7258,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z294,(R (R Z4040 u12 12) u76 76),Z294,Z294⟩,⟨(R u7 Z1137 7),(R Z5219 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,(R Z6130 u28 28),Z2033,Z2033⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7495 u82 82),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z447,Z4415,Z447,Z447⟩,⟨Z1353,Z5397,Z1353,Z1353⟩,⟨Z2336,Z6823,Z2336,Z2336⟩,⟨Z3475,Z7706,Z3475,Z3475⟩⟩,⟨⟨Z686,(R (R Z4774 u12 12) u76 76),Z686,Z686⟩,⟨(R Z1604 u91 91),Z5514,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2585 u54 54),(R Z6993 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u91 91),(R (R Z4896 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5821,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2961 121),(R Z7309 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4095,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,Z5275,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R (R Z6362 u28 28) u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,(R Z7535 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z489 u76 76),Z4560,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5425 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,(R Z6887 u82 82),Z2425,Z2425⟩,⟨Z3531,(R Z7751 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4796 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5575,Z1649,Z1649⟩,⟨(R u119 Z2657 119),(R Z7054 u82 82),(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1047 u53 53),(R Z4963 u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1919,Z5851,Z1919,Z1919⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7386 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4256 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5316 u91 91),Z1223,Z1223⟩,⟨(R Z2183 u110 110),(R Z6514 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z615,Z4671,Z615,Z615⟩,⟨(R u126 Z1536 126),(R Z5459 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6918 u82 82),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3574,Z7784,Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z4816 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7112,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z4853 u12 12) u76 76),Z811,Z811⟩,⟨(R u100 Z1741 100),Z5716,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u119 (R u117 Z2864 117) 119),(R Z7209 u82 82),(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩⟩,⟨⟨Z267,(R (R Z4022 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z5044,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z6022 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7459 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4344 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5375,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u100 Z2285 100),Z6713,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3446,Z7656,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4743 u12 12) u76 76),Z652,Z652⟩,⟨Z1578,(R Z5496 u91 91),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6972 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R Z4881 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u43 Z1782 43),Z5774,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u57 Z2941 57),(R Z7263 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R (R Z4046 u12 12) u76 76),Z298,Z298⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u36 36),Z6210,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3317,(R Z7505 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z460,Z4431,Z460,Z460⟩,⟨Z1360,Z5403,Z1360,Z1360⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6845 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z7720,Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R Z4781 u12 12) u76 76),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u82 82),Z7003,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z4903 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z5827,Z1873,Z1873⟩,⟨Z2965,Z7326,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z325 71),Z4115,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,Z5290,Z1206,Z1206⟩,⟨(R Z2131 u107 107),(R (R Z6394 u82 82) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3351,(R Z7553 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z493,Z4584,Z493,Z493⟩,⟨Z1484,(R Z5432 u91 91),Z1484,Z1484⟩,⟨Z2437,(R Z6891 u28 28),Z2437,Z2437⟩,⟨Z3546,(R (R Z7757 u28 28) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z5580,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2667,Z7062,Z2667,Z2667⟩,Z3722⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z3991 u12 12) u76 76) u91 91),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1054,Z4976,Z1054,Z1054⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z7413 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4275,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5322 u91 91),Z1228,Z1228⟩,⟨(R u43 Z2194 43),(R Z6542 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,(R (R Z7595 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z623,Z4688,Z623,Z623⟩,⟨(R u126 Z1544 126),(R Z5467 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2487,(R Z6922 u28 28),Z2487,Z2487⟩,⟨Z3591,(R (R Z7789 u104 104) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4821 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7131 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4858 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),Z5741,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u119 Z2869 119),Z7232,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z286,(R (R Z4026 u12 12) u76 76),Z286,Z286⟩,⟨Z1118,Z5202,Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6046 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7474 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,Z5380,Z1320,Z1320⟩,⟨Z2310,Z6758,Z2310,Z2310⟩,⟨Z3454,(R Z7673 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z663,(R (R Z4748 u12 12) u76 76),Z663,Z663⟩,⟨Z1588,(R Z5501 u91 91),Z1588,Z1588⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R Z4886 u12 12) u76 76),Z935,Z935⟩,⟨(R Z1817 u107 107),Z5780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7288 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5240,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6273 u104 104),Z2083,Z2083⟩,⟨Z3321,(R (R Z7512 u28 28) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z473,Z4459,Z473,Z473⟩,⟨(R u84 Z1431 84),Z5410,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,(R Z6854 u116 116),Z2403,Z2403⟩,⟨Z3505,(R Z7735 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4785 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,Z5541,Z1634,Z1634⟩,⟨Z2623,(R Z7022 u104 104),Z2623,Z2623⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3966,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4949,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R Z1897 u53 53),Z5835,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7347,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,Z5302,Z1210,Z1210⟩,⟨Z2151,Z6426,Z2151,Z2151⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4624,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1495 u125 125),(R Z5437 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2450 u107 107),Z6895,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3551,Z7772,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5601,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7076,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3735⟩⟩,⟨⟨⟨Z194,(R (R Z3996 u12 12) u76 76),Z194,Z194⟩,⟨(R u117 Z1064 117),Z4989,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5867,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),Z7428,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4291,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5334,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2207 43),(R Z6554 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3415,(R Z7618 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z631,Z4723,Z631,Z631⟩,⟨Z1553,(R Z5472 u91 91),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u128 128),Z6934,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3596,(R Z7818 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z788,(R (R Z4827 u12 12) u76 76),Z788,Z788⟩,⟨Z1712,Z5638,Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z7158 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34119 ok34119)
