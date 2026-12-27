import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470088732) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 7379517383576880857140) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 134702523695130) (lf 35738356211743) (lf 35738356211743)) (node (lf 4353927054535982596166) (lf 999890383050244134) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 13490069641) (lf 105558888153099) (lf 13490069641) (lf 13490069641)) (node (lf 12282290339) (lf 1026920777310191670) (lf 12282290339) (lf 12282290339)) (node (lf 954875284611940484) (lf 5682227753418909384712) (lf 954875284611940484) (lf 954875284611940484)) (lf 62129856913457)) (node (node (lf 10805715085) (lf 1106026) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 9150539935839179931724) (lf 4228243495) (lf 4228243495)) (node (lf 129756131049612) (lf 7969885227341442498568) (lf 129756131049612) (lf 129756131049612)) (lf 2007277)) (node (node (lf 14563942549) (lf 8412670146501176623132) (lf 14563942549) (lf 14563942549)) (node (lf 65424633159703) (lf 126459138850916) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 720657309608706068) (lf 66526426882133) (lf 66526426882133)) (lf 3211559))) (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 9150503893848021368884) (lf 12953329809) (lf 12953329809)) (node (lf 4362584112) (lf 1103478676869480486) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755045) (lf 1071957878195994672) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1026930675532202056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 954868679890862144) (lf 11879620745) (lf 11879620745)) (node (lf 127007486173379) (lf 5682272789415183171592) (lf 127007486173379) (lf 127007486173379)) (lf 811091)) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 1080980466318360660) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 6124985642184786214924) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 1117019159479009382) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033282596890) (lf 8191210135125922136086) (lf 50033282596890) (lf 50033282596890)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 9150566944242804670516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595480224) (lf 134701986218032) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 60480320978986) (lf 118759604551760) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 647179) (lf 14227767307) (lf 647179) (lf 647179)) (node (lf 11611234467) (lf 954873077937373256) (lf 11611234467) (lf 11611234467)) (node (lf 57730333745161) (lf 6051252706886319079432) (lf 57730333745161) (lf 57730333745161)) (lf 2007269)) (node (node (lf 117108525670547) (lf 774704904928591900) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 9150621005030519259220) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 7453205258689818394636) (lf 5839151171) (lf 5839151171)) (lf 3293453)) (node (node (lf 15944663597068) (lf 7822239236948668891180) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526453) (lf 1103503963624030216) (lf 12953526453) (lf 12953526453)) (node (lf 12913148743045081579550) (lf 891800692518862880) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342673))) (node (node (node (lf 319495) (lf 900819985864507403) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 105565330604086) (lf 15369347237) (lf 15369347237)) (node (lf 14295834819) (lf 1103512763877933126) (lf 14295834819) (lf 14295834819)) (node (lf 7449960551) (lf 108858631127110) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433759) (lf 131950724382806) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 131954818023496) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 7305676339897124077576) (lf 120410282221763) (lf 120410282221763)) (lf 16577781943)) (node (node (lf 10671546515) (lf 8412535038512355262492) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 1117019159478976598) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 8781442889593360089100) (lf 14295916693) (lf 14295916693)) (lf 3326231)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 104466222563482) (lf 1103512759985618956) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007363) (lf 90166933454884) (lf 15504007363) (lf 15504007363)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 1035913685531148316) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 8412535051706494795828) (lf 35736342732817) (lf 35736342732817)) (node (lf 4228309023) (lf 1103478676466827296) (lf 4228309023) (lf 4228309023)) (node (lf 127008828350631) (lf 828759099868315690) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 221195) (lf 1026926277485690944) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 9150566945342316298294) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964864132) (lf 6493884492663606050824) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 62129789796400)) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 119860458373196) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 909801896888844296) (lf 6376005711) (lf 6376005711)) (lf 7986864223)) (node (node (lf 12416458889) (lf 981870486714236956) (lf 12416458889) (lf 12416458889)) (node (lf 101717107957927) (lf 15435907174) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486494280) (lf 891794095449096212) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3326247))) (node (node (node (lf 1335431) (lf 94567328989228) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 954862084163272756) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 1103500667102363686) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755017) (lf 96764003221552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 954875280517398604) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 9150539929242110165056) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177416278150) (lf 7453160220494521352200) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 131948912394251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 8855419056655101018196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418129) (lf 7010429357724455305228) (lf 62127843418129) (lf 62127843418129)) (lf 3293443)) (node (node (lf 10537361555) (lf 1035913683316555804) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 1103463281693196296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 7305631313796454940698) (lf 122610245001371) (lf 122610245001371)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1026919680415924276) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 131953475846196) (lf 29140078338053) (lf 29140078338053)) (node (lf 5570617411) (lf 134703463465030) (lf 5570617411) (lf 5570617411)) (node (lf 16175177933) (lf 999917876880851032) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590002182) (lf 116555346771979) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8855392028460266979400) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270217) (lf 720650714149552136) (lf 14564270217) (lf 14564270217)) (lf 991351)) (node (node (lf 14295474325) (lf 7527082315773431414812) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607889) (lf 14630469718) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 7453223273088327909388) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 103914654638235) (lf 105564659515436) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 1103464381473275916) (lf 16711622837) (lf 16711622837)) (node (lf 122610177917086) (lf 828755800930730020) (lf 122610177917086) (lf 122610177917086)) (lf 3342681))) (node (node (node (lf 1368199) (lf 100064618528822) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 8412616117599299239990) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674947) (lf 134704670638160) (lf 15369674947) (lf 15369674947)) (node (lf 7449927727) (lf 8781650087062056714310) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 14630838362) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 8855464086054305038408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981897982156300426) (lf 855785093397463048) (lf 981897982156300426) (lf 981897982156300426)) (lf 8121139304)) (node (node (lf 10805764245) (lf 7822284264148849655836) (lf 10805764245) (lf 10805764245)) (node (lf 3557179428) (lf 125358956118106) (lf 3557179428) (lf 3557179428)) (node (lf 52232775721031) (lf 7453340366678639755276) (lf 52232775721031) (lf 52232775721031)) (lf 3277083)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 1581245) (lf 1103486372243030036) (lf 1581245) (lf 1581245)) (node (lf 6980149346) (lf 855785095410728998) (lf 6980149346) (lf 6980149346)) (lf 98965106622475)))) (node (node (node (node (lf 548875) (lf 1116978477548142603) (lf 548875) (lf 548875)) (node (lf 1297071879269629968) (lf 8412580087702768582708) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953575583) (lf 134700912672800) (lf 12953575583) (lf 12953575583)) (node (lf 135805189808295) (lf 8781442906086034505770) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 1080969473014235200) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 630578721601978376) (lf 47834058006599) (lf 47834058006599)) (lf 1153054011731837104)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 131955086458956) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 74773770665992) (lf 7449731147) (lf 7449731147)) (lf 7919616062)) (node (node (lf 828750302433935496) (lf 1116978477548617756) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 8191048005539336503318) (lf 16711885001) (lf 16711885001)) (lf 3309867))) (node (node (node (lf 1597579) (lf 819754097556504628) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 1026919677798563892) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 1103478677137915946) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642313) (lf 1071961177267748926) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 112157300195339) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882259080) (lf 12885770304) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 675614717875765256) (lf 57729796874311) (lf 57729796874311)) (lf 2023651)) (node (node (lf 29139004465157) (lf 1117024657037197319) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460911) (lf 131955623329876) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540187664) (lf 7969660049559096819724) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211529)) (node (node (lf 14698143899) (lf 7379508371979579588652) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 1103475376321282056) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 828753601236353050) (lf 122060489179290) (lf 122060489179290)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 98965375500340) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 8855464075059188760628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 16443179112) (lf 1728707) (lf 1728707)) (node (lf 15906480301) (lf 1071978769453793374) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 119860189937736) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829040083011) (lf 6272640657369000624136) (lf 58829040083011) (lf 58829040083011)) (lf 974951)) (node (node (lf 117110136348821) (lf 8486313007608072929308) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 868438) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 828755799320117260) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195157)) (node (node (lf 846764701413228692) (lf 112161729380396) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2039993) (lf 1103473177566429196) (lf 2039993) (lf 2039993)) (node (lf 6913040483) (lf 7010555471708161441828) (lf 6913040483) (lf 6913040483)) (lf 3342687))) (node (node (node (lf 9740205138888510980100) (lf 1026920779927552054) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 7822338321638029361206) (lf 1368103) (lf 1368103)) (node (lf 15369674953) (lf 1103503968992739416) (lf 15369674953) (lf 15369674953)) (node (lf 131957436235982) (lf 118754235842640) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 1117012563684425818) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 9150620998433449492552) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 101164197412872) (lf 44535388921869) (lf 44535388921869)) (lf 1153058410315284696)) (node (node (lf 10805764233) (lf 109961632350236) (lf 10805764233) (lf 10805764233)) (node (lf 9002857885867424759972) (lf 136354072559706) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 909804095912099852) (lf 47834326425623) (lf 47834326425623)) (lf 3211553)) (node (node (lf 10805829783) (lf 11543593004) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 1103503964429336596) (lf 12953559221) (lf 12953559221)) (node (lf 15369789605) (lf 972878685722574886) (lf 15369789605) (lf 15369789605)) (lf 810733698323546123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306286599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 8486403092794760036404) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 134701180911652) (lf 12819292319) (lf 12819292319)) (node (lf 1108012517094375590) (lf 891806190077001770) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42333143932933) (lf 954873081494143048) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416589991) (lf 9150666024534118629430) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 7305577260705321746440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 140753663525040)) (node (node (lf 10403094675) (lf 125351439925259) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9150666036628746534988) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (lf 17248952513)) (node (node (lf 972878685320429704) (lf 125354795368476) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642841239) (lf 9150621013826612281444) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 972878684648833046) (lf 52232909840411) (lf 52232909840411)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 900818890849321012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 134701583761450) (lf 141300197630113) (lf 141300197630113)) (node (lf 61030076801099) (lf 108864000032838) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7527046286980775231620) (lf 1117004865827602443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10994466657705893576714) (lf 9150611986836148224064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259986953) (lf 6272586614173472079880) (lf 57729259986953) (lf 57729259986953)) (lf 1859763)) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 8855464092651374805076) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (lf 3326217)) (node (node (lf 18143888236565) (lf 8412526040109193527340) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515703) (lf 1103490769484300296) (lf 1515703) (lf 1515703)) (node (lf 52232909938767) (lf 891797395594592282) (lf 52232909938767) (lf 52232909938767)) (lf 3211601))) (node (node (node (lf 1351813) (lf 1116991672963498036) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 1080962874132480052) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 134703462613062) (lf 15235342531) (lf 15235342531)) (node (lf 7584211051) (lf 8191246185913173721150) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695883) (lf 1138774) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 9150566955237920948296) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 747672310303211528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798647)) (node (node (lf 47832447049751) (lf 7527091322972686172188) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 125351439925334) (lf 12148170899) (lf 12148170899)) (node (lf 48384216547348) (lf 828759097855049740) (lf 48384216547348) (lf 48384216547348)) (lf 3211543)) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 12819259547) (lf 1103490769752735756) (lf 12819259547) (lf 12819259547)) (node (lf 7181459491) (lf 101166076461092) (lf 7181459491) (lf 7181459491)) (lf 3285391))) (node (node (node (lf 1122437) (lf 900825487650652224) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 8412670160794827784246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295867525) (lf 1103512765488545886) (lf 14295867525) (lf 14295867525)) (node (lf 1080995317645164718) (lf 1071978764487688286) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 116561923440716) (lf 7449485359) (lf 7449485359)) (node (lf 5369339916) (lf 8191210127429340741640) (lf 5369339916) (lf 5369339916)) (lf 1153058410180837560)) (node (node (lf 14563860617) (lf 8412634117704157593628) (lf 14563860617) (lf 14563860617)) (node (lf 9002857885867424645268) (lf 9150621008329054142554) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 4353854988144777773126) (lf 7453178241490100633620) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195173)) (node (node (lf 12819095707) (lf 9150611975841031946284) (lf 12819095707) (lf 12819095707)) (node (lf 12685058205) (lf 1103500666028621846) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616103) (lf 891803991053746214) (lf 61029942616103) (lf 61029942616103)) (lf 864776894657298443))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 7822239241346715402292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592311) (lf 1103492969715548186) (lf 4362592311) (lf 4362592311)) (node (lf 4353927054535982596134) (lf 91266445082662) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1646729) (lf 981890277923356683) (lf 1646729) (lf 1646729)) (node (lf 15503515811) (lf 1116992771199778870) (lf 15503515811) (lf 15503515811)) (node (lf 1026932878649868420) (lf 5903588682303826657288) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 62129856716849)) (node (node (lf 11879456909) (lf 868363) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 13690912844) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 8191246156226359771144) (lf 1695823) (lf 1695823)) (lf 2007229)) (node (node (lf 12416360585) (lf 8486457122796149047324) (lf 12416360585) (lf 12416360585)) (node (lf 531458844581576742) (lf 15301689444) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526426882121) (lf 828753600833699860) (lf 66526426882121) (lf 66526426882121)) (lf 3227943))) (node (node (node (lf 1597573) (lf 1035922479140667399) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 954862082821095476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362584096) (lf 134702523793446) (lf 4362584096) (lf 4362584096)) (node (lf 57731273498697) (lf 7305766433879904206896) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 1035937874786959432) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416491657) (lf 116561118134336) (lf 12416491657) (lf 12416491657)) (node (lf 927851487757353094) (lf 6272568599774962565128) (lf 927851487757353094) (lf 927851487757353094)) (lf 811059)) (node (node (lf 14161207443) (lf 126453166194790) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 1117009263874195540) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 6272559594774731063308) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 10404368998033136959498) (lf 8486529180390187106332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7010591510958326464662) (lf 9150666050922397696102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 423388398255423514) (lf 891795194960723990) (lf 423388398255423514) (lf 423388398255423514)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 12080734260) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 1103500667773452336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 60480320782378) (lf 122058139484240) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 385055) (lf 14228217940) (lf 385055) (lf 385055)) (node (lf 11745452195) (lf 116561655005256) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 7305631303900850290696) (lf 14564270279) (lf 14564270279)) (lf 2007253)) (node (node (lf 117110136283283) (lf 9150359765465805717532) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 1080980466318524500) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 720652911562194956) (lf 5839151123) (lf 5839151123)) (lf 3326221)) (node (node (lf 17594132365324) (lf 100067101294636) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184565) (lf 134699302060040) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967062734) (lf 891800694129475616) (lf 14967062734) (lf 14967062734)) (lf 3178841))) (node (node (node (lf 581639) (lf 900819990360948790) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 7527172402059630149686) (lf 12148056197) (lf 12148056197)) (node (lf 15369576643) (lf 134703731048522) (lf 15369576643) (lf 15369576643)) (node (lf 7449960527) (lf 8191327255104513048646) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695903) (lf 136347495612423) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416439491) (lf 7453250292487068925960) (lf 120410416439491) (lf 120410416439491)) (lf 136356019617974)) (node (node (lf 12282159251) (lf 819740901202378780) (lf 12282159251) (lf 12282159251)) (node (lf 1466515) (lf 131948912394326) (lf 1466515) (lf 1466515)) (node (lf 14564368533) (lf 909828289194442764) (lf 14564368533) (lf 14564368533)) (lf 3162395)) (node (node (lf 2080595991) (lf 11543429164) (lf 2080595991) (lf 2080595991)) (node (lf 104466222497946) (lf 1103472078591655956) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504007331) (lf 828755801064947750) (lf 15504007331) (lf 15504007331)) (lf 3219847)))) (node (node (node (node (lf 155655) (lf 85769020735499) (lf 155655) (lf 155655)) (node (lf 10625612834976808796176) (lf 9150404814656219037748) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 11732417495893667069982) (lf 134702523744288) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805726941383) (lf 7010555475006696325162) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 352267) (lf 1035933476472012864) (lf 352267) (lf 352267)) (node (lf 127005338427555) (lf 125356540198966) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 828739306377019400) (lf 1630279) (lf 1630279)) (lf 62129789599792)) (node (node (lf 792721505079361672) (lf 16107044875) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 125358016593996) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8191264170624869285896) (lf 7449747535) (lf 7449747535)) (lf 7449862207)) (node (node (lf 14563942537) (lf 10469687324) (lf 14563942537) (lf 14563942537)) (node (lf 101717107957911) (lf 131956831289446) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3162411))) (node (node (node (lf 1597575) (lf 1080958477897957420) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8855392017465150701620) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421857) (lf 1103503965637296166) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642341) (lf 104465953325118) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 112159514869836) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 12885606464) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177349128326) (lf 675614716265152520) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007267)) (node (node (lf 1220629) (lf 131950724382826) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 125358553464916) (lf 11879702701) (lf 11879702701)) (node (lf 12396576851988690042896) (lf 7305577262904345001996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3318163)) (node (node (lf 120407060603027) (lf 1080949679992946716) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 7453205266386399789082) (lf 120410684874907) (lf 120410684874907)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 1035926879670681652) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 136351522422836) (lf 55528894341157) (lf 55528894341157)) (node (lf 441397848425676867) (lf 16443179088) (lf 441397848425676867) (lf 441397848425676867)) (node (lf 16175177901) (lf 118759604682840) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 116557561544788) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 9150539933640156676168) (lf 26941055131661) (lf 26941055131661)) (node (lf 118760746303624) (lf 6493992579054663139336) (lf 118760746303624) (lf 118760746303624)) (lf 8121147495)) (node (node (lf 14295408773) (lf 7822230220953321111580) (lf 14295408773) (lf 14295408773)) (node (lf 8855301943827497320592) (lf 1080983764853276758) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 738667310071709708) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 86322065875085) (lf 109962706092076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581241) (lf 1103466580496564236) (lf 1581241) (lf 1581241)) (node (lf 14966964382) (lf 7010528450110397169700) (lf 14966964382) (lf 14966964382)) (lf 3162463))) (node (node (node (lf 1630343) (lf 12214255623) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 8486403093894271664182) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295867593) (lf 134705073340496) (lf 14295867593) (lf 14295867593)) (node (lf 110620845065368920025317422) (lf 111057654382666) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 14630469643) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 9150611991234194735176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981896882577490058) (lf 891813890416492552) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121139288)) (node (node (lf 10134659209) (lf 105563585773596) (lf 10134659209) (lf 10134659209)) (node (lf 3557179412) (lf 126458467762266) (lf 3557179412) (lf 3557179412)) (node (lf 52232775720983) (lf 891789697402585100) (lf 52232775720983) (lf 52232775720983)) (lf 3293467)) (node (node (lf 6375596055) (lf 9150566939844758159404) (lf 6375596055) (lf 6375596055)) (node (lf 1548469) (lf 1103490770289606676) (lf 1548469) (lf 1548469)) (node (lf 57181383442468) (lf 891813892429758502) (lf 57181383442468) (lf 57181383442468)) (lf 116557292929035)))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 286739) (lf 286739)) (node (lf 1297071879269613584) (lf 8486367063997741006900) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 106115691372719) (lf 1103475378200330276) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846534) (lf 101166478917674) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 1116998270033264704) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 136351656640566) (lf 11879637157) (lf 11879637157)) (node (lf 56630687899719) (lf 5534689829625983565832) (lf 56630687899719) (lf 56630687899719)) (lf 132507124990128)) (node (node (lf 5570207763) (lf 16643981323) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 136353133035596) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 8191327221019652587528) (lf 6375989319) (lf 6375989319)) (lf 7382745150)) (node (node (lf 972865490509791368) (lf 119857237147676) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802102669479) (lf 136355548954736) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006204616) (lf 828753600967917590) (lf 136354006204616) (lf 136354006204616)) (lf 3178801))) (node (node (node (lf 1335443) (lf 864790088797028363) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 98963160743988) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1103490771766001706) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282160193960349040712) (lf 108863999836230) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6346382602072256233604) (lf 112159515033676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 131954281152576) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 5903651732698609958920) (lf 44535120453641) (lf 44535120453641)) (lf 2023635)) (node (node (lf 46732801187861) (lf 1117024657037197323) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 136353669906516) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226405969936) (lf 8191020978444014092300) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3227913)) (node (node (lf 14698111123) (lf 7527082324569524437036) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 1103478674856214536) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 101165405175834) (lf 120410617757850) (lf 120410617757850)) (lf 3260747))) (node (node (node (lf 1155205) (lf 1080962874132037643) (lf 1155205) (lf 1155205)) (node (lf 11611185315) (lf 9150611980239078457396) (lf 11611185315) (lf 11611185315)) (node (lf 1859779) (lf 134706147819630) (lf 1859779) (lf 1859779)) (node (lf 1080994217999302828) (lf 130854232637544) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695889) (lf 1117009263874179083) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 8486484168583169130568) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979623499) (lf 828753600028393480) (lf 58829979623499) (lf 58829979623499)) (lf 974935)) (node (node (lf 117110136283269) (lf 810733701947621404) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 16107044950) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 7010528436916257636364) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 846764701413228684) (lf 8486421102795223040044) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685041819) (lf 1103475376589717516) (lf 12685041819) (lf 12685041819)) (node (lf 7181475939) (lf 792723701350400036) (lf 7181475939) (lf 7181475939)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 1035927978913873974) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 112162400469046) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295834757) (lf 134704670769240) (lf 14295834757) (lf 14295834757)) (node (lf 131957436235950) (lf 122052770775120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731785) (lf 15301640199) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1080973869248757832) (lf 3288719403) (lf 3288719403)) (node (lf 5369339978) (lf 1071957875511640072) (lf 5369339978) (lf 5369339978)) (lf 1153058410315284664)) (node (node (lf 12416458903) (lf 8486403079600620503068) (lf 12416458903) (lf 12416458903)) (node (lf 9002857885867424759956) (lf 1026940568922259546) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 999876089399083020) (lf 65427317907527) (lf 65427317907527)) (lf 3244321)) (node (node (lf 12819112095) (lf 131952938975276) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 134700107366420) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820260004) (lf 999900283486847014) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 810733704162213916)))) (node (node (node (node (lf 1106053) (lf 900814492802809900) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 7822338320538517733428) (lf 10805813393) (lf 10805813393)) (node (lf 864796144030826654) (lf 1103500666968145956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720617126) (lf 891806191687614506) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 13422362631) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 109964048269376) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 666607517010395144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974947)) (node (node (lf 12013707411) (lf 1080989262411497483) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 14227783764) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (lf 141303889133760)) (node (node (lf 972878685320413320) (lf 126454307012636) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642742935) (lf 1080989262411546724) (lf 105015642742935) (lf 105015642742935)) (node (lf 51683154083914) (lf 999900282413105174) (lf 51683154083914) (lf 51683154083914)) (lf 3326257))) (node (node (node (lf 1089541) (lf 918833289358835764) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8412697181293080428596) (lf 12013854883) (lf 12013854883)) (node (lf 7121298999747529801888) (lf 134702523875376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61030076604459) (lf 1071965575314260038) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 1117004867103031372) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 112163608428616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 7010456377123196321800) (lf 57730333810761) (lf 57730333810761)) (lf 1728691)) (node (node (lf 12147925139) (lf 94568469331996) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 9150611997831264501844) (lf 16174686381) (lf 16174686381)) (node (lf 5704933443) (lf 7453178237092054122508) (lf 5704933443) (lf 5704933443)) (lf 3178765)) (node (node (lf 18143888236557) (lf 810742498040643628) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1103492968507588616) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 828753601639006240) (lf 6376087639) (lf 6376087639)) (lf 3244369))) (node (node (node (lf 1105927) (lf 864791193341919286) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 1116991671688314932) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1103500669249847366) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 909835983359918150) (lf 7584211047) (lf 7584211047))) (node (node (lf 1302663) (lf 126452897726550) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 125357748158536) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 7969741112153366380552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575)) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499315) (lf 1080989262411497558) (lf 1499315) (lf 1499315)) (node (lf 5704925204) (lf 7010555458514021908492) (lf 5704925204) (lf 5704925204)) (lf 3227927)) (node (node (lf 2214846491) (lf 8412670155297269645356) (lf 2214846491) (lf 2214846491)) (node (lf 12819194011) (lf 134699570298892) (lf 12819194011) (lf 12819194011)) (node (lf 15504023779) (lf 1071957877390688292) (lf 15504023779) (lf 15504023779)) (lf 3309935))) (node (node (node (lf 13490004101) (lf 900825487919087680) (lf 13490004101) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 954863183674900534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369609349) (lf 134706147213416) (lf 15369609349) (lf 15369609349)) (lf 131407076245678)) (node (node (lf 5436088337) (lf 15436144742) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 8412670172889455689804) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 8781505937789120135176) (lf 13758980237) (lf 13758980237)) (lf 2105589)) (node (node (lf 14564139159) (lf 8486421093999130017820) (lf 14564139159) (lf 14564139159)) (node (lf 1499191) (lf 1080983764853407834) (lf 1499191) (lf 1499191)) (node (lf 4353854988144777773078) (lf 693635711844433940) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227941)) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 12684992669) (lf 1103503964563554326) (lf 12684992669) (lf 12684992669)) (node (lf 57731273252903) (lf 8191246172719034187814) (lf 57731273252903) (lf 57731273252903)) (lf 900805696441352220))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8043600170231632674868) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 1103503964831989786) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 999890383721447462) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 119858981978166) (lf 12282355879) (lf 12282355879)) (node (lf 1026937276696379524) (lf 6051162634893771505672) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 62129454063665)) (node (node (lf 10805715081) (lf 1138794) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1080976068271849548) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 891787499989942280) (lf 5436465227) (lf 5436465227)) (lf 1941693)) (node (node (lf 14563844233) (lf 954848890023739420) (lf 14563844233) (lf 14563844233)) (node (lf 531458844581576726) (lf 131956697071716) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426865737) (lf 101165002522644) (lf 66526426865737) (lf 66526426865737)) (lf 3260711))) (node (node (node (lf 1138823) (lf 1035922481624170540) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 35738289045536) (lf 1103490771497566246) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642343) (lf 891809488611885104) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95117487743109) (lf 109960491778120) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589961) (lf 8412670166292385923136) (lf 12416589961) (lf 12416589961)) (node (lf 8486430125394151096454) (lf 7010438362724686807048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 679987)) (node (node (lf 12013756563) (lf 1080990363735162982) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 119860995244116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978770998051014) (lf 6493920523659648335884) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3252619)) (node (node (lf 10671595675) (lf 1026906484061798428) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925158) (lf 1117024657037197418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 891795196571336726) (lf 122610245066955) (lf 122610245066955)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 1026919680147488820) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 126455917625396) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602263833815416992) (lf 134701986414640) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 58830449360938) (lf 12348883024) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 647199) (lf 1026937269984591883) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 8486457146985404858440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13490512009) (lf 720650712538939400) (lf 13490512009) (lf 13490512009)) (lf 2007221)) (node (node (lf 10537312389) (lf 6715425576528734748700) (lf 10537312389) (lf 10537312389)) (node (lf 16174817457) (lf 1117009263874359380) (lf 16174817457) (lf 16174817457)) (node (lf 6107586627) (lf 828752500785184780) (lf 6107586627) (lf 6107586627)) (lf 3162383)) (node (node (lf 88521223397525) (lf 7379562415175108132908) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515701) (lf 1103512759717183496) (lf 1515701) (lf 1515701)) (node (lf 122610177917086) (lf 87967910199328) (lf 122610177917086) (lf 122610177917086)) (lf 3227993))) (node (node (node (lf 1122439) (lf 918834388870463542) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 900819986804178998) (lf 15369412773) (lf 15369412773)) (node (lf 14295867587) (lf 1103503968053215306) (lf 14295867587) (lf 14295867587)) (node (lf 7449960495) (lf 972886378143219782) (lf 7449960495) (lf 7449960495))) (node (node (lf 1695919) (lf 136348502523990) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8486529204579442917448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 8191120055436793167880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039929)) (node (node (lf 12282224791) (lf 9150404801462079504412) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 136347495776342) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109332) (lf 101164465651724) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195163)) (node (node (lf 4228112411) (lf 94565114232876) (lf 4228112411) (lf 4228112411)) (node (lf 103366039781530) (lf 1103473178103300116) (lf 103366039781530) (lf 103366039781530)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 85770966892555)))) (node (node (node (node (lf 155659) (lf 1080949679992307723) (lf 155659) (lf 155659)) (node (lf 1297054836638056464) (lf 7379562419573154644020) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12953575607) (lf 1103500666699710496) (lf 12953575607) (lf 12953575607)) (node (lf 135805726941351) (lf 7305703380186586021930) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 614411) (lf 1035933476740448320) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (node (lf 47833655337027) (lf 630578719991365640) (lf 47833655337027) (lf 47833655337027)) (lf 141303419363505)) (node (node (lf 1204243) (lf 16107266160) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 972852292208951304) (lf 5302214727) (lf 5302214727)) (lf 7919747166)) (node (node (lf 14564139169) (lf 1026906483659030556) (lf 14564139169) (lf 14564139169)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 81370840432660) (lf 14564368585) (lf 14564368585)) (lf 3195179))) (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 1204363) (lf 1204363)) (node (lf 3422871587) (lf 9150539922645040398388) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 134701315325990) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454227529) (lf 999903583229689918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95118293049477) (lf 13691314252) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 119859653066816) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646665) (lf 7969669054559328321544) (lf 1646665) (lf 1646665)) (lf 2007251)) (node (node (lf 29139004465171) (lf 136347495776267) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901283135817486237712) (lf 7453151215494289850380) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3350935)) (node (node (lf 14698127515) (lf 1116978477548781596) (lf 14698127515) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 720660608143589402) (lf 122060489244874) (lf 122060489244874)) (lf 3162443))) (node (node (node (lf 1122437) (lf 98965107064884) (lf 1122437) (lf 1122437)) (node (lf 55528894275589) (lf 8486529193584326639668) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630403) (lf 134704671424600) (lf 1630403) (lf 1630403)) (node (lf 15906676941) (lf 1071975470918910040) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 1080980467862077524) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7010501413119470108680) (lf 1663051) (lf 1663051)) (lf 8121147479)) (node (node (lf 14295670933) (lf 98966515908636) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 15301640278) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 738667311682322444) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 88521223348365) (lf 8486403088396713525292) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1103469879031496716) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 765702103586127908) (lf 122610177917086) (lf 122610177917086)) (lf 3211615))) (node (node (node (lf 1122313) (lf 12214919222) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 900819988146356278) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369609417) (lf 16442523728) (lf 15369609417) (lf 15369609417)) (node (lf 132507192058063) (lf 999910174930747466) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 14630871130) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035937872572366920) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981897982089117834) (lf 909828288926007304) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121024600)) (node (node (lf 12416376981) (lf 8412580074508629049372) (lf 12416376981) (lf 12416376981)) (node (lf 3557064724) (lf 14630600794) (lf 3557064724) (lf 3557064724)) (node (lf 48934106488855) (lf 8191246158425383026700) (lf 48934106488855) (lf 48934106488855)) (lf 3326235)) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 1548461) (lf 134700107169812) (lf 1548461) (lf 1548461)) (node (lf 6778798116) (lf 909828290939273254) (lf 6778798116) (lf 6778798116)) (lf 774704900767711243)))) (node (node (node (node (lf 548883) (lf 810742500255236140) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 9150449850652492824628) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372703) (lf 1103478676735262756) (lf 106115691372703) (lf 106115691372703)) (node (lf 1108016365720846502) (lf 999900283755282474) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 918844284475113544) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 9150611981338590085174) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 5682263782215928414216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 9150611993433217990732) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 972852293282758664) (lf 7449731143) (lf 7449731143)) (lf 17249018097)) (node (node (lf 972878685320429716) (lf 981870487788011548) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135802102669463) (lf 1035953265735155812) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 891813891356016662) (lf 1794139) (lf 1794139)) (lf 3211569))) (node (node (node (lf 1597587) (lf 864790093830291508) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1080962874132316212) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 134701583564842) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605860044872) (lf 972886383511928902) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7526974222789667537028) (lf 1080976068271767563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 136352327729216) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745223) (lf 6051225685288554807304) (lf 57730333745223) (lf 57730333745223)) (lf 2023603)) (node (node (lf 10182836931262867980292) (lf 1117024658312331376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132504104607919) (lf 8486529211176512684116) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 8043492070650799079562) (lf 7822230229749414133804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 134702523547656) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 8191210137324945391642) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 1080962875944468532) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 8855473082258443518004) (lf 12148056227) (lf 12148056227)) (node (lf 13624729795) (lf 1103500668712976446) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7453376422963449479230) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1106006) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 981894677043822664) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974903)) (node (node (lf 7822230220957683957892) (lf 9150395794262824747036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 16643981398) (lf 1482931) (lf 1482931)) (node (lf 48933972369429) (lf 7453250294686092181516) (lf 48933972369429) (lf 48933972369429)) (lf 3293461)) (node (node (lf 846763051944411276) (lf 9150503889449974857772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684976283) (lf 1103478675124649996) (lf 12684976283) (lf 12684976283)) (node (lf 7181492323) (lf 8781442902787499622436) (lf 7181492323) (lf 7181492323)) (lf 3309929))) (node (node (node (lf 1188989884648439812) (lf 1035927979182309430) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 56628540203047) (lf 9150503894947532996662) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369576581) (lf 1103512765085892696) (lf 15369576581) (lf 15369576581)) (node (lf 1080995317645164718) (lf 130849266532432) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1117002666804592712) (lf 3288719399) (lf 3288719399)) (node (lf 43985633099788) (lf 7305766411889671651336) (lf 43985633099788) (lf 43985633099788)) (lf 9445854497302812229816)) (node (node (lf 14563942551) (lf 9150485866255372320796) (lf 14563942551) (lf 14563942551)) (node (lf 9002839869819446395028) (lf 8855464095949909688410) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 76972793921548) (lf 52232641372183) (lf 52232641372183)) (lf 3277089)) (node (node (lf 14966595743) (lf 136350985551916) (lf 14966595743) (lf 14966595743)) (node (lf 12953559197) (lf 1103478675795738646) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 101166210678822) (lf 1892455) (lf 1892455)) (lf 819740903148535836)))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1138821) (lf 1138821)) (node (lf 12953329821) (lf 112162266251316) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 1103503965503078436) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 999892582744703018) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 900825485704495168) (lf 12416508041) (lf 12416508041)) (node (lf 127007083520195) (lf 8191020976244990836744) (lf 127007083520195) (lf 127007083520195)) (lf 974931)) (node (node (lf 14161191059) (lf 1080989264223535204) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1026937269984608340) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 5903624713299868942348) (lf 16040714443) (lf 16040714443)) (lf 3162371)) (node (node (lf 1269787) (lf 10469851164) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 1117018059967381604) (lf 135802505322663) (lf 135802505322663)) (node (lf 51683154083866) (lf 1071957876451164182) (lf 51683154083866) (lf 51683154083866)) (lf 3309887))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 981883681927544884) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 1103490772168654896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 58830516477995) (lf 111063023091786) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (node (lf 10994736874783047434250) (lf 8486421118188385828936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933703852041) (lf 7305604282303086018568) (lf 48933703852041) (lf 48933703852041)) (lf 1108019663920054450)) (node (node (lf 14295408787) (lf 8412490002516081475612) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 1035944469642133588) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 693631313797922828) (lf 5704933395) (lf 5704933395)) (lf 3195149)) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 134699301863432) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 101165807829024) (lf 6376087631) (lf 6376087631)) (lf 3260753))) (node (node (node (lf 73735) (lf 900819985864507399) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 9150666023434607001652) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 1103503967784779846) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897071) (lf 972886377069412422) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433735) (lf 9329000534) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 126457259802696) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813212455107) (lf 8191102041038283653128) (lf 113813212455107) (lf 113813212455107)) (lf 16712130791)) (node (node (lf 10256777031044682629126) (lf 819740899860201500) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 1117018059967332438) (lf 12282388643) (lf 12282388643)) (node (lf 5906276372) (lf 7453277316283856453644) (lf 5906276372) (lf 5906276372)) (lf 3277079)) (node (node (lf 2214846487) (lf 8486457131592242069548) (lf 2214846487) (lf 2214846487)) (node (lf 12013887643) (lf 1103503963892465676) (lf 12013887643) (lf 12013887643)) (node (lf 15369789635) (lf 891802891542118436) (lf 15369789635) (lf 15369789635)) (lf 3342703))) (node (node (node (lf 1187977) (lf 918839886428602432) (lf 1187977) (lf 1187977)) (node (lf 10847144912193109417990) (lf 9150539923744552026166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369674885) (lf 5460866824533992112136) (lf 15369674885) (lf 15369674885)) (lf 1974385)) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 8486457149184428113996) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 7453376393276635529224) (lf 130305886871693) (lf 130305886871693)) (lf 2105581)) (node (node (lf 10805747849) (lf 9150503880653881835548) (lf 10805747849) (lf 10805747849)) (node (lf 30239992635415) (lf 1117012562409242714) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 7305631310497920057364) (lf 1777753) (lf 1777753)) (lf 3309861)) (node (node (lf 12819095703) (lf 1116987273641803820) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 134700241584150) (lf 1564735) (lf 1564735)) (node (lf 65428391780423) (lf 891803992664358950) (lf 65428391780423) (lf 65428391780423)) (lf 900805696709787676))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555403) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 100067638165556) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 1103472079396962336) (lf 4362592287) (lf 4362592287)) (node (lf 131407143526567) (lf 8781650069469870669862) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8412697182392592056374) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964814980) (lf 6124949611188743929864) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 62129789796432)) (node (node (lf 11879456905) (lf 16107044871) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 1117004865827684428) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8781541966586139164680) (lf 5436465223) (lf 5436465223)) (lf 140753864851644)) (node (node (lf 14564139157) (lf 9150539909450900865052) (lf 14564139157) (lf 14564139157)) (node (lf 531454995955236886) (lf 136354743648356) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1549304248486510664) (lf 1071957876316946452) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3309863))) (node (node (node (lf 1204359) (lf 94565113888779) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 8412670159695316156468) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 134701315129382) (lf 4362469408) (lf 4362469408)) (node (lf 62129454243913) (lf 8781541988576371720240) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293082253) (lf 1080973871060746312) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 8486457142587358347328) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035937878814244998) (lf 7305586267904576503816) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 64877763379250)) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 981901274113589332) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 828743704692031500) (lf 62127843418185) (lf 62127843418185)) (lf 3260675)) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 1103458883646619656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 82470352060438) (lf 122610245066907) (lf 122610245066907)) (lf 3260743))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275619) (lf 12080463924) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1103512762401538096) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 130854232637520) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 1035944471856726100) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 954873079279550536) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 8191075019440519381000) (lf 119310502125705) (lf 119310502125705)) (lf 2023543)) (node (node (lf 12147990677) (lf 7379508363183486566428) (lf 12147990677) (lf 12147990677)) (node (lf 16174686353) (lf 9150666041026793046100) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 7010501415318493364236) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 88521223397517) (lf 7822284272944942678060) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 1103463281961631756) (lf 16711622837) (lf 16711622837)) (node (lf 14967062686) (lf 828753601907441700) (lf 14967062686) (lf 14967062686)) (lf 3277145))) (node (node (node (lf 1237127) (lf 954863185621057590) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 109963377180726) (lf 15369281669) (lf 15369281669)) (node (lf 15369609411) (lf 134703731245130) (lf 15369609411) (lf 15369609411)) (node (lf 7449927759) (lf 999907975907491910) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581133446) (lf 136348770959446) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 1026930673317609544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 927853687049044106) (lf 8781442887394336833544) (lf 927853687049044106) (lf 927853687049044106)) (lf 66528373178456)) (node (node (lf 819742003734659206) (lf 7379562406379015110684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 29140480991253) (lf 1117024657037197398) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 1071957875780075532) (lf 48934106587207) (lf 48934106587207)) (lf 3244315)) (node (node (lf 6375596059) (lf 1116987273641639980) (lf 6375596059) (lf 6375596059)) (node (lf 104465551409306) (lf 1103478675661520916) (lf 104465551409306) (lf 104465551409306)) (node (lf 57731139264549) (lf 8781442903887011250214) (lf 57731139264549) (lf 57731139264549)) (lf 94567328481287)))) (node (node (node (node (lf 286731) (lf 1080949681804935196) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 105565196386356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575599) (lf 1103503965234642976) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 792726999885283370) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 1080969471201902603) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 12214681654) (lf 127005875364007) (lf 127005875364007)) (node (lf 56629748359235) (lf 8190984947447971807240) (lf 56629748359235) (lf 56629748359235)) (lf 140753663541484)) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 13691076684) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 999873890375827464) (lf 6375989323) (lf 6375989323)) (lf 7919747134)) (node (node (lf 14564139145) (lf 85769021210652) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091735) (lf 16107044970) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 7010456384819777716246) (lf 16711885013) (lf 16711885013)) (lf 3244331))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 6644097059) (lf 12080300084) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389089) (lf 1103512761730449446) (lf 106115691389089) (lf 106115691389089)) (node (lf 66527500738633) (lf 104465953521726) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882275464) (lf 125357211287616) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852103) (lf 8191029983444245594120) (lf 48933703852103) (lf 48933703852103)) (lf 2007219)) (node (node (lf 46732801122323) (lf 136348770959466) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849709) (lf 14227947604) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220432) (lf 666609716033650700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178761)) (node (node (lf 10671579283) (lf 9150666010240467468316) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 1103473177297993736) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 7453223280784909303834) (lf 122060489244826) (lf 122060489244826)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 98963160465419) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1026919678201331764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 134705074077790) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 122058139566174) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 1080980468130512980) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1080973869248593992) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 8191093033839028895752) (lf 58829174317131) (lf 58829174317131)) (lf 8121147447)) (node (node (lf 99516339626117) (lf 8412526031313100505116) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 15435874390) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 720662262378037388) (lf 9150485875051465343020) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 1103472078054785036) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 828759099465662500) (lf 1859683) (lf 1859683)) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 12214255627) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8412526040113556504708) (lf 8855337975369133785142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963845) (lf 134706147213392) (lf 13758963845) (lf 13758963845)) (node (lf 132507192058031) (lf 999917870841004112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 119856096428122) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 8855473093253559795784) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 101164197216264) (lf 1679437) (lf 1679437)) (lf 136905775325369)) (node (node (lf 14563860629) (lf 9150449837458353291292) (lf 14563860629) (lf 14563860629)) (node (lf 99517816152213) (lf 131956025983066) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470487) (lf 891789699013197836) (lf 52232641470487) (lf 52232641470487)) (lf 3178785)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 1548445) (lf 1103500665894404116) (lf 1548445) (lf 1548445)) (node (lf 6980149284) (lf 101166210482214) (lf 6980149284) (lf 6980149284)) (lf 774704907143184412)))) (node (node (node (node (lf 548899) (lf 864785695783780396) (lf 548899) (lf 548899)) (node (lf 106113677910173) (lf 109963242962996) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292335) (lf 1103490771363348516) (lf 12819292335) (lf 12819292335)) (node (lf 1071983720075411622) (lf 7453376411968333201450) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 8855473083357955145782) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541424)) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1117004865827848268) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 999873891047030792) (lf 7449862223) (lf 7449862223)) (lf 17249018049)) (node (node (lf 972878684649324680) (lf 9150566931048665137180) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841255) (lf 8855473108646722584676) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905995) (lf 101165136740374) (lf 52232909905995) (lf 52232909905995)) (lf 3244337))) (node (node (node (lf 1597603) (lf 900818890580885556) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1116991671688151092) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 1103500667370799146) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282196226605860028488) (lf 999907981276201030) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7527046280383705464964) (lf 1080976070084001868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58826892337187) (lf 8486529200181396406336) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166964745) (lf 6125012661583527231496) (lf 48933166964745) (lf 48933166964745)) (lf 1859795)) (node (node (lf 10182981046450943836164) (lf 6641602571436743295004) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 1026937270387376212) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (lf 3293449)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 1103486371437723656) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 891797393983979546) (lf 1826911) (lf 1826911)) (lf 3178833))) (node (node (node (lf 1220741) (lf 1116991671687872523) (lf 1220741) (lf 1220741)) (node (lf 15369281699) (lf 9150620987438333214772) (lf 15369281699) (lf 15369281699)) (node (lf 14161600707) (lf 1103503967247908926) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 891817185193279550) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 704523) (lf 1433739) (lf 1433739)) (node (lf 26391299260428) (lf 8855419050058031251528) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 7453232278088559411208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798679)) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 1035953265466703958) (lf 12148170915) (lf 12148170915)) (node (lf 5906276434) (lf 765688909446594572) (lf 5906276434) (lf 5906276434)) (lf 3162391)) (node (node (lf 846764701413179532) (lf 954857684774584364) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819259563) (lf 1103486371706159116) (lf 12819259563) (lf 12819259563)) (node (lf 7181459523) (lf 101166076264484) (lf 7181459523) (lf 7181459523)) (lf 3342697))) (node (node (node (lf 1188989885118226438) (lf 1116992772475125814) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 116560447045686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369674957) (lf 134705073422430) (lf 15369674957) (lf 15369674957)) (node (lf 131957436039342) (lf 999917871512141912) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957257) (lf 15301640203) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 9150666034429723279432) (lf 4228259887) (lf 4228259887)) (node (lf 5167988748) (lf 7453340364479616499720) (lf 5167988748) (lf 5167988748)) (lf 1121531563521802424)) (node (node (lf 12416376969) (lf 112160655638556) (lf 12416376969) (lf 12416376969)) (node (lf 9002857884217955877012) (lf 1035947768177016922) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 7305604288900155785236) (lf 65426780905495) (lf 65426780905495)) (lf 3326241)) (node (node (lf 10671579287) (lf 8486529189186280128556) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 134702523662358) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 819740897712504843)))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 918833287144243252) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 134701181108260) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 101166881570864) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 13422911560) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 112163071557696) (lf 12416589989) (lf 12416589989)) (node (lf 127007486189767) (lf 666607518621007880) (lf 127007486189767) (lf 127007486189767)) (lf 974899)) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 116555346788436) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 6051198665889813790732) (lf 14966972615) (lf 14966972615)) (lf 3187075)) (node (node (lf 10404098780955983101962) (lf 131951865233436) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 9150666049822886068324) (lf 135802505322647) (lf 135802505322647)) (node (lf 51683154018330) (lf 7969849206241004863510) (lf 51683154018330) (lf 51683154018330)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 98965375336500) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 8855419039062914973748) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 1103492971191943216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 60480320979018) (lf 999910180299456586) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 385035) (lf 14228185172) (lf 385035) (lf 385035)) (node (lf 11745468587) (lf 9150503904843137646664) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 8191047997842755108872) (lf 57729796874249) (lf 57729796874249)) (lf 2040053)) (node (node (lf 99516339626131) (lf 8486276978811053899804) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 8855473099850629562452) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 7305631306099873546252) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 18143888187405) (lf 7379517379178834346028) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1103500665089097736) (lf 12953526453) (lf 12953526453)) (node (lf 6376054863) (lf 1071957877122252832) (lf 6376054863) (lf 6376054863)) (lf 3293521))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 7379562420672666271798) (lf 11611185285) (lf 11611185285)) (node (lf 13758963907) (lf 134703462809670) (lf 13758963907) (lf 13758963907)) (node (lf 7584210991) (lf 999907975236288582) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695879) (lf 131948912230411) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 13422641224) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 8781397851398063046664) (lf 120410416455883) (lf 120410416455883)) (lf 16712130743)) (node (node (lf 84023517546408279781031942) (lf 100066027552796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1080990361923141718) (lf 12282388627) (lf 12282388627)) (node (lf 14564368595) (lf 792710507210866700) (lf 14564368595) (lf 14564368595)) (lf 3293463)) (node (node (lf 4228128799) (lf 954857686116761644) (lf 4228128799) (lf 4228128799)) (node (lf 104466222563498) (lf 134699570495500) (lf 104466222563498) (lf 104466222563498)) (node (lf 15369789603) (lf 891802893152731172) (lf 15369789603) (lf 15369789603)) (lf 3252619))) (node (node (node (lf 13490069641) (lf 954868679756480523) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 12214517814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964864194) (lf 5534653800828964536328) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 62129856913489)) (node (node (lf 9731940489) (lf 15436177510) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 954875278302806092) (lf 7449468971) (lf 7449468971)) (node (lf 15906480269) (lf 891787498379329544) (lf 15906480269) (lf 15906480269)) (lf 2105533)) (node (node (lf 12416458901) (lf 116558702215196) (lf 12416458901) (lf 12416458901)) (node (lf 34638307581975) (lf 9150666044325327929434) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 7453205263087864905748) (lf 48934106603593) (lf 48934106603593)) (lf 3162407)) (node (node (lf 14966579351) (lf 9150666019036560490540) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 1103469879971020826) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 909818389563260966) (lf 61029808136231) (lf 61029808136231)) (lf 918820095219302428))))))
set_option maxRecDepth 524288 in
private def p33235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b141b943798d8a0de21b8c6c506e11bce35f86f28def1afc37b46f58d7e1bd2746c0911d1906d604881b4894f01ac25344a980d612a2378c6dd0de13ae63628eb89d6711547594e8380d23a0a037cf6900dd3f3604481110372067a03bc4bd00ed3d2638d87069aff03d47a44d418ca20b9a3cac795037606e469647959a8206f46bf478d85ee03e420f83248f0f1e543c644ab80d612aa3b5c1f50b95110e3b587868877110c37f843a8f6b1e7c3da47638fc21d8a7afc0191ebe1e1a7e5c10f02b53f2601a84869f8f046401c4fc583e2039a7e1c037090d3f060b181289e8712c47a14fbf8daa1a9a7dec3130cf51d2e369870e84f3018413c40c98e9603227ddc06106fe3cc27dcc53f1d293c1678280a09f6f0cc40734fb58666039a7d9c6830a593ec6790872e9f5f1d943d14fad800a3eae02e806e96ef19645bb4fa98e5e3de226dc44709b53cc679880c89e170bec7854fa78f461ebe3f187ae8e8b024c18380e689d30254274407380ba03243a287e10e5e01cc0038f0c9f4b0d040734f8980ba3e227d1c67d0a613cce0648f3302b93e267c4849489db02542764fa18d0614c2399c0690612039a03bc73300ed3e760f280891f39259e20f89669f3f0dfc78c4f9d822a0dfc7a64f9b8db61a9a7c6cf8d09d93e6601e80a09f2f3d3c3c74f9581ea14347c14f918a0a01742238f909f2701747c8c4b3092d3e3e3db852c9f1b00ac0734f8b82061a627c4c00900e11d3e3a780c89f0f01740ae44db8c76136a3d0c7a10fc21edc2984f859e9e1eea7c1c4b90e4b01743924f818e8a0322786cf0d04f13ce61bf8f388eaf1d5c3f0876f04213dfe7bb87338e661f7c3b982109eef01747bb4f7d9e9e1e5a7bdc0f31ef3017403b4f77808201ba7bac05d1e513dce20f83289e730c0478cc05d1e721f3c3c382770026001c78c4f3980ba1cdc3af8f389e633cc413e4f718eb61d9a78dc01901923c6c39047918f9e1e427b7c30d0ced1eae186867a88170794044840a8f3b1e7c3d5440b8816067c3ce876b8f9e1daa782cf0501911d1e3a380c89e3b032478e819e9d3b03242988e9d0e893db6186868e9ed7118c74d4f699ea2082a7b3c05d01d602740388f659e9e1cfa15cc08b05713d8e3e0879f0e851d063c887cf0e813d1e047810305be3d1a395c72b0f813d863c880191ebf1f3c3944f0781923c1c038474d8e9a03227aec3b907493d6e20184209eb30f2c21e4f578c421ba20e6c10103993d5629c86a69ea7148c2e4477f81fe1dfa3c5c7e10f151e0e3ef87829ea31dcc7a7c7df0e653d260308f489e9b017c0648f3302bd3d2e3c68795064d3d2601f806e8e7b1f8c39e47938f260c9a7a3c05101653d163f1878c9e633cc43c14f3d80c23cf2782c7450fc21cea3d2c0ef059e0c9a3bfc08f009202ca396c93f12a2092c4d1472b81921cb43a7471f8efe1e1c38f872b0e5e1ea478247498e920322392c0c90e8a1d2438f87250e5e1e94782cf0500e53d0e06484970e923d063ef87a49e7f1e1c3e787a89e7b08ac13c4f3b888e15d424d4f3980de00140ad4f37813a0c9479ac73d0f2b1f8c3ca4f2f9e5e03223adc7df0eb53cce3ad8f318fbe1d22797c74b1d76056a3ccc72b0f313c160048496839b023c0e68f049e5b1f843ab4f2b80be01040798f2980de3c9e0648f079e0e1cba3b4c7d90ed13c5678a877e9e4b078c0ad4f238fc21dfa3b2c7e30ec93c863f087a09e3f1edc2954f1d8eca3c6e3f187468f0b03243a2871f0ede08323aec75d0fb21e1278cc15b00de3c5e3ab8f158fc21cba789c7710ea31f8c3a84eb1812a3ac2788c72b0f0d3c3e2e9863e9e1b1e1c064872b0e993c2e11582769e130c943c9c0c90f263c1e3f087449e0b013c0594f038da21c3a780c2651a193bfe36486e89dfb1b243874efb8daa1c3a77cc3450d313bde31886e69dab0fd476a4ef581060aba779c6c90e213bae3628eea9de30c6c2104eef8a6e1562776c6d7092615e2775c35306e53ba635f87150de51bc635f87150de13b9e35f83bd0ded3b9675a80389dc70fbc0a386bf06aa0f241b9415782ae064a770c3eb078a3b6a76fc6d50e213b7604184ca9db71b0c1aa814d06e53b6609381250d793b5e35f86f086930f841f1836105890cd61a4833501cd3b5610f80a903a53b4e1fa87069da30c3c1624ecf8daa100c1c14ecd8afe3b2e29b85569d93007c01a8480846b08d411983e49d8f0f841f2809304660c4416245c788aa171a762c0950a3211542764d0d8d8a0efc1f883709a033b1468684b11a013b167608d11096a33fa761c3ed07c93b0625d84af1a09128e03584a29d7f002400280010a0e12bc2b6849502ba3af63d38ebb8fb21d7275cc3eb06aa0dc275bc0d901be00e275ac235046e1af2759c06b0a32128a758c51b09d93abe3478699061a3ab629180e69d5707d42e246f98e2e1be2754c6dd0ded3a9e282852e8f971f843e54ea5819a036c1114ea38d7e1be2750c0e104453a7e084834a9d3b1f843db45c7812a146427245c38b8e038c2e14e9b84da096c01c4e998ca21ab474bc3fb0e0d3a56269859a9d27134c3214e9189a61682747c60f1d053a3609381b49d172cc42c08b529d131b3c3754e878a92152c01c4e858dd61a7c1b44e8384720c3c1484e819556160c54d4e7f94fe160c5334e7d86420b4273dc5271625) (ReplayFast.packedGroup 6 0x17aa889c0950122444a88ac12b06d5444e2a385b2a223192c17550498a1a4122887c2a108893d9601e80711eca1f6a886c21d087d442e01680d502cd34f60df81b91a79442602980b6a20f19847815105847a08fc35e510381160bcc3a6510180c2089c38e50ff8bfe126287ec1151e6543ee046850f0fad43e618081ed0e9143de08182d9016d43d608481f301cd43ce08490f183ea039a877c62f0c562bba574c6250c52188457450ed8ba617b2875d0d701ce02441f250e986421082821d0430929439e0808d2ea1cb141c25990430931438e3418f4b8c763d2a870c03d09e2027a86fc59909a943763078290a1b7078c08a819ea1b33d9404e50d781260c4407350d5821e045468d50d38e421cc2799c05f1e653dc60f1819f1ee205727cbcf970571434611582b8a19f016401c50cd84520b3415c50cb8bc2432637086bc8f0f0bcc19287870571431e179822905920aea862c5150bee125a861c683065143060fb811f02cd428628c90a089f3026c27c50bf8c8242f61fe82b307bd42ee1ec9014a173040c05b50b7881a0d6c1ef45bd8b7a198c38650b58ba217aa859c3c706e542c61e686f8a15f051c1b950ad84ba0dc2855c7170e0d42a632c870ea14f0ff421f50a58622106a851c5230cf1428622a84a4a13f1c54383509d810e022c84dc24b05a9426635185ec8913191c34c447f88fe008c244509780a613ec84ac44f09013b5e76b86b10be5424e2a38564a1230d541f245a38b76168a847c08701164182846c0b1035a0752845c719068a1a42844c6c920c9421e1f8826506f142161a784030709420e35b85f300b21144240508184ae00e283fc62b0dd141f62c08558a0f719643215079835a16ba83bc5df007141d638286ff0d1d41ce36486eaa0e31c641a284448d3b156434e86eaa0df177c2ee8038a0db151c2d64fa5865e3e92835c5811d1141a61f68706a0cf1b3437550658afa1baa831c57d02921592830c32105a5417e09981c0a0bb1604375505b84ca0dc282cc3fd0845415e11982c4a0ab023404590538ba61912828c5390b41413e03087a91e823c44826c749001e09e2825c08f0202039a6daced507ea039c04781d29b43113426184a29b23014c05a4d8f9b1e078c6d04d8f9b22363c0f58db49b2307a40f281ed1b2136860f381e51b41412622384b92089169e28f81ef0b4e1712823c04300be03b482387e11e5a1cea823c1bf0139411624b90439f6201c2820c049016940fe2d38e8ca07b034c0688676a0771be411150398772059a81bc1e906fe056a7a5c2c904523d2a81ac72f00e140ce0208070a063181430586bca05f17d4254502d88b2115c35e4f1d81160bf478e502b9e2a09e2814cfcf0901409e1138f771e2a09da812c6b10de5408e1a98370a04314243eb501f80ce07f4073501d9eca027a80ac41b07de40527e2c0671f89406e17f8748a03316540d15017883640561ad83e4a0271044073501184023ab2807c11702cd403602c8480a01717d42525009841a027c3b8c73d0ee1401e7e7848480df00f40dd806ea00b148c7f55003873e0e6435e50018a3e12aa7ffc2f50bf21a043354ead86323ab27fec51f09511d4e3a9873e9f0b3de47c2852a9ff712f47bc8ff99ea208327fbc44d1feb147c2514ff382ba3fc675d87269fdf11342514fed8aea057a7c7c7d71f1d3fae18c86789fd3113425547418e8202727f3c5f509553f9675a826e9fc73d3c0384fe18a4212a27efc31905d3148407342e585d21c141724f4b85e63d2c15d4fdd8f061eea7edc09d1fb33f5439f4fd79e9e3de27eacf4f1f553f4e22684849fa33e5c0384fcf88a6114435e42e380a20b8c27f80b69f973eac78b8f249f3b0c6420d4f99869e0da27cac7151d453e4e127877b0f1d3cde0778045059e3cda7c3c52709e50eae29c855687470e8c35a83aa9e7f3cfc24b407780ba01da79bc0871e6d3c160438f049e1b01847864f3180c23cc27c0c08d1f291c7e031871e9e5707747954f738a1214c27b3c2f71ee5136e04684da9e770c047ce4ec18a1e3cea740c0871ecd1f8e7408ab48fc307747e547df83ba3e1a3eec5071f251f6e0438f988fb312f4760407580ba01d2038c05d00e1067e044819e84ef018413b40a1810e028215dc08b0575068604481a0834702240d1449780c6125a04ec0870139135e04684d6892b018c24a449b80c6126a24cc063093109ee030827a84ff018413f427d80c209f20afc05f02bd057602f815c82b7017c0ad44d5811a135226cc08d09b1027e043809e8147021c05142bd81160af2391c7df0e451f163ef87c48ef71f7c3bd47538fbe1d4a3ebc7e11f011c763f0871c8f5b1f843d6479f8f3e1f723eac79f0fad1f463cf87d08f931e7c3e447c18f3e1f023e7c7cf0fb51f1e3e787d48efb1f3c3be47798fb21f1a3bac7d90ee91c863f187208e531f8c3bc40198e520062393c72700311c8e39180188e431c8400c471d8e3a0062037c0f300ba01ba785c0611e153c9608a805f1e493f360ed8fcc9db70fac76d4ed181263b42754c6bf1d511be635f86f889cb025427240b9811e02e205bc08f016d17ce36085f286eb1b141ba43778d8a0dda747c0691d1d139e04a84e689d70254275429180d20a42162c093058915963618564894b01ac252416780ce059a05ac08f016902ce04780b286e7)) (q (ReplayFast.packedGroup 6 0x434a247c227010e03ac7bb872f1e5a3c8c880815d091e030c13c42738086021c08781dd201203b439f873b0eb61c8c3eb827302b51d56066802b0036120c05b8d6f0bca0b1c3aa877d04a137767288e3f0c7638526c5c1eb1ad715d40ae4ca7994e01ac6c58d6b1cc2329a6b7c0cd0056006c05a8481036e35ba6e1d093090135ae0c68d6a9b830b3c04e4db98642109a6dbc29f0be536962a984809b4707a479c4d6b994e35ac0358dc100d612fc6e14d6f8aa604da6b5cd6f194e12fc6b5822f01e600fc7fc806b00ce36926b7cd6b194e08bc033806b234e368a6b5cca7045e03cc066806b00d2019c00d81b7037e06e46b78df91b4635ac6db81dd01660b1c6dc8f4705b2377470c8f77044e0bec7cb4db980ce01ac6d180691bf238947068d7f1f3e1cbc72b878b07b6434470c4d6f994e01ac03384bf1b4a329c25f806b00d237f411781b7194e12fc6dc81bf00d635bc653822f019a006c05a80b31c2e3d1c16c84bf00d6396c27d8e551bbe386c04691aa9cb7141427d8e5580d6396a70bc1dd097e03cc0358e0d1caa385c8d685051cb53956066801b1c4713ec05a4e178116023470b83db1f3e3952706c06b05ea0c0417d8e2307b638328d6c1dd01e600fc02d8f289b7306e40358db8a3570bec7954ff983ba3fe28d4c1dd0419469e01f81dd01e63fe27eacfd50ee540260df9008a34b022c1158720a347010c804c0ed013d33d60df90088ea7010c0768752994f01a4035806519aa019c6538ceb01ba036c1dc83cb083621b41bf8cf4a34317ec17a80f9209e126c008801722f93fe67fc8faaa33f0b3c050519d831a075a395c72b0a5d465e1138276a313196c3004fad8cb6100c7814e5d80ca3eb48c48e5d19dd46267d684b323113eb6032806b19d6362e6c58e329ce303d417a87d71e661cbc7d64d058e5e3eaa67fc06b00ca34143ec8e711cc233fa738c4b5096e3442682cd051ce23982682c06b00ca340468a422f9a0a08bc8cb519b84563c328ccc24b06d939c625c84b31ce13cf617d8f3ca32f3634730c06b1931363625984b9096e39c2682c22f00d601946808d0500d601946808d1500d6019468084af1a21327e015801b0d861b04242422f845e363464f8e6100ca061c6785193835a39961ad83e09cc301942589192993f363464f822e9b1b08bc03581871b1a38cc72ec4b91c89363603584b31b1712fc71c4d898056006c242864d0901327e0358065030e33aa64dc69f06d5326664c84bd097e399264cce5d09823982117c06b00ca08bc64c8d89097e362a117cc9b096612e46c6422d845e08b43534c9b80ca327c64d51958bb617ca8c9c18719dd186e38c91568c2f186c35886169b53004424d4d3f807e3eaa3a9c1bf0ea534e669c8da9037a34fa69cc1bf037234e287ec6c90e1932ce2d485c8992f089c8be4c95888e1352641c1e321f932066408c9718fa06ec64a4c819902320c0de8cb2990306fc0dc8c808ea7027c3a98136a3231924273518fa1a601c28c4c06b00ca33ac2588cf0993f01ac0328c9f09623262822c3bb2311332600b8007208932c6035806700ca32c42588ca6998701ac0328cc90962330a8c2c3ef230946363978f21092939e636f83b72255345e25984b11a2d39a632787069c933ddc39782750fad381e7be832691b719dc30d485f87a2217c6fd88da9c0b1b4432d870c91b7019c03580691c9238dc6cd8df30ada1bdc36e88db0bf6393a6fdc0df01b6172a445c27f0eba057a43cc8791c0a37ec2fb8e0690f321e473385f91cd121e62fd85ff1cf1217e1e8858f0b2215f48c4918f10f2217c4394879a31e462406d80df0b96164406e918b231a106c716888b10f2124c46a4879880621e2445c4031115463e06f80dd00d601a436e86f30c361c5433b518d81b6037c2e5918b22561b7446a918d092623ea8c6c5911139462e0358e36a31301a403386df230f0d6c1d44edf88063b7a8c2c1ad03a1460e18d82aa9ddb0d3c29b8f9a90d3043c799486787d61c1a42fc85f10d23bb4433518180d601a48bfc5db0c313bb629b8eec9f131cd43d384b31f1145f617a8f0c8e3f1c7c13c517b8d6e1aec1205179858a0d6c8bbc3ed07c145d61139173860609e28b8c52b1fc73f8c3dd44a58a4212928b7c0d301a219ea8b6c4fb09d145ae08881bd034145a6059916787de1c1a8b2c5990345458e02f81eb0e99458622e86bca2bf0bec13f515d80ae120c24385630995456e18482d90d2f08e416246938d261bf434b51598246059a85bc3e9216d455e1f48706a2ab18ac77f51538ba617a28a8c62f0bd1453e0f990d6a29b1b24373514b8d4217b28a4c70503a6074402780b6a28f17cc02c9094a28b0d640a18376a2870fec32880b105d545062318475007144fe1e28083032d3f2600f8fc8a27b100c21140b980a602e289dcde31bda18ec6fb51398dba44aa782c03d1e0909a604780930c9e09a417646f58e2e163c37a502ba05601c289bc083056144d636c85d50d4d35461678d50a267025404885b080df076c03751318dba1bca897c4471e3544b61e5912b8e2e1bca894c0830331449e095855aa24b0fd40478091043a074a891c6550e1d44863249118a23f1b3c374511d84c20b9288dc3f3011e024c19f91109ba30d3c1b54d5b859a0b246ad4d479a8e0b2c6e85119812a023c28051178ba6) (ReplayFast.packedGroup 6 0x4cc07384191ba22a3a835c1331ba1213638a84df012a13841f691bb099a213401c90eb08f610648e2905316562d34545906b170d47165978b51172241ac54751c182661562426c4cd026a47048d848378b5e0b042a782b3148e13842669053106e11ec5214837812a133401c884d08da20da8e1c6a10aad46ee06680ab237600e28dec65b1e0520060f780e68037200400d91ab89c202548d591bd026a4706236889ca37f374443651bd858206cc23d8038a3570b040d986ff09be13841598095099a46d48d891ab007246ec8db805b965e2674099805aa3770d0402c82ee80b7016c8dcc24306d946de829907b170946d615984cd235946ce82986451656266435191aea363240482988f4a35f04cc1b54f058c522e02740c5cf0c89327e099836c906f04d441b4bf1a0a641ec59c4bed84c217ca5f4c26105dd225e09a889697cb18b48a94bd786261a425e8c33707e63d625e4c11902a92ea6099855c91a315f42ae47f583de088a1d6c33b0d31006e40084df09c20acc04a82c707da06cc1ee83db05821c1c00d91ab0072016402dc33905dd006e35484cd0036019c0348155075a01ac034806700ca016c35f84ef193e12b48d78bc917521fd409988d1196241ca3fac06900ce019474087f5176e2ebc1bf8baa97532fc45f68be917ca2ea428480f103da0c047824bc997ae2e9c5e38bd917b62f745e48bd103da03dc289810f0aea0c0479951af8d822132400c4df012e02ac04a819d100246aa8d6ca4320a6291a8d5c2bf0362039a400c8411002417c45f4a27944e414c51451a78ab24696352836a909b2114829884ca313297483d8a5aa2e303dc8b84f1d83ca3c727fdc0f71ff501de07b80769bbf03dc6ef4cc38c42330a646c0f919191b9e07686e69f131b448c44d5b81ee3e226a3cd5b1a8d430e07e90c2a1f3018487c51a381e60832872c0f721c937860478de0a33f01148cf517380c246928b2c1e722c943fe28a90fea1df188487750f5861643d27b8c1151ee1168e29f85a2a11b0fbc846515f8c921a627b9c0fb1ee53d9e07c8f6689b7143426d4ec180c63b02740c03d1d01352e0fd8d4aa1bb07ec3aa50af87f242ba66cc10319b1402602190088deb0f3c37a50d38c3e42d2868c31721b942761008f9ca10f0efc84347e180be1f823edc0eb0fb538561aa8e1484d30fdc134503f83f640fa72dce5b1ff202da82ac05104dd413627484e708b641e2820c2a50d253fe6010802312330b1407284e6908f17fc38f4827908e24644134fdb8d421682768c77504193ab60d685b09cd71c14730c1ad1cbb16bc35d83e49cb7034406982c5006e139a72bc5230626039a72ac2c5060e0aaa71fc5d50c892466046808709ed22d628f8da09163214c48148af835a369a413c08d0116209c323864d116241ec45a4827904e22bc324891b1232214e046808b20f5209e84e88270ca2214a714c35b074938961e88ea2904f41544134853a0aa22c2427c6d30e19211e71288530c8e213c82a88469c4b0234045907b109d386e36e8e1987a21bca70bc6dd225938561f583de9c1b1b841d48e038d721862700c0f50e3d37fe78b80709bfb403c0cd4dfb85921e3238fccc90e3d37e6115915e9b1b01540aa4d158b763ee2688c62d0c4e18c45cc4d0182060b7c1a54c998cb619645764af195e234023eccaf11a221f6468a4af19b1a3262575c61f0c5a18ac5784ae995d62ba45724d6f807a35ba6f0c06501fe3ab26efc4bd0a613716113830104ed370607f90409b4f151c2d74d898d7a3f3c6bfc5e3007135d620d83e907c935ce11c8ed09adf03ac7ed4d4b8a3632ca1e4c71507921bca684caa30b022ad267fc1fd083519ce11882908ce319c4072867299eb1a1474e4cd985b2331602980b299871b2c3744cb1917e160446a4ca7869e1a9a648c5ff22e532360df8dc0826b019c0328135191a32c46554c8d994e04d403384b30972369a3bec1c701691b9e0218cf4891f1e0413c422f8056006c2408d890a0104d665388d50aea15dc653822f1cba33fc09a848f0efa12c42be885f0dce24423bec18d021e01a40328d0919b23314286844703ba1df40ae87610f3a126c2fd8d108efb01942ba8dfb1a1d123e06f802b09ce33fc09a8e5d031a08bc0878ca700d2019402d84ef09f632343be8c9119b233140ee81bf01da468c39f873d0eb6123c0ae80c7091a09ca648c22f008604d467f8e5d031a03c466181dd19e91df609a8ca700ca1df2646c065010e1df664684b119211d562d481b48e77077407c8f32891f1d6424787468b8b0ae43c89102891f12440ae4135994e08bc01f8cff1cba063439d80f3026a123c7d584b300d200fc08784ad01be036c39787311e5a1eb43a88d8b0fbe35bc700848d092213bc27d85c51bfe165426a448f891e03cc25c84b3007e043c256805b1bc23eac113872f0e621d5479684fb0fbe39ac246808d0e41123e02d848f096612e414f8e28891f0774079810f1afe0bd43978f4f1e5a3c8c3ef84930922413209ac4b30972123c6ba84b9096601a4701824301e600fc09a448f81e612e4259803f021e01a402d877d1c06123c6f0477d81e612cc06f80db1a963ddc3978f2d1b16172c6b941359f5606fc01f810f00b61cbc3988f2d0ea21f8409a837d06d1123e043848e8e7712cc25c8dc4891f089c2478f77091a))) (q (q (ReplayFast.packedGroup 6 0x487e1fe8420a43b2fb48c4521b84860da290cc2b11b820bba90bc5db0be609ac2278eb709cd2fb65b282b3099a19142e78beca42b153c0d985aea4271334829498d8b022632908c7190d31483e04182aa949f293c71f8a4ca34b46942ad4b65856613345b28b2b20a62cba5b2c3ed213e2d928fecb811c7e2e0a5b2d1fd0566006c8e884cd241e414c90891e9135a2d9409985370ab548468298ba920e626b2907d1fd0036474426682b3241e47a45c3520f93322e1c906c1330d39482e1ad90caa3fb13341598af10caa190c52351f388aa146427351e98b022d448298b4ca3a30fb40d685af1cba153c22d82c109ce3adc056814503a946b613082e6a02f06d480b51ab869e14fc353459f87c606742cf51558d921b545494b438b02262a464c35b08320f7a462ce891409213609a889c8037006c1f68425867613ec175405b815e0baa00dc05b084a2d0c00d8425109a016a00dc05b00360acc26688c923e647f48ff88c4919345544644425884a016a401d05f10051fae044808720bd016e3f591ad0d820fb438391ab0e36016c8d6844f09da14743f58ec5056613348f451aba35a0fb427d8be88fd7016c8e847e98a3a475a3f2c71717a1016e16083ed00360224043809509c2016c0d991ad0d821c1c8d580af00721fa43f5905f0fc946ae8d5805aa35b006c15984cd120646cc8d652078dba18728ddc3f32375473652d86eca37346e404a8e870aca113c0a08038a37302542278563007206a40ea4a3388ee28ca8dbc5bb0b3528ce8dc82c1012a28cc01584791d0e0acc8e684cd236d476636985bb0e2146e690591d9240e16342be91b91721482e2c791d985820254519802b08f23a1c8ec8564a4131b7c773520785820254519802b08f23a1c8e651b9971e46e45c15205812a480e2278038a3a3113c8e884eca39b28cc8e682bf0582423423c802b012a113c276803901c60d8c09e91770252058c20d520181c6106a8f6c51d0d254766227813d00713f1e04a8565089e3f1a8dcd1b92299473651982b308ee47342669053033a2da42d18b4ca39b06742668b510b462db28dcc62b0c5a2bd2519c547146616ba8d8c58f0ac92fc65c88b8323722b7a52dc58316a128ce27082b3012a13345198477236128ce0d982c108f200e24d7c69b0c8926ae5f88a5a8ab316ec519401b8ab2006c8ec884d968647b44d780b107f60acc26689ab0c8a1a8c426819d23992d161fe838296870fec1608b42805700ac5a251ed96da2cbc29c84cd23d947fe1599052a3fb1b2426690530dd647ee2c08b4ca3e7133482983fb23df427c5c351cda22a07528e5c19d20a145568aa91898d9228a4375515587f6449e84f8b90a1d71a941b4507d86760bba7edc6d508061c3a5f8d05314a52f5e10a80e696ff0a2430b4b738436074a4d7c2c116e626ba5bec6c916f716143754b75834a074a5b9c3fb168702c42338b43168b037c2764b43812a119c23d8039159306a409c81d4935f0acc2668a27099a0acc4d7853901620fec828819d158f449c0ea49af947a414c51d49aba0a641ec5ba484d9fb6191241bc30717ad08fe11f88368ab347648e5884d056613342ac89ab135e41ec364846d158e18c437449afa0f62d124d5cb4708da2b248398583164115664d591d90036472c42682b3099a15644d7907b159f1b242368a350dd529663128efe946b161456f4a298b022d424d7c46d20e616042c28ace8ab30acc26689af20f62df44d68539026615642368af50afe2d924d7cb7f135e14e4099855908da2bdc2bf8b669357476415984cd1452133415991d9239646244d5907b0d921bac2c08a3493571334159918923de41ca484c1f7023e06d2426d1cb23b2006c15984cd109a24245f8484d9356296487591f322aa47345b9853920fa213252cca5b22aa293a4d5ca5916862dec4d58ba50a7241f45b151f98a3a19da8fbc581131d47d61fe870ea3e72df429c859b0b762d928f7c581146543ae8758b44a397476400d8ec5056613348e5851d23de47a68f491f120f638fc5c551e9948e47a459751f18bb6478a8f7c2b3099a46dc5978b6d0a7247b62cd91eb8b762d428f4c99d16da479e09985390ab52fa619b8be8967b2cf45a151e588320e9a8f1c6dd0c252cf632d8b3c935726ac0998b42a3c328342018a00a3bf19643308aeea3bb19643308b8aa3b719643308b3ea3b347448e551d786761a528eac5bb1dbd474e2bf8a2ea3a31474578c33b0d251f6657887d8a39f16ec5a751cd826626928e5c01b2393113c27651b98c5e3bfa0e1c133038542ae07e8f8e919b14dc466509f8d7e427a846c719067f0cfc34c401b884a006a6fecdfd03313a6619e82ee94571afc855442581620fec26f84e1012a06b4160908d03a616bc095811d040a1aec74c917707fa10dc515884123720bbc18d8425110928ae01c90f500aa0bba00dc01b00b528a6514907b1455471e2498600a38b196487e51bb866e0bba579cc9915e520de11985f280b716bc2a786bb0d5a0fb48bb870700b620da875d155166d2426875890916b316048334909a0a641ec5cf48cd826641f2426cb6516b245545b1405b85820afc159884d09c20254266805b165e2fc423d803920f6233202dc84d09be138404a84cd00b646dc23d803920f62422875d05320f62d6a02dc3ed120200e4057899d00b6) (ReplayFast.packedGroup 6 0x2b325b9c0951292485419a846d09c2210450b8585229a18a4522919504ce42023ecc69905421f62514c47b210125b61ad86c112d926b62ed86e1246525b62ed91950dc23b1c2d586bc866b28a419a820716e62e744b683ef224d25b64a98941135a092c4b64b9d973a26941f7909e96e728a419a8207099a2dcc8da91eea49f2a4c92889f4a3df13348f78a1f12861c5478786611c3624fa8f7c9550e2a3c3c3308e1b12a12dce4cc83ef23dd28a619a894909be081c5b98a28a2bf0d148af4a29933a0fbc0d68e610b5e1aec1f08311058a00a4054914f03a204ac5144b73866a252410384df099a2dcc91691b5a3fe39825b9c999035a39842d786bb23f60fbc1f08311058a00a4054914f236a07424a2c64505663a247308944815302a45b94fbf8496327a72dc7151cb926161fe83e6866b25249158334908b37445454643826647ec34e4335948e26147df924f099a396c26f8095108a282450886d507d2186c35686af0b5e06c419a86910caa190c914d0bd0e1d396e72d8a0924523f6a7dfc7151f7d3ed61a38fb49f7f292c5038aff1d1126164c28fbea49f133472d4fbf899a396c5214e5d8dbe26aa57fc581145d277e3308a4493570eec37949858e2a48542708095099a290c8298f0f056639742d58a4b06b61bec4208661148a1b8435e85e3007211bc4bcca1712d318bc8a946d98db23d5a4a4c9ab1cc225244bc894b130a47cc2668f93130625a44c0844f09ce14749214969899a26147c9898323e63c3c32a861704e2422c14489691f7e256a4bcc207129225e44ef8aff013647f626684f692f325248f984cd12f2113c273851d248647de7c98b2c92f3252410384cd23e625e47c991f715fb423457d8afd04963c3c1b48655069e185c1448a70a3ef3e4c4ed89dd1e1e195430b914b2116271a8a5c271051227047dfc34f1d9d26a678782d70caa25ee18d869292f326d48468a1a929326ac73091fd129226724acc24b12b226b44b6c5ed0d4217442ab89a90afa1bc24acc5ed0d4247dc2ab4949935639848fe91f31292113c273851d248613347c9899a9293081c4d58e6123fa2524266924f12921334929896d216e256492489a71f26385c4d1495992f225642e9824b22960d3c7df496da3e613344bd924912da269c7c986bf17da268c27386dd08b61174905861312c225f632a8fda92f747cc266897d12f22fb47878f9309ce19544bd845d23c5494e266893d12861c5472d524f9cc22634927525184963e624c6d251249226348395251943e25e2927ce61127525268f984cd126e254c4a4924d889e139c28e92431f2625424a4c4cd1292254a925c6b5225925264a4894f2493414c27b82cd21d939861f78e60a2c3116c8b052478ab614dc4f252459f2627ea72ec6ff1cb9490e8ca92418c2e48fe1498692a47b090c8ca51fda45647f2913c13306da092c58551fd840e47464db84cd209b423450e4f938baa198431f4e5ba4523c3a684c7150d1d289e5139052966f19543094a279e1e0bfc27b90ed013602641148f932199246648c8ff91cb635cc04a904d07de06b40e980e501c6138c75b85af03aa0d2411e86b302d205fc10e83a9083526ae10389191a1226ac5138b2f0566133459b871923fa414c4c04b37856613348298e5b012a2604552904d07de06b40e980e5040a108c1fe8348944f26ac10389191a120acc5138b371ae60acc8f984cd244d289e26682070566246468489ab144d2cde4ef8aff23a22cda913d0531c7e190c59a86550c2d47f60d691570d5a16ba8f4c51d01cd2c5e1f4835b081a0f82527c6e11c51287e12590ec9357081c48c8d091cb635cc15991f3099a2c5c4d58a1f149e26b41f781ad03aa16bc09585350ab5293e82986450c86269c2e785d50caa06b45278b98943f081c48c8d09143d46d6095869c943f287c8394a4f8c3a27f635985ae9357081c8da8b171232342415991f3099a26ac52789fc962f1c545f684e7006e20de41b82c493fb27f458b91d117392fb638a8bec949f35cc15984cd23d2427c1ea8a4ea3d3414c5c34a4f899a414c8f985af0d661adc22d91fd09ce147430e49ab935626ec82986430c8a293c32a85cf23c5474612582d581360b528dac207123234248da81330d3a287e15984cd23d124660198035123126ee4dd8a1f211b026c27b4d099ff2113c273823f1d6d2d9602880b4840f0fb484f8206865f0cbc846841a95430d3c90d4207a44e2cbc00d91d1244e25fc00d922716ca42345128b33040e1b243758d091541081e1f691d10cfa133491883ed040e0d341ad836904860b9c18d91b38842100c53b420787da0b1c1ef83fd0842108c45e88c123662cac779820704120bcc78785170f2548ee19d82e6a473090c91bc31b05cd48d636586ea945328a434e523385121862913c3ed16ca48c4913432f81a2039419784e705d6008c05a5231867646b2917c6611425489e5b2801b23a21334913899d148e48ae09991a4a44f0fb49158b87244e2c4a915d22b245b2d0c839522b87da48ac099836d06d6090c1a682ed1d86025c0ce905ea457290c50e922789ee489c87652298caa1a3a913c243012e0bb2912c33b04860b9a911c6611e1d4886378921d8afa469a5f6c51d0d1d2d9600d82c116ca48745f682b3242a485c59784cd1c7e2cb290ec71507592fb65f6921d1721)) (q (ReplayFast.packedGroup 6 0x2e642e790c894630cbc518801a94e316342b24a3b81f2325a36ccdd10db23a22518c64b0d920fb490a88af0dd615f4849844f0256015c273836d1d6e034c12182c11b220bb24efc6e11b111b66095857d0ac90cbe525801b115e151c2d781b113be1b6450891f307da192c2668f0f20a6195491782b3065e25041ef46d98d92192c8f983ed036213345218a0708061b647879053148a19541598a3b065e1a724efc35b0c96006c36183ed242a22bc2a38095099a21045218f0f20a6277c15986e124161af427385e301a600e404ccd9100b20bb200dc01b01322cba3f4c31b1eb5026604c8a310fd2277632489dc8fd3026453887e89603191c68447e9813213a40728a3101c613ac22d845d159e106c01b87e9058a2fb438283df0d6a2bf638a8e188fd31c543f44acf8d7e0d6c36f86bc95131c6477c4a7189d214748da4a4f8a7e275a51dc38304e2185a4bdc97b084128c604c8a31134628ec3238ec52486147423384ec9477006c26691f689e713cc25d8efe9463006c04c8a3114762cca51ec35b07cd28ee2668ec5147a28ea26ec09501ca038c26e803908360d8c1ef4a3d9e1e19548398eff0afa420434986170536132a51dccc3165928c600d8b2a944f47fc1ef427380c209ca3f4c64b0fd1006e00d80990c92268a29ec6a7069e29ca1b3c5d3194e270a00dc36700361c5435f853d22ce267200dc3670132006c513844f09d62b3c5c84a279706291c4f88a1b849627ae84c836886cf0d9c04c89dd889e2fb427649d39f262e024ddc05909090d9e04c83671d8a113c276851d248613344d985391f26473c2cd49b5833a0acc1f249b39f262daa4a5c6610da21c3249fc5bb169915561448a4e86cf006c29e8099099a252c2aa853906ce2e1c2e98f0f20a60acc2cd905113421c240ce83ef127e1a9a1b3c5390d9226a42e98367234926a68fd90728aab3b14266855513d62e1c1258f0f0caa19845bc8f990c2e0a2454445558d922da42e991a520e615541b3c6a706ce43b24a5ca39149614e4364894d14860fbc2e986450d4e0acc1a6894a934b092c742469d869a0f7a2acc33b228514f604c853d0ab2113c27584ed0a3a34245238b9102661a742368a348ab314f404c801b0ab204cc5c1919913e115662668a3d0a7215642cd401b8132006c4d1c44f09d5263692189839f262e3229ed22b0a7925662be84ca91930d6c1f288c90369254e35486ab0c25252e8e583e4927f0d341f2453d81323b14266853d20a63c3c32a864312821a3c37f893e92831ad435c8612927f0acc1f2819d20a228e249ed0530566208e83a8207836a081a29ec0991d8a133429e844f09da147492186439f26291229eca3b0a72166c2dd8a30840f405c1f1409981322cbc29e82070c96192473580990c86191c4c084cd1e1e208c33089829047191c4c0864b1272092c2668f0f0caa3e6482c895a8e8315d469946438c8614f410380990c8e1bf42668741127a092c41186491602092c32486fd1cba3e64538493d8c9247cc323864b0e0a13344f090531e1e2774159865523c6185c82c86b904e227041ef834f0daa2d123a0cb3b1f26386c59a46438a7a026410386490c8e192c32187409047026c4d446438c8647cc26686c90dd2188457e47418c96191c324864323e6133478789dd0caa185c8a591b5138d190e8f984cd13b63e4c57e453d840e192c3248e6b013226d450d894b013619248fe8a1a8133081c32486470c96133473580990a7a26944a98959128114f632486470c962e0c4dd8133233204cc9234099899a026429e9249040e191c32586491cd6190c4d980990dfa13347c989a30e82386c4d34741899a263229ec2070c961924735853d0c9225da29ec9b30132081c3248647244d02664d980990a7a190c2668f0f20a6199487684f709e6093486680f10e81190e91589b28a7b081c325864913a10266103864b0c9239ac4d980990c8e24f40998643244227e204cc8270c96133451389d301323e4c49f40998c96133409984f701323c3c82986650cc2208c876855b048e433429d853d1ec10ede1ad90b7081a1b7c1db8d730749274e324864b2446274a513c6470c963e4c4fb49b3840e191c26689b31486492451351b5868a1a4a513c649143926e62c890b09367081c32586491cd6081c32584cd0c8e192449b89b9144e26ca735c9191cd5416632491f316fd28a62c186ea9293081482c43358caa1a4a103c207066a02544a4921508da138444b8a2920ef17cc23d9076a2bf0ff477849dd93b6488c4ee514d8caa41d2893c34508793db638c915e840f081c19a8a25165e3db44ec5081965618bc5614f6d943e2caa3eccf6d0d310cd64a487d909be0cd4893857d2101449e38a86f11a121eae3d58698a10325241038eef1d96262a19ac20712920cd4777846d0fb24204839858512e142064ba8ecd13213bbe1f784df035a39842d786bb07c20c4427d82c503a602a4014914e9b6f36dc3794eb586b62dce37083a892db090c2f947d99d6a04cc103894916e60cd423687d91ba2396c4b68a670afe29fa4b6ce5b1dde29fa3ecc4cd17222b8c6e88f9315262e342c9919512da1bfc75987d89d6b25245b98095242a0cd436084e1099a292c52388411f2629148ca86f10dba15f423d8557007214d475a4b7396e604cc4a4833508da1a745cec5810b0a) (q (ReplayFast.packedGroup 6 0x11f45688b0f16d646545bf82431f322a12456c47707de296c323909f1306134c58988ad08d211c423e8abb161e2c348ca8b7f04863e645394b0f8c523bfa4c1c647213e2e645878a931f3248f44c14b0f8c8e11c45879195048641cc1b4834f1cfd2e66323909f173224444c1846908e211f45bf4b9988d211c423e884d16fe2c3e7c98b0e96ff0d6c32386c1232a176c3708ec70d7a0244743828d16f3186430a8b458a42128a587cb0d15ba2b3e279907294b70fbc323909f172241cc2388a5b15bd28ce07082010691289e360864d22cd277e1fe882293bb18c477f49d38b462c6a4dac3fd136516f6360890b16de2acc7c98b8b0bb626d4548834f0daa100c76f83851fb616f4210836b084616ec08786650e7526d61ad86e10d7a2d4c29a91b690471b7c1ad83ef07be35cc411474b8cb21d2a4d9c6590c7e1a6c38749a38b223aa24cec3fd1cc9251e7308eef123124f629f91b68ddb15f4376464384860b5a2cfcf99151d10969288a8e8133026422e89a28133026400d845d13ba10922c5c58f2161117600d86c308ba1c542c5859f115e026426686428b3f117400d8649213e137c2c786490e2a1bc42cf445d81321174523458b8c9641a222ec0990036117490a858b1722485404a85470d862e0c48086c90db21bac547857d19860d6c8498b8900ae277a321cb0f133a42344f8458b928e2e4222ec0990036109623b846b17e10f4e33d869281330f4c04c89dd09d213ac22d851d1602117476291e3159e13344e986430ba626cc21286d5244646ac5a743d3803602641e991f3089e139c28e8b010b16163c396458b8e2a162c751904109950f4e00d85470b5e1b0c04c87150c921c1c1e984cd127a1b7435e85cf229a18fa49ec01b0132137c36187150c92167c3834823877a38a22cfc7ab20e910967c98a8c8133026421289a28ab30a6c30b44258ab2292c212859f0162006c04c847900562d122cfc42507de006c71f8559013200ac04a84cd0b3e1aec2a484ed01ca038c23c8e87104624f420d8a26927b1524276851d0d7614d41f78ec5099a326c49e89b520a524f62d0893c8b3f167c23b924f170d167e36184cd06b63a1423b84dd0b3e174c4b69244927b3e4c5bc459f9f262e6226ec6e10bc61af2212c01b0c92156404c8823084a38fc2668f0f20a6195415984dd0a92152c2cf84ec89bb133471f905305663c3c32a802b0d86025449e8479089e43b4276824b01ca038c83a92451466137249ec4cd1e1e195476290ed04962dfc92248c98b762d52411c01b0ab211dc5c34559813215644d1459f81c603944114559803638fc04c88c9006600dc27680e501c6167c1f682c10ab2081a2cfc099119200dc276851d01c603941b08021003638fc2cf802b1d8a1b0c04a84cd127a0fbc68486429df335cc1ef4d099a1235cc30b4c9b8d6e1acc64d493d8132232401b84ed0a3a038c0728033003638fc2cf84cd08ee24f452148c980361924212801b0b3e026446484771d0a290c23c84cd07de38fc0159053056613748e44e8587de00ac1ad8e6b0352025423c92029cd70f941f0897b86220b12464c01b0b3e0264266847714863c3c82986550566232400d8e3f005611e422784ed20ea1372464c4cd0036167c04c84771486414c1598f0f0caa00ac4bd854b20ea23224bdc35b0caa41cc2be84791f8e25ea2cfc0990036167c4d18e3f8d86192430d4d898d6a0f825a2cb4505821562684c5e314660f7c359841b19370a3430e4b4587de46e2519c03306c236241ef86e10835167e04c859f134525ee83a83e48b3f006c5198099099a3c3c32a8af10b3e287c4e4459f8d92133478786550ba619141598b4512f641d41fe870b0b3d2fb637f8694968b1ba4317846b15a128ce04c8b451345109651983ed0c9210925a2c01b08ee11ac3648adb0dd628c62c18b4c8133026400d86c30c3619248da898d8a3a25e622784e692db092c2f6495982560702396d093089e015c241409981321cb44ac91f30c8e133422784e70a3a26324acc01b08ee02624a8c5df129f095c2f9472d8132006c23b872c8ff7326c375472d81321cb400d92150c8e1fec00d88af23e6191c266924c8e5b006c90a80990e5a251e32387fb889e139c839857d212611f40958eb706da177c4b6472da42a026426687fb0c8e13347c98a45232a096490b432f8bbe09642f9409981320cbc525872d128b287c4fa472d970e0cbe04c801b128a253c4a3801b115e151c2d784cd065e26648399053198615f4159847921da3f1c121872d06c20a0c2f18240928f11ac266894722a643b4317824b1395251e2a385af033a251c0e0836d06d627b435182cd0c89253e00d908923e6424c22780571dba120a4a3c12b211215924a2c01b115e25e44a785d3128a11ac4a34945803622bc2668f9312a23c3c32a85d3128a251e8a88946928b47cc30b84cd0d260a2414d8959128925e604c801b23a2290c23589788ff741344db432f826a11ac3fd40998132192c00d8a3309be151c2d781b10c960fb404a846b09f621347d282ea8133192c00d83ed242a22bc266832f1462026455c85d30c8a0acc91290ec81330fb42668099170e2a4c8298f9908060acc1219237084102663618547099a0d6c5a282b313060d6c1f685470d861b8490586bd09ce178c06980991d6d2d168298e3f0c8a) (ReplayFast.packedGroup 6 0x2dbc29c859d210716ec5a950818c72329a4cec3ef0c9a427c0d6847b033a02445b689f112022ac45c7853923de0c842d084cd0c87193428085f3012e190a474c6550cb62e241468614915f02440d6847b11d222ba45fc25b117e11ec32681a90122119c8e69080805700ac4ce8a4a94830fbc218914901a6172a4cec25b121e00ae015825b045a420c0d6899d162e251c2db8a4123d513d626684f4a3d72e445c98e651525451e20d8348933b290455a825b005608b48418b93172206b41f789470b6e196476f8713133a2a4a841c1ad07de420c4a392230d7616cc875c44f219b146c2734a41845a00ac4a385b714813fe61fe8ef2948306b41f78ef307fa0f8c1f086bb069a16cc7fc8a40a107191c8db847508c61aec1b083631d6e139c2d94947835a251c2d84f71a28e420c2d94bf187c60acc320422d845a292c116825b121f2894462cb59145d19165238841143a210c86689b3033a2924279c647046b46dc1b08363228108b6015822d046a2dc222ec2830c3108d611a8b910a722c4c4648e94846b096c599422d845a096c5928b59169108b6015845d046a462432288c50a723a440db90730b023dc47488089036e1b2453f834f070e0da41b58061045a011c27948c594e62314744464586b6462429c83ef121e134c748819d07ca0acc32286a317e136d6323919497e30fbc735802114830dac0959220921f41cc462c58116051c9e8f5859c8bb33e64023834f194e176427945d78796066a11ac25b046a2be2279ce950d4e3a440f385d702221c9a11ac25b165e134c46188bf07de26cc7c98b31165a191c8ca847508c6090c8408235033a43ac748445d88ba096c4a784f3145a0eac52044f388ba096c5f8894f09e60eac46244f388ba096c5f8894f1d12280a22ecbf100560fbc12d84f3036e11745498b131226243c7778b71172248941a786d51d2a1a9c26984f71b6a079c2ec85d7008604bc393c19f0ed21c9a22ed1ff0b0a28d422e8abb15a2134c4d9834f1f262b841b48add0c8e48f28ffce8907562a12279caf9166629dc5618b25165e134c36784f30dd52fc601591ff17e148965898eef16e23a445c84bf186b62fc2911d20b1cd548860e881d5020202da5f8c25b07de2c4c7778b7117223a445f8819d0c8e46da90bc5391d21482e01080370901480e02682aaa3ff096c8fe50c98d82176c86451fd8b7a41ca8fbc5b7129547be2ef85dd2101478e1f791b50c9a17cc2338235210147461a786cf070546d635c85df1cd53f1e1f783e107c646e41b0914a9ddf2dc429c8b329b6b156c599494f9496285c2c28a2488bb29dc2c28a6680571934015823f07de06b421885cb08f6137c2d9854f01be036423380390d7646d2218c0d5146508fe7778eac845f469422e402b84b611b42c98a271f8e253c01584311b6900ae23d846d08ce193412d83ef237208fc1ef83e3202e072c015822e9b6b08748f1821d23a2024406a80d701b236d28f1c06500ce06628dcc091004a42fa4a7c94f1f8e0f2c1f7825b08da164c8f14d09806615446844b9da02e0f7a120c02904820b0c07345bda3722e742de51e3843a07448608194847f08fc8a5d14b210146e658d8b330b062b0a7e3c94f04b611b4426847b08ce0fbc7e391e3237242028f1c09101aa035c20d90bea37304e4233864d005e0d848dc4fc78c9a0fbc3608fc7202e420401985df0aa21af437182572329474623d88af88ce22ba8e6c25720ed253e236884d129e0fbc1ad91cb08ce193409c91b9a37241da8e5c091005e39aa8dcc47b08ce0fbc763809104ae42024a7c47b08ce0fbc7e388afa102177c326894e8b7b2b8c2bf8b5484b711f4238846907de16f41aa81511f8e0ddc12d884d210116f62de8547115e06b42d9851b1cc116f623b85bd22a146de73591b5847e0f928d5c5d50cae19028d2c51b0b95466630c8613050e19da8a8ca39145e287468a8a46a29b127430b514b81ba0b12866ca39143a3a4452350bf87c20f8c0499016a133024404983e2a1030fbc80b803920b306a4735504d81a644225f8cbf116e1410637e85f2a02f0d841b180389f8f024404781d49f0f0c1c1624f61971e27c48748ab09e2704dc789820c9d0b2a147488a728b7b0fbc2de8547222622bc0d685b30a3628cc2e54e658cb21b543864e6188ee25e2684c6c106c2177c35e4bf197262c4c57184d31f0d2e6614a86f296ff175433090bf1e0528a637082890bb61852456c8ad0b39277e2698f9293bb1b3451449838c8e427a456c19d07c116f645689830b7a2dbc32c847708e22c24568852713ba2dc44ef8aad225a0f3436e86711c8d277e4ef8b0f9fb62a124efcb490da647d441145bd88ee260c4ef88ad07de2c3c23b8b110b7a2e4c2698f931c2e2e2a587c65913662c0c427c5bb109d26ce32c84d31d2626cc31f82b307fa1a841f1819d1d212b3e54f8fdb14e5277e456847708e20fbc56789df09a6296c83d8eff069a18c41b484f7059a272a567cb1115c2134c5674a5b89a641ec15989b507bd277e4ee8aba8b7b2c4426985bc930722b45c78b6d13062e441f78b510b761b4c29f89df15620edc547834f0e221a9c1fe85cf1c0a1c342ce8b890caa067436e86151ae60f8a4efcb510da616ec76f871113be2a3a4c1cb8f08e22b7c31891cc915b0fbc323909f115a2dc4474846908e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc4e98b8f0642251c35d83e505660b42120c35b1df238a2054c0a90ba627cc1db8241081628cc29e89e312da28ba29ec5d30da614fc2dd8e950a7a2872205c24107de27cc38b86bf00560d541e1822d06e607148ab8445068a194a120c0a913e60edc1f78ee313a628cc0db841d0ba6090453f8a2f16a61b541a786591cca1a9c2cb8f0e84831b4c29f85bb23b21a9c120870d0b3a0d441a78665081527ce0548ee313e6208c1fe8a3323b2278c50f8a2e946728e450f89e893e73b8c05485d316f627cc4f489e323aa270a4f9c0a91dc627cc2e98b7b1466092c5878f9914e6345453f4a3397e228e24f9cee301520fbc4f9882307fa28ca588c3ef00664162519c3ef13a628cc58891d916a643a44f14a33955a476455549f393a62df451989f30d16270a519ca33161e19647ed884f14fd2fc650391d5145d2df65568aab156629842dd8e6496f72ab45558a0f0cc62982588cb490e962dba587ca3924a22a12519ca9124a229224d5c0951f1909065038e65149102a60d686bf00560fbc0548717045a455c117899d0ca61adc35d8ed523960f841f28e6b0822103c1598d730052039c26f8ead0a46147c9038a32815306b41f7899d13661adc35d89d323960f841f28e6b1d8e0acc6b98311015226ac8a3824109be3ab4291851f193628ce8ee8896935706b41f7899d0d760f9415991cb146626aa52dc547144d08be1f781ad133a1aec1f084110d7e1c5c8ab822f13a63ab452d85ca959f092c8694ac78b6e1c4255dc3631cd51bd637a86b3144d296e10e80d3229129061fe90e894770f1c37b4a3587a21bda515c659112d289e0a491b093a7192484f49b3835a0fbc4ce86b30d7639ac1f280211ae6488448c84310b96190c06983bd016e0ea40b481d29357484c2d84919835a24642d8499d835a0fbc83c85b3086246924a3c1ad07de16cc83c84df0862172a480c3ef06aa054485948978ba61902174c06b05d1198e1a7853f1f350d2681684aa847f0d5476383c71d7108b61aa83c3120100ae11681ad112e00ac11f8897045a0fbc0d6894708620d2433186430d7624168d285b28693251c01583ef14561c5c0d684310b96036407280d30a360d248a485b3085e1acc379489787de08b40d68355112d23a629b8b48912f3b1c0a383768c8b09941e28eb8846b1b2474586ea845b08d4372822d09e70d5412dc3c5215d08d611a825b148e3b8c5c8425b846a0fbc12d8a3911d22dc212dc89708da225c12d822d1626244427983ef06aa296c5c9425b84b6225c11a83ef120a289429c8644920b0fbc474c355120913ce1f783552396053c8f7864709e623a42f94905878e416a474c1a91ed5225e474822d04b6241444b88e9120a08b44d586c9133a2dec44e49ab9222267244bc897133b0fbc1aa864d236e06a40a791cb23de17cc2338e9a920b0fbc474822d06aa096c4828b2f164a2be42699223033a274a482c8e9133a24145c88a35075526765688b7d16e124161f7825b11d208b41aa89052446067490b8b7d1625241655d9223033a485a480cec706e109b61f78355239600e48a580dd083638520a7c14f04da0dda474c23504b63b8c50b8a251472474c1d5423586ca08d245fc3cd20e122be363870c8e4f014c0ea4663835a0fbc01589470b6e217c331835b0dbe39ac8db80210dfa2904910817f0de51c2637e8e188d1719647ed464387ca42941f043cf86421a2211ac3ef0056190c11a868b115e0edc39386590e1226cc1e789470b6e24021e7ca850daa0f3c387912b07fa3622384c3ef04b600ac32182350e2e289c34588af0e4e19641db8af914e61b54732870f0b6e0ff44a383e316120acc384859920f51c9e01582350e2e289c1f786430d1622bc70b8726915f2e3c89686b50dba0f845c483fd23791c9e45f8b8b23ee251a345c647249646da11ac68b0c8600ac1f78727115e23a44a385b7129608d432c89018e1a1c4c34d83fd17e108d62db885f04b60fbc4868ab3171608d476f86dd0dfa26ac54848e987de22bc12d88e9120219644828acf13662c3a482c35b0dbe39ac01b8d08920322bc5b78b110a72420c74a48e995f22cc44d98b24846b46d411a8f70917f2dbc58889df171522be8da8647236e17cc1a6921a8e4f0fbc32191b500562ac43938b8f115e251c2db8e051dbe2e2454786dd06b60f8473583fd11d21c4a457c9f115622e3c190825b165e0fbc5b68539115e0acc1698097158d22be1f183fd1ec11c9e12d8b2f120224141f784f315be3b345a8468b87de1934321847b236e198c233835b01b6037420d8fc6847f08fc2db885f0cc7193423d911923c5190e015825b07de06740d686430e2e0edc5138727115e1c5c0ce8709150a1b541e7898316de196438783fd2219190e0d681a9033a00ac12d83ef0c861c9c457866306b6396c38489e9155a2dbc5848b7f064219645b5868b2192149c56884630aa11c2629c8e910b3a16ec58146638e1223ac5568a85069e100c7ed8f991dbe44f476791070842198c0f08a3a8e1314e48288e910b3a3a145678709210122be5928af91d2214fc58d4727965e2db429c87268c8706b401583ef0c9a427c45f899d239a19644578643161f2c3c55646438cb211ec0ce80910a7241442ce84cd0b762aac7ed886d138647bc1908642915f22bc36f83ab0afa3b9a8e6c1ad033a) (ReplayFast.packedGroup 6 0x3d7c6e24be987e62fa2646c0431919410e17c90c28d4b0fc4352414f87f2053a6f0c2011bc103be077919e865f193c1974f6b87d63daa724c0611c913cbe02f8f2e9e7f17fc79f8c909ab707747b047df9ab612cc75d87df002a00148214c838112320a8cec33b04ba0ac219ec33d065a039a8c4c261232942b61fb90aca30725448a0518182ce0d641b95157861a43ca3d5c7ab0d1d3a661af835d0dc246048a040a7814e3a628a8c0e101c619da1e9c64707a6006c1fd80b104c241f28a5c091012a16ca689ce771cc612e4689514982c60ea28a3c3330cde1a4a8a2c647151140a61f780910126035406b901523710f4e32389510d82006c1fd8261067648c48ca85f305de024c35c86b10bba014c81483d3004e3ab289ec5db224f1b841448b78a21b03fc05b50b58be6177424050af8dfe1a62853c3a3052617cc35c86b1074d4296446862910f542160c6818b055942063b28730a0f303542e549a98d9226a282dc60d0d7941661dc82b0a0a31b8430c4eada02e3ab25bec47d16f93ab67438ead0071404e01c81a9217d3f0609c8fc09f8f43040cb4e0b83e6190a704c09101260f926e5c6ff03ad372632385f29aa338246a88dc89aa745bc3494d479a8e382c6a982cf1b953e6e10083e09f1b1acc5bc4a55835629527b8c5cb0b613dae1aa83729ec3043c0ae42bb8c760aea7aac8c916e10ede06783b693531b4c4d44f49863219ea77cc6d521093b9e2ba8c8287a73adc01c80dd07a53b562a781ab1daa3b8e86685b29dab16b42d784e703563ada756cb7b02820fbc74dc1a9025205d40e84e918dc22fc435e4e85807e01c2739c3a91ce3048c35e4e6597e20e926c4ce671a2e39ca6bfc4b1097e33aa684c5f30d720dc209fc5f30d7217742ef8377027e00e264dc35706b200e25bec3f908d22df25f8c35d06be00e25ebc5230d252e3e0308e7096fb05448a2837706ae00e2474c557075623a25bdce87007205042b24b2581621402588c167032d2c3e08d811d0d792ac68ce85649503086c5eb4a5b814e074a52ac54f0b5d293e13082ec9467103c80949f380a202da4f8c51f0995274e310862b14a926ce0d685b2935f1a0c39549ab8b6617324d4c6d116c126761628313060e1a4a4b6c0d1019e106a4a2c44d094d23de28e89aa915b188c5d146a5877e41c2332c30b0835171647983708b3b03cc03845398cae471a22ec9ff04962972168c62d05a10ede06985cc815314e4527402b8c3e195c168401b8d4a15f400d802b01522e1c1db86bb069a0d54521836b025647ec2b28b2a876f006c01583ef08ba23dc5b483b716991176352801b005602a45c38425a3f62caa1b3c5d50c81069609585648037006c1aa81a5148e27c41ad8424834b006c35d81a520c641cc054801b06aa251452541a588ba199400d835b034a287c4ec89c313d21b3c29c836688bb19942e9801b06b60d541a68a07144a1b3c0d28f55147106962e2801b834a006c47b8b6d07de2d441dbc5bb076d069622e801b11ee1b240d289e313d214fc2dd8e9513a2167437541a5943e06922cec58308d6272a27ec5e11afd11760d280a9143627d21dbc53f23b20ff4456401b803619948c48b2e80371a9400d8665034a0fbc10e85d91d1611742c083b713c5117631585d313b2096e12585ea80370fbc0d286650036096c352426d8bc6117212dc25b0b02287c4f1425b93b22c6c59285bb0b39006e0548665034a0d941f781ad1d8e0f9400d8d7320e613f42de41a5834a096c33288f70d4a28bc8a8858308d6285a0d2c25b07de05441b983bf0cca0fbc12d815106e61b241bb8ec7034a2c44375857d0aca1524136425b84b628943328aff0d4b41cc332459d8d92092c38883fd07c20da40ce86a50b39251e3e08776876f19641db49198766240638c912689fb020c218c3b90559006e05483ef035a26741f083e50c861ab421881f30b6224640e9801b09fa3d2247bc547133909b612a8263076209b2479c25504c600e2411c6e10512178424e86188e97106c37ac319062a185a332c0a900562e1c05489f509e6292c12590ed172117661e590708b8b1aec4ce459f93522caa2cbd067150114f61c1842104e2460a205c62121690f0e7b1852a876f18ac168d1170d120b2444b423f84c60dda117c2f30b8908b61a38692815302a4015823f045a1bd4595422d847e0fbc1db81ad05a208b411743b7815200ac11f83b715162e0c5b485390786290c1a791351c2e2e021e1c0a900562da411f871707de0d541e1822d169a0dcc0e290a723b10b4601580a907de274c5c2823f076e2a2c5c186d50cb20fbc0d689470d7647d41f0423f815200ac168823f1366102c5b4423f815200ac1688b0b170623dc47981b7151608fc595853d16d224045218b4d069e0dac29f86db0bb114f6054802b151608fc52d8b2a847f02a401582d1161627b45578b8311ee23cc1f781b70a7a2da42698f5b0a72485c0ce823f14860d3c7cc836b059226bc2ec453d85a226ca205c0a90056102c5a642d1805602a41f789d3170a2e0c5a682d110460ff43a542d1815200ac5458aaf07de274c5c2868b170502a605489f11dc6291c12582d1076e167a117c7170d7e00ac8ab822f0ca50b4605489f11dc6291c12582d116da3e645478b510817208c1fe91d885a326cc05481ad156227c47718a470496)) (q (ReplayFast.packedGroup 6 0x239636086c311ca18943158b3491cb1b043618b390c422cfa3ecc57d02561b0435f86c30d8a275c51b8b2311ce2d74472813313222c740418a230fb22d9c30f8b6123c62a0424f84caa3c71afc3628a370d561aa435782870c2a0c641868f5d05562a8454147d98d7e020c51188e511ce1bec3808b210fb22a02590c6fb0e021a3c29084ca963f0ccc14282ae963b1afc36185bc93af1afc36185bd163a1b044eb8b530c5647ea58ecb1d0d822d3446c80dd245e18849188b4e963b15f4095922f0106288e8f1819b03260ee486049d78d821bec36187010d8a2c74511862b16421a6419d8b1f143e275a919d1570d1d48c637d87010fb21a3c3368a80a45f1b0c362898b145e04cc58d4901877e2402913c31b1e0d169622d85a509d948961608ec2a447098490bc64f0be5455e29191569f3707ec7cd45398c4e14e28ffc05d01ea0bcc0644f37883e0bdc79b51f78e0a074a7becf7d1eed47be36187069e27043c0ee8f12a21b012488651eb8cb219028c4c64f2311047608c811d0b5d408e1d89022a3c71c0c0e851d9860209f28eac5fb20fd211e28a8846a3a703ac0384d7d83be03ec3a74bff87662f3614482a897972f345ff81bf17952f360de81b9179935de6958d7d037635da3b8c921105e092c42c421381da06fc80487710425473618c8676a39700f404e51c7862a0aaa7eac03d1fa946fe08a815ca37304540d051b7876e039a8dac3f503a546c628d85a909d14696681859919f9462e28d84e89efb3df41925173888e143424b511f807a01c2532c6cf0d9a299288ac7991ecd17c62f890348f0f08a416487868eaf07743ab815aa203022c17982c91e11422e07d820ca103146422a84aaa0ff413c24b90678022411600b8f0ca08312bc2954ff18c8e422a247d173091d24ee1c3893b00be3fc2703c0f51c0e01c22ecc21d07ea176281ac05904dd409633686149fdb0f1c1328cc306e21c1437f90250be5330e35a86b920821bca4bbc3c512ed0dde1f5837695131c142f949778c8e09944a885f306ea114c02b813b007124ee1c1838703d20572402c51b09c91f362e081a10eca1f32205c96b15121c142058805127626844bb8cc3133d25de1e6834512ee22fa661c6fd0e0a266c32d83cd1cf244ac37c86b51e060ff421f818b07be3a0c15649778df225360c582b0927720144cd8a89127629644cf493b8c8e330c4cc48059512102c4b58e171342201432583450c8e24ec4cc894d05620aa4144895f010625c47f6911e900b25ac54483cb133e385c4d08805133219344bb903512e218c42938e44a06b11c4916897e900b26843158eff1341102e4b5824320ce2664205899b1c2e2684364880520fe267a402c40b1336385c4d086c90e0a1bf440280dd0c960d1449d86e90c5e25c44a69035087925361d983bf12be49444a65035868a41c40f98693228e19b483980e70afa0414265860f055d102e869899f2102102c4d090451cb640d44a65081879a330c4d050678e0a1bf4327825704ca2534833834f12be0ecc20690b71f0e10f2833c26524362532822c7050d4a44ac37c86b503020dca7d9c219082a10ea7abc27105512a264b58f5712763ecc544899f208a268477f8a590c56266c8ca8998a08b385c1e6912b13361ad43588d0d0be625344cc824b0c3e37627f6c6230c5e266c70b89a09f67090c7d9899b0da241144cf8719068a3fb44d08cc313321a441328655129a1c3c1fe836907d20d3c21e83b312bd3fb61a283e91fd941167d9899b048629644d0904521a62662822c24304ca253473c90359f32257a7d9ce1713423bfc8398a89133e18c43158971133211c45a1cb4312fd3d661a287191eb13d5e1f983371f6626647f68f5713413fb670b83cd0e2e266c21e83fd237a1a644cf4f579dfe18ac7ab4fb3866e0fcc13082e71e7e268477f85f30bb6266c3128f57a422267a79fce17079a39e474182a8875f0ebc7754f078ba646942f54ea580b2481272cc64b0c35380617a8e009c1b03f47d94d9f80ba3c1a6ccc03f022206e407981a1210201c26cac1eb0ad63d82658c50d088e1252538c11103b60682488c1e1234523ee08f90dc91eb078c0ae442b886e10ac38348d583d63fb244ec0f500e1221619b82aa90db1e9c75d815c90bf1aec1f0457b84860aaa2a1c10f0a8615ea426c3ef07c104d628a82271e7d037e0a48a7081bb235442f88fb01ba213443640dd90be23ec09a80df01b601ac03486170caa172c06e837f1109037642f88fb00d60dec09a80dd1222037c06d85cb20e615ac2b6918b1cb20f2c3a54885826a22741e58fdb1109227603580691bd615d46f9485f81ba244436686e901ba2444314889d0c4223d48338471196104d609a857d10bd2136035806900ce0ee470648418082440481a413581ba2444366884d07720f144368841069e217c658911501ba04d444e891100d601a42b284710d661adc47a8f570c3223ea42fc0dd20ce2442426c0dd1222019c4268cb11b3121360338065032e04ac0cc814d0292210475291bf00d2019c03283a308660aba06ec0dd10be01ac09a889d11aa15d42b583d10b2238d206ec85f01ba036c033904510da3654426859113722354442841b0ad2100c6cf4d9587a201ac0338d94a34b225c12182b305cd467e05a82eea2f3186c84e50c3862644148bc4f5f844e) (q (ReplayFast.packedGroup 6 0x1ad41a2919890db19dc30b47b181ae032c1a58db5053e21b443b8ce911251ea601280cb01ae323c41287a90696191c049809112461ec41f387150d6a1ae46db492381ae32143d4c025104a248c04980911a0e10a43d483e4991f0094644c09301223222491c0930122248c644d2230d723b0a491c2a1054a035c06589230696191c2f986b901ae0354049809108360f9a491c0930122341c214834507fa0f946618927237a24d2412c0d701aa024c048882507fa248c6448d750d6a44b44979107124d322606b8c8581aa106a63fcd391aed1ea63d486b5225a249a491c825004a036406b80d5012602442ed841b1aea1ad48cc8647242123fe06b80d5012602443b88d7491df1ad48cc48db91b632141648c8891b70b2c1668cca904b20943d8c7b10049209601288251a0e236c43687a91119236e012882501b2035c436867b0f52236c38a88e78c8e1a423d4c0d701b219ec01782910f52335246dc0d701b219ec4928875124619642018cfa90db036406b91f10cee191c38a886c8f5317ec3d4486d8bb61b7430c8b992329209641287b09097023c0498d46904b024c04883e707c61ad435c87050dfe1bcc15185f28f6321dc04980910f620f9c1f186b915111ec612182651f3221622bbc08f0126447226acde70bf6389a012c4d50aee009448a47718d6a380a012c0250e2a035c06a809301220f4437986b50f61009601286dd0f65009600e809101ae0354896841b004a00c4929818f146915de3b88e5b0dbe15dc3d9c8ff121a187c47c4577851215da3b8c92f1242024c0488cfd06b63b0c3b890ec89ab135406b80d50126024451e8cfd216e0d6c80a8e091d861bfc00e802f04de135406a80cb011e024472e88130ee232d464281bb0446330226ac4d511de035c06a87b30f5217ec48b892710ea2094896841a904b33f44258faf24a220923d4c0d701b219ec06b802f0522025466b80930f52337c2fb89228f671ad406b80d5012602443d8cd7507cd1ea6668863b19bd135606b80d50126024443684d50d6a1b846ba44d590da035c06a8093012213542bb87b10c261ae43d447b189aa036406b86768aef036406b88da89ab135443683fd11de035c06a809301221ec435c8d751cb6239c2bb85750e211ec63d88cbd09aa21b447780d5003a00bc30c87b3072e1d2c88d8cfd1c2e1dc413788e70aea333a3d9c0930c3221b406b80d501221ea23d8c86d01ae035404a8093012216cc35986b70d7618643d4c2891ae9135606c80d50b9613522dac1bb0419135643680950126024426a8cb919c6328c67285990b6913563d9886d01aa00b426a8167012a0e3c67644d590da16d406c80d701aa00b426a84d302ce1b841c7839b0c2e19dc774892e8b6b0354016816701b2035c04a80910dc20e3c1cd861720a219dc35b85b51dd223c226ac8ef088e143443685f501aa00b404884d50f6212b43d484968f6321b4018801d18fe120a3d4c7a91e221ec263fc0d901ae035401681670736185c89086768f63059c1bd839b1bf232dc2cc8cdc89ab111c28680d5006200b400e84d50f623d043c18497095a12d40b3848506f60e6c8898df919b6163c47847b38bea23bc04a808f006200740488ca118fe32bc65485990a26079c2238c8f09aa1ec43d98f410ed2126c24b916b0ad212b46498cad0ac61212647c0951952023c63f84f1195521b62fa88ef012a023c0428093012233348d2910b10da32946c78c8f18fe328c6578ca905fa144c2238cab00c603c47a14ca5997a327604a8093012216cc35d83e6991f469492a910b10da07a42fa8063012a023c0428093012232946858c8f197e339428682fd19761e8c7a087650e92436c07681bd198e05fc64e4cbb812a342c223850d0062007424d84970ada12b4689858f090932962ba88d890db17d404a809119ee32ec7608ca510da33e2760c0d920f121b60f181150aea21b476052558dba00c4012801d0122494e37986ff217d469636e83bb212133368d283b9234a21dc1e5889308060f1442c834f24360f146668faf0ee146968d286e12121469643b8ce91a0e224a674c40319d1341e04980911a0d424614486190d720e927d7c09301220fb41f14d0787d20f8a67ec09301220fac8484ce19d823ebc8b248ef9a0e23bc48a4cbd81b203542e648ef812232f40498ce1012a33f406c80d701aa1b741e888ee9a0f494c48a83d1012232f40498ce1012a33f406c80d701aa4954477c6f30e2a19dc2e585b11a0e469431d88eea4ab036406b802f0dbe19ec1488cd59a0e17e466a5253924e0f4467550778c9a41da1d6c6ff0e0a0eb2927c64b213d49361f6924905822e72924c039036642fa923c2ed020602d21a8c351025a0daa526cbc3149a31b2922c2d90efd29462598a50a3c71bec380869894a3478c62f4a4d8966317a4e9c9d3149a189452852438b523aaa91ec0f701ea310213dc22704f548de2268486a4631a8c1b4522f80ea3ec465851fb81fa0c928f1c05915012d8627d8486967f1b0435f86c514a604cc4d34b3983d23d823ecc7d90d7e3bfc5aa4b3589e245c24a7c6c50d7e1b0c4a786c113ea092c5c34b23809a3f4a540c6c10d863f4a511c0e30df61c0475749d78d821afc3618b3b168e18b456549918d821afc3618b3b168e187c5a0453d869e1b542018f99048614f22ebc21d0bad) (ReplayFast.packedGroup 6 0x9bc46c88f90106163423587950f6620543f789d106a220a426990531e1e0bfc0428095011e02441b68d49037a36ba042c8d9086223e441484d30ba61f9c0428247049a0ae43c784cb0e46122c2a2844a8f67236447c8cfd0f2a11ac06a80cb005a1ecc41d88510fe61fee04d84d309ed1ece2c68083083a092c1b6812b0ff91e562358431003a02440a483ef244110c62188156870f10841fe8a3c82af33f43ca891d12420094486862b01061ecc424815711120f2c1c38271051221c468383fd23a10e1e00e802f0ff5055e3ca8025121a18ac424891d1242020c3d980d701960074017841d101e2084137834b06420aac138828910e20d3c3678e89084e0dac2be82050256055c1c3480f811e024c407824305ca0c6c425480f812602441b4834d1d8520262f386a68ffb088c0c9c19b2072064a3fdc2af055a0cdc137479591b21e5464487fb0ffa24ac269882b119e0254047802d003a33f400d885502aa203c04d88248ffb23643fd8c890f2a035c065809301221ff42698865069620244da8a3c901323642778cfd003622440128625112a231c43a906b101122562ca887c9123205441a832111c121f606b80d5006200b400e8093012240a420d820707ce1c141a6921b232921964da8d068fff0a2415747fd91b21e54465802511ba0eaa3fdc0250ff624ac459863108da22923fdc7fb116e1ff423688a68ffb1e5446788d9004a16141d547fb8f2a236401286310ff6219467e87ff224a1ff2432c7fb004a024458b8d0710ca0ff436790a88ff700943188c890ff621f41908cfd11211fee01286310ff521f643e846d10f522460128795112222a45ac88aa9123009446c87ff084e08143188795011e024447f87fd8ffa11b48f388988fff23c441d47fd8ffa11b43ff47fb93a211b440d4795914622443ca87fb08e221ea3fdc891079611c489288a511b211dc44a84d310361fec3fe48918f2a11dc46c80250c62249444883cb122e44944074917925622dc269882b0ff70254047809b1ac51e5667e847711b2009404a808f0f2a04ac0a488a3122e18c442a88b7125620ac40784d301361fec25d8d70914711c445149178f2a0524095841d19fa11dc46c80d70196025404780930696245c42a88b7125620ac40784d3013635746aa82c906d9245e46c891708ee0c84470809301220dac874834d1309238604a808f10a220ec3f984d3013635723cac08f012211c445189270f2a073c10288e11b72229a470c8e100491e5623888a3004a1e5440786310ff9228e0128925114e18948c488a2924b00943148631231224923cac8d908e2009423b89270f2a238631889dd11c11e564538321112a229421384d3040a1e52493c025105618c448bc471103523fe1f781d2917723fc41e48a1804a22ec4508629122d23b614482ac91b323b40128091012a16c42db8ff91939230e461858111b12476012862f0c622472490c025114e18ac45041c38136070a47fc581107d15de19d857691bb160446e4795812a023c048879511fe36ac0df8d3a91ff025404780910f2a35e2478c02510aa18ac318884908da20e2477c64f17d1222601288890c56224245dc0250c5e18844514821804a20ac3158820804b009448a489381b2035404a80911ee121de3698578804b009406c80310956009406c803109461b7442cc591146920960998d2c90270fa470446758ca23a5a218c33b075a26b2012ccfd10262094409802500da007401786750dc20a248bf826f086119d633a89270cea24bc47f8812905f00f431b91d30faa1ce2409c67511de224c409893510b221dc04780931176100c2108321105e2a8417248bb9126035c065831b0696212e90f8fae902719d4425833b11de224c06b80d512420fbc4098a4f083620bc04a808f012602441f386bb229623c449791211176026c2698d68949f100c43b484b8cea23bc4498877080619d449088ef07da21dc06b80d5083621644178aa1109526b604780932221248604988ef01ae0354048841b07c523be012867510ee01b400e802f1a0e0f2c1fe89ad08660ac4477911b04de3fc432a8efa91df0f2c012806d1a0e19d44d684330562090c06b802f055e0a441f480d9003a024c048892104de0f942ed88ee924315dc49090ed125d26b61f49071126a341c1fe887701ae035404980911aea1b5435a86b9237a1c3c59b892690db111419b801a8ceb21b41e880d701aa024c048867508360f9c1f186b512471bfc379486d81ae035404980911cf244b468386b51ae91ec637f8e088ceb1b7c33a86f28f53143489740258f52009472e86758dfe13561ad8e08804b00944368577105e248c44986750f62249c497886d0f5203640498091147a0d6c7a483e50e0a19844d684d5064224d233ac923112600944368577105e1ec4493892f01b2035c0478093149e19d449a8657064238446b08ce7059a0a5c6ea4a4f804a21b43d887a90c8e26b606c8093012228f41ad8f4917da0f92491c7a901222c5a436c7a901222c5c01287a910da1ec4497892711ff024c0488a3d07fa441a436c0d70196023c0498e5d1cb61bf437f8a4f06952096049809106b63b0a3d8c7a9135a00923d4c02501b2035c41287a90f620a8414d8db510d91ec62ed92231246035c065834b0f6236d414988fe9247176c06c80d701aa024c0488d071aea)))) (q (q (ReplayFast.packedGroup 6 0x4c13f488b801a003c445479b8d0642aa306cd19073634a2193c08b0c1e34ac0318d3501d2034c06780d10196183463e8105134a34bc68e8d250a0e1a1417982c90f260c9c3cd87c1124e2054698460d8c1e34ac69a80e9008212e4038872f0e6e18343cc8d2505e60b2419386851a5d1836697860d0a0e142c695860f1a6d18360848d1d1a5e03a40678f2d1e4201042fa808b178e2cdc69584b321ca1f7446c80150e6a1dd45f480c305fa0bfc6948d370c0e18345f68d190aea056c699837b213a10741084bed8736059c0908e7097d3017479587d71a32076c0ef8d1b1a520e6c8604b379a5e034c0208d35097e23642fa872f0e723c8c3e08b371a42183c69b8d350cfe377c5b0cda11a612cde11482fb04f12aa678a8070872f34bc59b80e9020e31f469781091a3a2aa4690808b01a603445e38be91a562d841488f2b05fa34a41cb839d06912fa60848d1d020e31f40ee808b00ba34bc07484b30fbe15d48198d330e5e1ce47a787d70f8225ec17f8d291a6e3e8c8024b61806e034c2554b378a0a141c588cd2d210234aa554c08b03ba0bec8138f2b1e720dec284850b1a4e34a46998d37154310b484e4a4f85e60b2415c4a3d8aea2382486c1eb03c2346468e8171121a31f251acf2111563a3c7418d2b0bea12644e8c4b91a6926d62848e9c935b349c14a8d1e90f721ec68f49a580ca041c073497b81160bf43a4407b80f605ec4bd817382e6349a4c2c5070a1234ac4318d3282f705ec693407f9e2a09f203dcd2f02ee019c28385050a1634ac6968d37012a11548408eb300fe1b84307807b1cc925ee0cd83911a4231f41bd80bd0a0634c45e3819b072a0e2c1c78d291a5e141c25e8d2b1ef20d2439785f51e46476203fc503012a141c284850b1a5634cc69b8455094601fc808496f9a4e0e44690492f9f9e433a495cd2707223462493c1dd02f23462492c4b11a6924860bc8d30923b125c48bc5fb1a69243645b8d2501fa0104038872f1e4220ec69b85230a3a34cc6968cb10aea15a468c81751a6123fe08290e718fa22dc47cc04111b123c6020904891c3059c68c4741a0221d0246ec01304ed236607b8070919f062469348cb9a4a231e1528d26918703f4342853091771e8469a48b7896612bc63e818b1a6122ce1c88d268b4b146c2d248ab871a349a454c08b2335229e2ff85151e821e0c24b88a5802e3242451cd311143063c693489981fa0c0c2598846912b02ec2fc8f3d0f121e7c44a863b10ea34b244acfff1123142c697488d8d0217e443e88898116022469183db1a3521f617a80611e1a1e4c112822b058e25ec691487b8546349a43ac5f9018a076469787a11a5601ac28c84551d8a21ec694887521ae348c79e87890f82383427784e690f707b40f28d330b52346a43acd2f06361a0413888751a36076c0f18d1d1a3204140b982ae90eb17e406283db1a463cf441c878890e3000c007902a90cb0234282807290c707d428f85ca90b734bc42ac50510a33acc696484b89de47ca424cf7918f920fe7cf8d188f4317dc258868301fa141c41f87a1092d20fe34180fd0962141c41f87bb0a6120fe00b80090d060be407e883f064e0b1c2fb84b11e9e1e0c038827918fa348414b8d1f059235cc691483f89621a0c07e850710721e6a41dcd2505f203f425988471a4220ec41ec2951a4d20ee69284b30d06141c07e8d1f00821e3a41cc7c10a6120d6693883182ee05ec63e84b71a6120ae2838d2e905320a40b98d1c9053076c8608d1a904b3244695482182ee349a40fc6730561082e079820a88630fb4218481b826625aa40bcaa912de04cc50a48158a0e12bc298480f81d63d923fec04f02a91fbe02986c10d861fba3f9c05702a91fbe2278b608fcf1b0436180211f851ece0f18ed08f2b03dc25e878f9fc614c22e4c5c90bf217ec63045c9985e17dc61245799ec614b22bbc0531501154652684b1097e2ee226ac015092910c676181f907bd055e50389c304962a2a06ac5c91126039a042c7151c4900c629f8578804b343c25c8e5e803b02140ab864701b2007413283c501a9007600e912102ad00760ab8025003a10c406c80d70062154433d84d50d260c6c210840310c618a443a4551806223640128431010a055c00e83d30aee165443e8815106220e43f9883b070f3a2425d84f8806300740428031227a10c40ab801d01b2035c04980910cf61a4c18d838709ab4294012401d82ae021432388d90b2a0364018802d003a11c426a835b0dfe154486487aa81ab34246da86ff0f5500762188157010a035c06a841b0106191c06c802d003a024c0488cfd1f5e006c1f383e30d6a1ae437f85f308e20554244829f05261eac8bf84c3162110c60ab9145010b055c012801d005e23e43178431010a1e3c40b881b07960d1404182b119fa09ba3c7c01d005e10c43c7836504de23e41258085004a18bc3108795111a21ec04187b30772494442d47b3855a0a247cc885a8f2b007401784310f1e0d9413788f904960094317815707960d14158808311422ffc7cc88628f1f009447c862f0f1e33f441c478f810a10c40ab801d005e020c67e826f106a0f2c225c34505610216218881f0896021467e802511f21e3c41e88bb1d9620fa3c7c8c31349112e2188cfd004a23e4317881b1072092c87688a4810b0074017843119fa) (ReplayFast.packedGroup 6 0x7740f48d331a3a34a428f90f490a30bf469148218bea183c3ee8d2a8f930a4c68f47578a160c143a44533895a0c9469a8685109614ca33cc5050a550aee4678d1d0a42131c81782f501f2089c13c8f11116a34cc2849163011a214213fc2ff057509d620f910083fb022c164879281b7208468c40bf81b6348469783250eae31f44678d1d017e34cc0ff820103f6346469490d506fe09d205fcd2f0eae31f44678d1d0a120c9406d8d2100c2076405f8d1903fa07dc6948d1b0602022465e40bf9a5e14243ab8c7d017e12b433c8d2b01c61f240fc8d29205e09fa3e4c75718fa036c69087c905ea232a3e4cd1b1a5e14243ab8c7d064a320c2b588a28eaf02fc69786791a56038c25e8b60817f34bc19280bf0a1234cc3ab8caf18f91d862638eb28eaf036c6908d2f017e142469982011a5207fc68c837f03ea34740fd90d5064a09d665a8756817f34bc19280db1a42076413a8cab18fa02fc47a8d2903fa07e41008d1921aa34cc4508d310ad63ccc0ae83030ec21f2477e8586914332ac4508c7c91eb34bc1928275195631f405f88f51a3a036c690806103b20c0465ec0c90eea084465ac41f119509fe06d8d211a5e0c9405f81d906023eea05fcd2f064a19e469580db1a42038c0468089017e34b468d845503ee07e40fd8d191a5234cc13f856b0946131c6984cab9a5e0c9406d8d2119560224001800d1a3607dc0fc8d191a5237fc81b4cab91ea3474697832504ea036c69081d900e60c0417a8f790e6a1dd4210821091eb34bc192827501b634840ec88cf03de07cc63e8d1b1a5202241808072864b03dc07d832484eb17d433c8d2b04ea31f426286791a56038c25442758bea19e469580e304ea23d4254427581b6348418082751a5232d465e48f5998234c469a88f5000632aa660c679098634aa463c0710012125a33cc0db1a42231c68c81fd1a520c0469781f11a3a03ec33c8c7d0966141c38f85ff1a6e34bc4638d1903e2347407d81f71a3602240ec80db1a4201840fe8d29060207fc699867918fa12cc4da867d01c603846604679918e346433c81791a5e231c68c81ff1a6634c42578569159919e66978507118e34640fb8d1b0112076406d8d2100c207c468e80fb03fa34a418087491e8207fc69980e301c212b44da867d099234c42b4849921fe17d433c8d36918f34bc28380db1a4207646638d1d01f6231c2ba8d33040207ec6948d1b21aa0c041bf80891e5d231e6978cc71a3a03ec28380db1a4201840ec8ccb1a5207e468d8089199a231c3a48f41124a1262463c0db1a420bd46928d2f198e347428380fb0fbe231a666c0db122e3482665cd2f198e347428380fb01b63484180891704fd331e697850701b6348446781ef03ea07cc63e8d1b1a6634a407b85751e75231e4638c7c998317d433c4cbb895234aa65acf171ef123d606d8d21195e34cc2608f790e5e3d3c79690f91a5207f40fc8d191a3615ac86a88f49957036c690806103b23ca40448d1b03ee07e46554caf81b634840ec81ff04023464656cf391a5132ae41f8d288d2f406427645b9897e32ea06dcca301b60c9e07c80f5064b34744678c7c81b70384693829d052a31f468f8cc10e6e1e641938d2901b634640f88d1d1bf61e3469182c70d2d036e693829d064e34a417b8c7d19821cdc3cc8caf1a663d3c02e8cb5052a347c66387631e5a036c6558d371a3a07bc2dc90d5064a362c1648d2b1d1e348a193ccc71e5a32d40ec81fd03f2332c68c90d51a56036c0ae8d37064e43422dcc1d903e207bc0f98cad1a32346c86a8d2907fe057404481a30b721d22665c1d903fa07e41008d1921aa35ac6994cc78e5e330465b432985f20ca2660cd351946038c07a8f79098212e465fcd311b4234aa65ac83d1a3e32d46514cad83e207bc6564cb5966e31f4020837b01ea3eac3978f2d197a349c1c88d191f9632d265ec1fd03f232b66568d18997714246cf4cb98ec21e7424c4caf840207d46574c858aea126206dcc8503e6036c68e4cb7966e31f2642cb37190a022465acd1b03de32be6558d1c990b31f46948305195634740f781f51a3634cc28b8caf0082347c1498c8501ea3492657c1f51a66145c182805f03b23ca407a8ca39952349206dcb37040234cc28b81f91a3602240718c7d01e6036c6514cab995232aa656cf251a3532ae0708d2518fa34a420f82f701e620f468f8f7d058e0b2434b8d2299530a6469343298d020ca2642c08903b232147ba4ca39dce328c69540db81c6033c06d82ff060a0be46918d291a4a453c0fe8ca585320642651cc830ad62d82650cf0d112b1f5c0038d04911701ac00e80e721ae0c541858d231a423494045822b111603d48be8895097e34ba3a0c5031a5e12fc07b8530872f03dc6cf43278472348c1188d1f005e00a41cb860f064e1d0469543978472348c1188d1f006e00bc0148c8f1a5615d4699852320220e5c3b5810a9927183c647c521095532260fe8166990b01044d64c2f842230961ff8420831b15b40ad8d3103ba063468e4bed82123f125f4c29b1176349259bc29d1a4d249e25684a8911700742fd85f91a563f7c69b479f861e348c04583091a4a0c5c69b805f05e2039407080fd0a161a0c3a787470f3e1d94335863b0e1634b469985cd0b2a16a468d90d5034509fe0f4805f06fe222c3a48f4d0f06)) (q (ReplayFast.packedGroup 6 0x235469b47818e1634da34bc6070955182628f85191a66166469645118ece1e0c115844386fe09da194c035065234dc2218b110a220ca469b83171a420c4c691822b0742182448b82788c1314441948d37062e3484030811f1a360c3469283270c12039404483a1021a00d43c087830eca32ac3a444438a220ca469b83171a420c4c691822b061a349419383191a52039408f8d1b024604841d08bc70bea40c46958caf088609e2194c5110652349418383091a46348434b87810f0e17d479e47878d2e1e0428883291a4a0c2469083071a4608ac412851101ca00d42554697823e346c28883291a4a0c1c69183091a4208ac30480e50742043401a8f450eca0af40d1863b19250ca61948d2b0d2e348428880e5006a0a1c25543298d2e34843c38c7d00ba047c68d8511062a34a4193860901120e8428a874d0f320ca420f88a286530c9c1948d348f0f144434b8d21062a0c3c6918d29119e347420f83270f0e0a5c68f4875864e17fc64b887a908f3de425684a28d2f224403083270c12047c68d808907421d343cc86971a52211c63e88cf1a3a3d9c3408d34908f1824030811f1a3602241d087490a22039401a88471a5620d445348478956128c2fa84ad00e51a5e1938611911a34d2304c51101ca034408f8d1b0742009c01680bb018a079c0ed81e51a6634746949011119e0c5469b8c7d1a42182469589d1108d182605f8559911634d2288c035004e00b405f85591a42184407380e9124234dc2888d2d11e234ac34b8d1d17da349430484a3095a21d469a4609805a009c05f861101ce1a5c68e90e7124234dc5f68d250d06142c07486091a521564690811f1a3602244d5887c8d2f248469b88910d2d26ae4788d2b0a2226ac6964697823e346c0ed8696935717d484046978ab23484030811f1a3602241d0802d004e02fc30880e701d203243b485111a5a043401a869691e3248469b802d004e02fc30880e701d21564690811f1a360e842ff8515135634740ed88f0935703a446790e7105322dc4238c7c8a23248469b8511099a00b401380bf0c22039c07485591a42047c68d81230742043441489ab1a6524860168027017e184407380e90c1234a42ac8d210246048408f83a1006a2f1c7a486770bea40c433e8d2b1a6a24846968b6109ce464427791791a5e0dec28384b10a5a3f7413e4921805a009c05f861101ce03a42ac8d21023e346c1d0850d11e2076c68e88cf21ce22dc38f8c7c91e320d483f482980c2022441448a5871e349a308c8f50c2120a60f380c90ed24592308c6091a521844693838f1051184628185591a42018408f8d1b01120e84064874d0e921da47888f410c2234dc47885191a5634bc2ff88a50a06125c3ee84af124231f2478c11f1a3602241d085030ab2348403080c90ed2184469b87491e82043469691651a66147c69585ff088e20d424b4611821a323a304c11f1a36043430888f10ed21824647c5230a3a2142304c8f10ed2184447a811f1a360ff42ac8d21024604840198bc7191e17d48188d2b0c1232be0f283a1021a00d44548cab83461434649c59509da34b2647c67b0c212d862d784ec9623323c69548f18c2223d408f8d1b03ca156469080610112048c09083a1178e032469785070a0a34ac696903121011c962848d2e8c2323d430846098c12348a308cd370c221c92463d04509351c96392870b1a6520c62fc8d348e4b1c9401a90011a56349c2ac8d210bfe018408f8d1b01120e840f287491e9e3d040bb8831118e31f2392c5150a222c42308c5f51a6e047c68d81e507fa15646908121074200cc3048d23112222a2304d177058915664598123024200cc5e382910ab234ac303c6090c221af22accbc70246048401982910c0e34dc08f8d1b0742122c4788b3718fa23d439281e71a66146c6968d2f0ab220ea47ac3251a5d1c965e38607166e31f469b85150bea022439248f1978e048c09080330522181c69b88f118fa2fa469748f1805a009c05f80e701d22f1c091812100660a443038d370a2a17d408f8d1b01120e84478872593a21c92478c02d004e02fc07381e703b634cc68e90e721e620ea2accd2b05220a4c2fa85591a3e31f44788d3491ab00d464943a191ea0e8469b82f91945214669991651a59057e428815e874323d4178810d00662d8429085230a3a34bc6958d331a5a32ac148837b124a0e8468c857511aa214675e8cb0874300cc47a82f119560a445e3811f02460e841cd8d2921862142655cb610a4234ac28e8d2d088e148c6998d2f11ea031c0868035003e009c0168bc70bea34d425884970f461d9480b91650c0e049c68d4b61805a0bc401388f5006a007c5e3901716c219ec303c60720b52d8601a88f505e2043405f81230a9e049c68c84ed1a3634b433d85f50c1e34ac670891d8b9a34ca47ac2f1004e00b401980bf1a420c0c17a82fb1a6e349469188f5058a3e9433b48f59a420c0c69b851d1a5a148469584470a4634cc69782fb1a460c0469480c7021a0f6c68d91650ece3d04492891c91c307ac0f08d19114705cc68e48a183c226d23a0c5f9060609e43c487c10e8100a601980bf11c217d401482831a4100a60148325044a00bc05f83031142022c0468d231a5a0c1c11985191a3e269463e82791e461cbc7bb48a18606142c19282251e1900a6017802903d6) (q (ReplayFast.packedGroup 6 0x77468e88cf105102f647a80731a560ca468c83b71a420c4469980bd1a36043409381dd02b23474467849b18fa0c6469b8d2d0bfe111c69787dd0f4e3aec0c68d26824f0edc69081271a5201cc6958917076e348405e8d1b074222a441c412780e634ac1948d19076e34841bf84ab1a6e049c48b83a1076e3cc469044ab89560edc69080731a560e842ff8f31062234cc05e8d1b004e00b405f808d1a5a146c2d491b689570c4469980bd1a3602fc07284ab011a32cc69644ab876e34841948d1900be0e843a48783095634dc1898f0b1a4512ae0398d2b074217fc13e43b7876e0c3c691808b07420c2469283270652346402f83151a5207a43eb876f0956347420f81e9042112ae1db830f1a46022c1d083091a4a0c9c1948d1900be0c5469481e90e9e1ed418b8d3701ca0c4469980bd1a3601cc69583191d5634b42ca84da876f0c4469980bd1a36009c01680bf095634dc29180e703660eda255cd2f095631f40398d2b195220ea255c07317d234aa24dc5230ed50c6628d924286230c446908319064e328a18cc0bd1a360c641ed8d2301160ca468c81eb00e634ac2ba83a1021a3cca18cc8f51a5201cc695810d0652346418c81eb0aea0e847a681270f010c661888d21065234640f580731a5615d41d0837b195234946938327053a0a5418c8c7d1a3e010403887390f12367c3ce85f51b510c6614e8d35097231f2188c8f50621049e05e8d1b006a02340938d2c86230ca468c81eb00e634ac2ba83a10347245c09241278a3a06cc2764125a09e419c24d40bd80e634ac1948d1900be0e8404481e3017a34840938d2506220c9c2fa81251a6615d4289874f0f3a231a092c0731a5620ac01681271a4a049401380bf064e0c6407383291a32078c044805f074204343a38765034610b62ca83b6824f049c69b80bd1a420ca468c81e3011201cc69583a1021a23d469785071a4e3b9c7978d3306f60dfc5508d288633049c69b83291a32078c04480731a56017c1d085030a3a148c3a78d2d1a6634bc3ce842c8623049c69b83291a32078c04480731a56017c1d08d25064e0c643a7879d062214742918d2d1a6634bc216c4470aea249424a4311817e049c69b8d25024a00b401383108633349409281271a6e009c01680bf0a060c468b780e6824b0c9c0938d37017a34841948d1903c601cc69583a1021a02fc0728319062634a4691837f0a2204940d185130b2a2472093c8f500e634ac28a80bd1a420ca468c81e30112017c1d0874d1e22049c69288751922225463e41278652346405e8d211a4e01cc695851503c60e84044805f0e9a3c442ff829f22ea347a05ec8f5033a02f409383291a32078c04480731a560e841888d371a4e0a7469a8c7d0bee3e0a188c089065234640f183a100be067405e812701923aec0868033062e0a441bd815a824f01cc6958329004e00b401980bf0a0614542898d371a660c5c14880e706be04a42a783b6817b02f469a41258652346404481e3021a0e8479740bd80e634ac41588f50bea0ca468c81e3011201cc69583a11a4e0a747c18c7c80e70ca468c805f017a2f1c25580731a42049468d81e30742022447a87470eca043401a801f004e00b405f90170c0e153c0d186091d8a17344284125824a049c30340738c0a31f425585f50b4e0ca468c803506fe01cc69480bb03d6078c6998d1b0a3e0f6c6918f3d1e461cbc4234073865234642d3837f1a520e8425585f5017a0c441bd80bf1a4e01cc692842d083501ce3028c7d017a12ac2fa83a1006a0c9c3058521094612b443880728c170c9c05e83291a32169c1bf8d290c2234da188c30b062234946918327115118162d383291a32216c3c384ab017a0ca468c88cf1a3a077469783250bea2f1c69382a50546349468f8d35192e22340448d371a36182c3028ed8817b02f463e85a7065234643af885b9a520dfc3c3cb371a411d7e05e8c7d0a06009c01680bf0ebe039c18c88911a6d1d7e040885a817b1d7c05e8503006a211a3afc06d0a06169c1bd83291a321cbc7918d2f0a1614244c28d371a661e1c690837f0ebe34a46938aa102151d7e25585f50b4e0ca468c8027017e0dfc79e8d2921ae348a255c0350ebe12aa41cc3db1a451e261d08e831a46022c6cf475f865234641d0810d0a06147c28c8d331a5a34bc0f5808d064a3ccc1948d190a3e34cc01a856b094e130c69845a78b4e147c69983291a32140c0f58d2f064a04341d085191a5a023479745a7806a128c25685a71d761cd42628c7d0ebe34843c48d25064e3de23c3c50b0f0d1e2643d88910f0d1d7e2628c7d0b4e3aec39a875f1e2212b41d088390f12349405e887a8f1312b41d0878900e120e644e8789800e09da2d3c4ad0652346401a80bf178e222c69488a3017603140ee81e31a3a346c4678125024e31f42d38d2109561e2481890e70ab3156469b478990f634941d08035178e12ac2fa903104fa34dc3c486831071228e1948d19021a056a445c3291a3204340f4815a90fb21c4798487b86523464086887b061a0c2418583071a6e34846948d231a6a17e46fc8f110ebe40da43dc3291a320e840868027005a02fc07389a501d204246978c7d1a3a07740ad8f2f1d76000c39a80710d2f12fc69a45a78652346401a8bc703d607740f18d331a3a346c2d381250d2d20966548d208f0f) (ReplayFast.packedGroup 6 0x56c78b8f76824f34bc03d8d1903d2030463e801701d203340658027178e349c1c48393024e347c02086971b3d049e118892e81af01ec68c8d2903d2005c07480c11e7231f205fc4bd1ef101ee01380bf02ce25bc06b8d2b122e049c69282f5018231f406b8d2b004e02fc0b3807b002e03a441a871e824f009c05f8167024e2294694412781ae34ac01380bf02ce01ec1bd81271a42245c00b80e9018231f418081091a3a077c69784b310f9049e01380bf1166059a06bc17b1a5e34c401380bf02ce01ec1bd801701d2034c0608c7d178e12f406b8d25021234740cd8299071e0e541c58d211a520d2418081df0bea21f206bc0c1002e0c6c0b9810a802f049c695818d002e147c4708d32802f049c69580c118fa063400b8d1903d234a40af80bf03c6346c048806b03d634cc8088558802f049c695801701ae348417a8027017e059c1bd81a30e5e3c8c13e81fd8bea3fa20d1c1271a56030463e8017064e3de42568fee831b07f4691809302be049c695806b002e035c69082f5018231f4193805d017e11340c68749011a34b428c80e7062634dc0d185f510e208ae2568eb28347035c690883111f906360938d2b0346128c0d181271a561464696808d094e17d40c641fd82be049c695801701ae348417a80c118fa0c9c02e808b045622a488187490bea1e4422681a3214212946968d370c760af20d1c0c118fa005c25681a2831b057c00b80d71a420bd40608c7d064e0174650415f9a5e1c94699801701ae348417a8327018231f40af818d1a52049c695806b0a16141469b8d2d012a40420afc027017e01ec0b341279a5e005c06b8d2105ea030463e83270966141c48b871e81af005c18d80c118fa049c18b8d371a5e035c41d8d2a81af035c09380171a5e0c3c69182f1064e030463e8d35097e07f41438d1f2142057a06bc127062e34dc00b8d2f061e348c04583151a520bc406b8069064e030463e8027017e12b40fe8d1f046222ec6958d3504f634cc18885f5051e059c68c81e90f3d09ee0608c7d004e07b42dc803b057507f602082c904523e5c038415f8462030463e8127061e348c18b8d3701ae01a40138d2d0c76016401c844d1a5612e42fb828715d9049e6978069002e0c6c0608c7d017e34d400e84bf01ce049c1db8d2b0f4234dc0fe85230a3a0a446998d2d06f60e84495857502be32c4002879d0e72019a093c0c118fa34d400b8327004e02fc13d8d2b0c1e147c28c8d371a6634b4144828302ce049c194427b8bea030463e84bf002e0c9c3d08d370a3a1442093c1eb1a31005e00b8d2480cf12cc46c40179a6a209400b801d017e17e42fd8d371a5600a618682e8802f030463e802900ce01a40358d1911ea348469584b9024e09ec439837f1a52349c14f8d1f044e0104038872f1e423c8c00b82791a6e031c5508c851a6509ee01480c118fa01ac69584b900d2348447a837b04f6347c14f8d26824f030463e802900d634ac25c80691a42019c47a8771024e0dec37083a9053e347c13dc27b00822aa2093cd2700520a3403580690c2e030463e8d2b0972019c68c8aa11a66144c0938c84851b030463e80691a42019c47a8d2906020632014c5331a6e00740608c7d017e136c0148d210c2e169c3a280e71a4623d4185808b1e7a34a43c18f230e5e3de40608c7d098234c445a889121f234ca014c4db0a6634dc00e80bf0e6600a46958d2f064a15cc3e440298a06009c2508d2f0b9a00ec75b828d005117360608c7d1a5e12fc33f83250f1d136e26d88248ae7030463e84b90082140c01380bf209201c4696872f0a363c846998499190a24ac51e44db8a6634dc0608c7d017e0c0c2d387451a4623d479e8f230e5e136c69585150ae5136e49384da8b4f0c0c0608c7d0a0623d42b98d2b0a3e14646978d331a5a19fc25f88650e82079c0f6822b1a3620e4694457389721c7a299c01d018231f405f830d1a5e039c19284bf0a42147469585119a5a3e443ce873909b7030442442bb889a00e206dc2f90e9103064658d2f0f0e036c17a83271a6a233c68e81dd018234ac28384b123a903064678d1d03ba0bd40308d350d0a0c9c06084db1a62131c42a874d0f323d9c6948d27111a0a8c69b82bb1a3d136e06088cf1a3a077417a80611a6a1a14193801d00ca12ec4da8d331fee020426d850b0a0a34dc69690110a6634a488a87be89b70bd40308cf481830bd469a808d0182003c69684550a32136c69884bb11861eec3c18fe704f1136e04687611a5912ae28e830d134907f618d8d370a3a34b42918d33124a111c0468063064a140c13882310472347c69182f3121a07f43a687490d0a1e447a090c7092a125c31e85730c050ede6928685064e148428c8d371a5a0edc11882391a3e3d2c69143b78a3234b428f8d330a4234dc193802705220e8465b8329897e0ca21d0c1eb03da1832194c08d05f2140c6cf803b089a3ada188c51f1fd1005e7918f211922005c86241a3864e3f5a0c6cd1903d220fa093c4b90f4e1e7475d87391b16001403a412583c243ea05ec41f042101ce79c8d20804f01cc695882b1a5e23d405e83b71a4201cc69583291a320e840138d1d03ba068a013c0731a560edc69088b7005a009c0928d37062234cc8ab8d25119e31f448b8e00824b34bc0398d2b076e34842ff88f5017a0ca468c83a1024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41b407284a7168a163c4108ad910522b5434986b90d6a185419d8299058a3772412c6b90d6a2092414d06d15ae471456a48218dda01ac2c684a301b23acc28f906d01ca129c5a2858f16e241b45b68821238a2dba410cb6d104243f435c86b50c2a41d43498e6d0c763874162915b04ee405a410c6b90d6a18bc4108614904b36d491f86148ddb16342518eb30a3e41b42538b450b1e1ae435a8ad11eaa1bb431786310c2a2dbc410c69316d20a4c6da46ed8dda3d5240fc57d1ded20562938b088fbf04f40a5803881db076c07643b78da20eda3e4c1db1b31110e18084428f6b03ec40a47a9811647fa3d0c0f51ef11dc60198770814f0fd405347618d6e1d823cfc50d192917c625f88f8851f1c641474239877a08e2255c095095508de11b85f08f2323944c8478f807a474a3c4c1b914e11e1e1da8fb284fb071413e413f87f204fa3c0c3ef20251df61af8e728ee3007c76a47618a9a3e3226ec14915610d761ae84dc8ebf3acc280475d903e0aba3a0c1011b211cce080877c8b6b015477240ed81da16d2392c1e3237d1c7e3ad878311ba40da34bc2cb239518f6029844f09f6120a214c429086a1c1a308c5a91d61183681d8dfc8c1718845764609863e197434446058cea006a02dc65107ba016c80b45eb8dba465414a917e8b9b3fa426545b9877a15522d3c54701bd15ce2c880848ab3147c76e453385820f92288c5230ced136e36e85db232a2e645bc44c18ca241a2252c6c11cd1126e32783f3066e46b2217c3951d060f7a1fbc3f7174619845d243f78cb2196c5d043b78baa198430142d781360b5a1d7c3ed05dd0e869198698872b0c54148439383f2106a110c22107110e3e91885ea819b033430a438b87de075a1c4c34308890dde28387de867f0d7c1ae914086531c548eb4327812e0b2c6a84325a05a128a189c033006e482c83b84848623015c803430f92223d442ce42fb8a1e437a033c0670a0e4632174c1d3009e074215ec08d0f510aee7de8f4907bd0a3e1f9864b23dd0a3608c81b484fb04640f781b484f7013c05a4017802e344413d862f0c522e5a13dcd11173e179468888ac84ef192c12f907c84bb152489342398b221b7c37b420b82ca0d6c8f241fd8e32192c19f41c182060aba0d1c3fb03a106361fb825d204505ee8e4850080d30254034831723d105ce04a851b21e101ee03d8d5f1a9a0b246ab415f8dfa1c1421e4127878a4672085c2010b95036e3288b2481af3d5438640cd8d721ac41d240c78a1207b43eb40c581f2036a061c1bf1e6d0306087837f1ebd02fe1bf87e10eba476203dc07b1c1e0b346e9407b859e0b2c6e6407381f64082013c3f1075d005e57490ef15d62bda008c053240900360068d21195203040088026801b349c00682fb1a460c04694801705ea01ec68c80c118fa004468e80c301d201cc68f80411eee1cd43ba83db1a3630bc7e54073801a0bd414f8d248023003400b81091a4a0bdc69482f31a460be469b82f51a42031c03d8d19018231f40088d2b00e61cbc51a8575093634ca039c017021234940088d2b001a0bd469088ff1359004600682f71a520bcc69182f91a6e0bd469088ab1d1d003600b800d00222614873401181820044013c10b002d0046013800d018a01ec68c801701d2030463e88911a5e34dc28480111a6634846938aa11959009e00680c500f6346400b80e9018231f41bd80271e323482013cd2f002320ac69585090a1634cc69b860f0621003e1aa8376801b003c06b872f0f1601ec68c81e31a3600340138d211112004469283db1a4626b41148a4e801f00340138d2111120044692807b1a32005c07480c118fa0174794803b000a01047978d1f06f6003a013c0c118fa009c68f8227002e03a400680bf0e5e3c8c13b878b00e634945278d2304f201ec68c888907b639240f18d1a804f003403d8d19002e03a40608c7d00ba009c20e80bf0e5e1cd406687751a3a077410587d70112070205fc01701d2030463e8fab01ae000c05f40cd885e349a013c0731a4a003403d8d19002e030463e8889017e078c0f581dd1a3634cc68e90e701ae1cbc79180271a56226469b909d06f63c2c41c4027802e034c06680cb004e01642268039044a07f413c40d7802e01ec68c81dd1a3a439c0f58d3301d2030463e8f79116e12f469588b51a6102fe0398d2500f6346400b80e901a6030463e805d0fae1d247948b8f0e5e1e0c0038f7904f212b424985f5197501ce0068889002301ec68c8017021234740ee8d2f01d2034c0608c7d00ba1f5c3978f79017e12cc65f400d80f6346400b80e9018231f469481e900e6328c00b80e9018231f403d8d191a5207a403980d700f6346469481e9018231f4006803b0082347c007c231002e034406680cb018231f401382910bea00e4902844d1a5a34ac7c08d34801b01ec68c8d2903d2030463e805d002e03a47948d2900f63464001800f001a347c008872f1e46110c41e8d208023005c07480c11f5631f2006c31b0182090c15580171a52035c0938d1d21ce022c6918e83018231f4008800d00f634640f4801701d23ddc0af872f0e6e3c843cc88211a6e100c8214127818231f403d8d1903d2005c074841f1efd035e03d8d191a5207a400b80e9019a030463e802706f6035c6908127011602340068d231a5a08e47528d1f02bf) (ReplayFast.packedGroup 6 0x16ec5b5906d21023b7258fc04b0c4218bc56e4a9f819a24661f4840d123128c61a285e292d7163476e4949927e2da241ec71902be1a423c3c6c30a8e1af22f1c705215d054e16082e68287054c0a145e1889a2d122aac4130aca11943ef441388f2249a1c5c5e307150ea62e581fb0b650e2e35b85e1185d097602c92028097033412e83b3068a1ffc5ff804b05121b8400e8ba3107a1e1c03e84fd08264094073435d899a41b212ec25d06ba2abc3178a9a86bb03341dc838b0512020c3ff82ad06360cec121801b12d62a8c4e482d708d62a7a12ec0cd107a0ee414486e117461b9400e855520e616f4361825d06b60ea41ae900309fa24bc03c82ac8ac318bc5184555907a0ff41dc80830ac10e2e14486e1019a00741dc8ba3107a0e2c20a8413068a1ffc03e807901ce13f4812438b87161b942a985930b7a033441e85550c5e252454d483d87720a24370801d1eba42441d1883d0a42059433780e7162201f43ff45558716154c55786e50b2616f41dc855512930ee462682890dc22e8c00e83fd0ac201e427e912720a20d6c816438b871603322b0cef10ffd0e2e2a9882305121b8400e83b901062e8c58f87ff055a0cec1a388f307160ff400d8d8d0ac215f4451819a8ac30c6c2b08ef1141d1586210920d08150e2e1dc82890dc2007484883a3093e2e7211bc949230903365cc86210c5603345c54193803a0a042308038819b2e64315862f15c20e2c370801d0512208c1dc808317461ffc15680cd11e6207c11b8e9f0696033c5d086c30b1a064c2b085b497432e643158b531492233459842379046007437083b905122e8c04182ad103e23cc11b8ba0933f14fc5b7438b973218ac4cf86e105120ee45d1801d1046020c156881f0ffe03345e38d011d3e32140a4838a990b2e64372862b112a41ca63ec083077200745d1892f0559050e0a18038985f1f7c2b24bf1855e457c7144be988c21f7a066c6e106160c340664ba386be45225d0c3b501061ffc198828917412e665c28b990c4a2e045d18bc7881a0ecc2aa4ba38c4a2e041dc8aaf05121b84411835b0aaa0ea41fe801d0106058c156881f21d227b25d0c6e10c2a414424f8676973b05940734b9995b618c45c24b7d9dfe2df456d4b8f94662ac25bec62b15c124061f8890096f72b442dd8acc96db0fec05881d2924319644904b61943249444e643399f32297a195c32b0672039a59bc0d11d412c9607b90488e5b1cb483642158336065c10a816695ab249c1418b7884bb1adc12e487b86862b5206ec0dd10f5200606e8800914f037445348a581ba22922dac0dd0b69207e06e881e8fbf03743ef483f81ba20fa432c0dd10c90e8606e83a080b7037402d4b1181ba3ed219fc0dd067d05ce06e81728627037418944fd81ba13f2008c0dd002124be06e892e961303747524af781ba4932575c0dd1d212ba606e924895af037483740d581ba0352511c0dd14452b5606e8fb6956303745ce433d81ba0cf24bbc0dd12ed2aa606e9156954303748c1478181ba1e0209fc0dd027d2a0606e8eac94e303749024a3381ba28ca52dc0dd16f5293e06e8c9a947b03745be4a3581ba2fc2479c0dd11e527ee06e901693c7037485f49d181ba41da4dac0dd228126b606e914e8e8b03743a249ab81ba43ca4d2c0dd21ad264606e90f4930b03747d2496f81ba412a4b4c0dd202124ae06e8eae81cf0374073403981ba00e2493c0dd1d0d24961aa83c52159248691386888653192c194491d8276171606e85c48a73175429c491787de464a486c507092923fe1fd80b10ca20bba05dc0bb00e123e60a38f6a91eb078410648f1a1120662343c6570d0d087e10f8a5a8e4f015c39348e58a8e3a32470c3dd0d7908861e5822091bb0f0476d45df93c6160c4e542318bbe08c42f947db89e21f6a46ac8d5037a06ec6c048d5801a06e46a148cf932616ec4c548cb8e021bec34748018122200243ac8751471231e262894480631314018894480cb0b246a24031898a0134540844d052e01944638fef01b20a0c74380310c0d231e2428481117719348ca48b7889a131406984a29167398c73784b11ced22b665c815c8933145424c48ab87da0f7a454c50509e214ac7b180a0914f1af4452c54f0a9a00e2451c1f3044522662858fa088670424219834a912b3a2c5c9489186fe1e3417b871f0f2d223606980cf0b95222e038878f007e0032444c51d09cd21f60d9854f025121ee0498e5690ef15ac39241258a0a03ec0928f1e8927299c546849314fd21d62dd8a2e90e70fa41ef4871813241b21cdc39b07291e6e285879a90cb405c321485b93f627fc30f89f890ab07c40b34851807e03cc7d5484981160bcc3a448478f3e3e9c658483f865e450241ec6b50d72185241dccc50a0120e628e84e8906b0cec41a417b8e0a05ea41ac6ff09111e960778f350f4920c619d848890571a042104829811e0b92412c03500460552410c0171c95207e129825f00711bb676487f285fb0c0417e8de280d70484644403180d6405c35d80310477015c2b240318d721ad42c684a7006208ec5bc40318dda16342c78821103e15f4018481f8afa20a42538b45159a1b244b48b4d104a207c5a9482996a200c6245803090433acc251851f20da15f42458b550a7e3d5443b40318b761b2401846ed8dda16342518eb30a3e)) (q (ReplayFast.packedGroup 6 0x4c44ad898124a224e2098c143056e17d433e80cd095a012c1a8863315f6276c53c87d501360d3c39c836b026202e403a80830a7a322c1e58aa486a3050c066804b082611947cc8351070d11964e08a1f14f5104e0a180cd068a0ed47cc804b14ed0ed612183cb226d0ade066846b056d0e1e4e3824b15490ade0a182b714490d46041853c856f050c15b80cd1eda3a24041853d16c90ade02589c114f229ec50f8a02828748b40a1906b1189050e0258143056e25848768962856f050c02582b7148e43b450442b78096064e90681578b0229fa0a1c04b02ad03360a180cd03261b943228016819b064c066801d06a1033606682b686a309946e486b912ed081e1ac8976834b0fec74d41938326050c0d28add0c4a2b820d2c1a50326285a0d2c193166e050c10383d306a20e1c1a78add0baa06921c3c04b14d218845354207966e050c10383b503260ada1a8c1430c162b9a103c207166e0d4436c86b71f32090c6e443518096064c5334207840e18840c98b3700962b9c53482d7869e44d429a86d8840f064c59b8143009629ac57689cd12e60d3c1038abd05ae15f41b5812b21261fec56942d78326050c0258e8914d5081e025814303260d4410341938c5218c40a1804b019a2a5c36786eb0b062d7a066cb370326050c00e80cd0c8e11a423e82d70afa254452d4193966e0e1c0a18193076b11dc1c5c64b067620d413083b505dd0e1e066862902860d441c384bb133627bc27c8b0c870f050c16bce8905ad0d4623b8b3685af18a40258a8c819b050c3178629019908ee1fd864f04750ade0a18add0c422b6a145cb1f05cd08ee47f82ef015a42d2103ca6b16c22b920a1c207124a050a103c387166e050c103823b003a0a2c121825304be249c02582b70db2285a15bca6913d62802145c387166e050c103823b00962df419d864b07f6007417382ef058202b44938a6520c61baa11dc01d065e11f42348a80840f050c8c4804b166e0e1c53386cf0dca0adc10386eb0afa1f8c2678edf0b6e1cb2103c04b166e0e1c0a18a67056e0fb400e8e890afa0e2c11d86b30d7615242a5854708262de4160828b0862081a11dc3ed003a159411d84650fbe27ec16083df0862106c3a580e509450ade1c3814303fa2df20a1c387166e0adc5be814306a209942b0414385ae050c1c386e5166e012c53386cf0dd615f43f1814d2126133e2018b7b1de50b5e26783870096007459b82b716fa11dc0a189bf14de297c4ab8a630c360c8404d83fd05ae090c169919508fa11a415987051561186e4df8a6f21d2297a2b0c01d1479050e59b8387056e2df40a1835186a2133e1c38b37056e2df42ed847d08d2285c2b086d886a30e1c0258a66856f28a46da8265070e2cdc51484771b6a090c1e9861b1462012c53689bf10ba218452f89571402298c36484f9211a0b5416b80fd09a2133c31d82b70e1e0db41a8840712f604c4391461b94522cdc32386c30c3528c67cc8a1694530e1c59b907314522b6c77083871396494450b4a29809639fa4c5c66d0d25158600e86b315a90e1e1c386310ac241ca0a1c01d210e3c042348357028515862c18b52870f0e1c8c485608bbf35fc67784b91c650e1e2b08b3708ee41cc2c183d30096177c73f898b070e2c0a2cbce89151515862b08e890c5e012c2cb48bb84ca22ea4eeca311eb10e361fd84a4867f176c8bf844d16f108d6158838d0555012e11a804b08e20cfc11a804b08d244f4312863115b90cfe11a804b08e20cfc4ee862915c1277619f8a2916be27745774a29846a0cfc02585db174211a48934235973a08d45148625165928a6318833f00961b842ed828914522e848bf865522a2449c5608eb30a42115c3668b5697e316045a74b9d846a2e74364905d0c4a2d3a5cec33f00962e745d0ca290dc20a248bf8521239a007474c8f5c973b1b240258a290dc20a248bf8521067e454432a85db0c62449c759845716af172c2d68b7b0e1923c63828aa0846b0cfc11a46cb914a16b22cfc265204510561ad8b7e84af099c12b80388747020c82c433f867e012c5ab8647003a2a8404183b902c604e48448196867f2d5c0258647003a2a840b183b90106451419f88f10d960e8a19fcb570096191c00e8951067e1b04370828918f90ed66c881031aa50e8e2cf869282cb0ed420a816507452e262c08b43193e28ba5b2caab0b022a8a5abc04b0c8e25441e9801d0772451459b846908fa249c3ef8a350072058c0949089032a065c03e87f4966f1b948fe459f966e45bc2cf867a963f2d941754a9f803a17cc4f6c47d15ad274600e88a388ce2742365c647214e0d1c451469981a6167e071822285030cec3258698819b033457241a58d9648d4353836b0afa14d40d241938c5e3c12066c9dd16ad012e54f8b1f155e167c0258b890c522b6c1dc808301be11cc359854b03262fc2025cb1f13322e243148adb0b3e012c066801d077216340418b4d08d62c2c5ce89ed05022e845b4853f1d2a2e0a5d0c58d17d2424a4f6c2af055a0c6c19d824305ae27b25cec5b7127e2da42a390930b5a1184840915c8b3f2c7c2cf4237846e245a5ccc88d10752e2658f804b17012c7e0258b1f0772188400e90730afa2d3c2c08b2d08d62c345cc8edb148a3bcc1fe8b9d16d63ee45c44b9da126052c50d846115ee27ba5cccb4f0b6e) (q (ReplayFast.packedGroup 6 0x82606c8a228387426455841938dae14e20abcfcf02a3015c24340df86960ac2066c6c5062208fc803405b801e3bfa00cc6e9001f012c00c800f02ae41ca00cc01908e2033200cc04b02a218ac545800f801e033402d801908e6007406f89270d6e1acc0c9846b0b4e0544312862b17020a0c30a865514862e0c5858b691f323a4c12182b322f5016e770800f801e3a2402d819383264624104801b0031064e066847102a218940e18e8882a3003c0258a9102a2091c0c986cf001e033412280df0a6a29241a78b850d4e179c1b44151848e064c00780cd003a0f140a88252848f03342388245801e09da0c9c0cd009600643628193051616340a688dd01060f141da913f0336033c084915902ce0abc76e83590c0d064e126801d019a064c00c422d8dfa1bfc1734209819a00740c9c26503260f141ba8371027623c20c9c35706b226d2096c2df217102e61e283eb123a3daa00cc0cd003211c405c82470c56290a05cc019019a11c4066801908d6091c3158999017215f40258019048e18ac5458b0b17063744095909316d2134c5a6853f09ee06f42d040b9845a091a00cd07305ae0064066846d04110066123862500960064546834f165a46bc4cd40198412091c31280cd095a46240c9834f1d1202e416d8b2f117a25fc4608af913b2026c7cc8dd10486011c122812d0106423427c84d10d0a14a400c82d3231e3c4415a8c8b11b609e414c8c8685b746bc5a1415782ae29da129c05b1d11091e066824708e20a2a123c00f1492091c126c00f04a5091e066820908d6082416d8317001e3a242be834f0d9e37440958f992126093412385e70d4e267c095811321260d3c36785f5001e2d8c58288df1696134c2a290531e1e24ec17f848e862f003c0258a9085b7003c5c242d795fe2892145c00f00962a4413bce8b1d11064e0258a770326257a129cb8b0c422e12116c62b0096165a104c00f20e6016e745862b0849003e116805b001e192c066804b003a0cec1d682530411097e0fc8f9c845b003c19d8693019a016c00e822d04a7097c1298927049316345f48564845b483c307896a80b708b4066805b001e117c02580db03fa007419d88ff23da094c40f8035003e1e044b68035003e0fec0d781a906c6219476181f305b6074a116c00f00b60fec066804b045a0cec325918904c20822116c00f00b6029406690730afa48dc76e4209a41e3a0c17340a587f602b413b405b801e192c066804b003a016c06880cf01a607f420d80a508de02ac280845f15ee13b2052c05b01a6034400780cd06821a4c33d85e3024e020405290890996127424340a5814a09da02dc00f019a016c19d86930a42422476e405b801e033402d8127a31211b41c5405b819a003c19d864b0096020c09383ed00b6082414582bf045a0a44907824320e610943108b89165908b6007864b06760fb402d828b056603340418127045a090c124865520e610945c48897165d0926578800e80b7003c1f6833b019a007434982491e923ef41f188ab08be016a124c00f019a0fb404181270c96007422f914701ce08b412f89fb08623e6c16d80990a0108b606686c90106003c19d86930556183c8328edc84130084129919e835f0fb401a801f1562278c15f81af01cd081e04c85b083872fc45964131a39e2daa007c01b019a003c23880cd0262070c0078317076a0c5c066800f040e0824041822c841318841048b8305ae2842116c131001e0c5c1038249045a2ada124c53d148908b609883871425081e098804b151a188454541c3a2de08b2007c0cd003a11943238aa112a2070c1b1800e83870334098831720e6118423282070c8e0074550804b03862d94104c4031fb619842fc91d1148d070e0868a6114ee29cc4378a8f140e257c43589c312963e4c64f9107049209140e181ed0a1e134420282091e35081e323801d1542012c5468083040e29141a7853d06d6206c5534465862e012c09886c9019a11943108b830cc21754387864107fa0acc70a899916562a2c8358a4288c304c4066846d08c20c5c025801d08ca188422f846f13f62dfc5c1446597022a3404184cf148a0f1423244cfa4a214f44e4400f87d609947358119001d11961aa83eb07263ae41998255085e3bd2230c6490dfe178c83a87ab068e147441d441383662aea1fcc36310f90c5e09880cd0096020c1e582b7868a0ac41578673062e0c5441e415182a20fe41b9847308c2293a10ac1490b1a037c2a582148263006c15b8131019a012c1e28412876b0f141da4413803a0d541f58eb91ed60e4c76381190cde0a1c8a688f2876b020c0a6858d0336065c0f8822287270d541f58eb9076a0e4c76343b586aa0fac75c905707bd0d4602a8038856f04c406683f10d4a0efc48081f3068a1c6400e808304420abc143898b01cd04c60668131056e11c448742b7819a04c46da824308e2012c15b8f9912b62d644ae42b7819a04c46da824308e23e64121804b193e29da0a1c3e9171d04c609882b702860d445078edf0b6e0264836887482870adc1a886cf068a050a1a8c04b140d0ade15b813106a20e1c06680830a7a2aba1c3c34f0d9e3a241b5857d02560da42f386a70a6a15921a8c0cd068a0adc1a783b506d10ade0258a8b0096286c4e14143856e2772098c1430262289215bc3fd066a1c3a098c1430096) (ReplayFast.packedGroup 6 0x960128d888b031b7c37986fd232a176c35f828922fe1df42b0c44d04ad1576233847b1469152e53885008a530acc515431193c204cc4a1426d94ba187c52b4165810602e437082890a521ffc188816510f6127c1369034887310e45c9402f805e00e22a4c58f1d5115162c792088a73024c04782ea8a531b841448ba31046207c18844f3812620a2276cfa722e50dfe1419054835306a409c81d086a703f407a8cee84b70fd41e5835282a7174412d402f805e054a180c37f060112861e883be893b02e47f240c1808e0302225c0fb11410c06180871e888b0f6c8fb43eb85f226ba1e3ca710d950ec62de859307610f1607888a886af06cc1ab43b18772392a1a9c21d08890c4604188ec85ab16cc87585ae85870ac402690b484c711d42318780834b27ec52d89270072158c0d2419b833621540cb4255857606364c2869282870b0c0a1414d81362782096cad7114d0146028812c81731b1405c8cfd07d60d5424e83b10dc20a245b98eeb2046045c12a892e817302e47f686c5093a0d4c36f818d029a112c188418d8172127436f83c712463baa05cc49d031a006c24e83b1031a0b5405c864907d6408c13182551dd60d5467e84a11d8e229408c85c509c214a216ac4ed07d612742cf902304862e1c5c990d3171902e627980b882af27c42e640b9878a02e41aa83eb09da055c72d8b9104cb2dfc5c641579dc20fac1e28eb906aa42b47b580b90256099412184ed0d8a0b5436f815685ab0fdc16a89a924510b5629c8b15134e0b544fc453d8dfe397229cc5ed0d4217442ad8b408a532e642d644fd80961ba2276c49d09a3012c77f44cf84e2174430143cf8cb60f3a250ce6b051a119607082c508c912761e280b8891f2bd455f84d315b111ce1ef841b08cb0f7c0fc83e488c30394148445f9fc21a3a1f8c57f130d0efe2c78f9481730fac47c80b88727039490043738b223e52143d1db167906d60208b2482773e6c2e540b9850e33f405c892502760dcc01a8355036a15342d683f10b95009601284bf1a2e340a143c28719fa02e401a892506aa04ec27081b506e703841c9428799fa02e401b8f6b124a0d5409d83bf050e3ba404286dd030a117a143ccfd01720d543628465050e115c1b94287877e11940418cfd017200dc492835502760a1c22fc42f08c10a1e1df813b124a117c143861688cb191476d847e88c30abc199839288bf19bc1c943f181ca0e4a1dfc13b0c8a249476d83bf07e211fa143c28707250efe322813b0e36249436283be8897164451d443da48e0b9a1f8c0831346164404283f11bfa1a642e6414f8562053c15644399cf62b8a1f8c0e10eba0384067834a836b06d432143bf8ca61c1a09dc02701060efc67e8925017200dc09d8459216d04ee46e8027137224941df83f119fa02e475c8f6b06aa00dc0958083027610e4007843d08b20f7c1fe9155089511667c38d73055d112e8548b90887b22542ae8b468277009c04183bf02760ada21cc05b077e009c32289b91d72090c2f78b8681af26a406b442587ee39421bcc3790759101648285ae870f10e48da43798262187c4a44373893a116437186bc86b327e431689fe828f365c715837f1bdd019e01e8066819b00d42424027880a0e1c066843d028e0efc20280cd07e2009c1bc837305420d6410e843b19120652202c0cd084a1c5c2024425884a10f646e8592884b03340a385d6880b08740a38404819b2374066438b8716334a1f9d1df15e50f261cb8d9f01d635921e0c3c10bf217ec71d43c19bd617dc6fb439d81ee3de21c5cdeb06df12cc6f7426980ae1212110c60f1fc1033613483f10782033421e83c10e320fc41c58f6a819b0f04134844b04d20f241e0871907e20dbc7808f59068a0954157813b07e60e74066413b87e23d641e08345055e0c5435282190e32088409d8cfd11e6039c250866d24810f261e0871907e20dcc35a83c9080a08642c98424880b0f041f88405087d10f61bc817d20e1109677584248867371c6a782cd1bc510c65bd8e2d1b360dfc6f9438787820fc437c912b030a1ad4859426984d20e1c56f4425a302065a134c05b083a09a2202c37300d606421f9c2af072a10f21ccc0f304210e262ef8398839b07341c480b2876b15d471d439999e239142598e3884d30f041cc826915c62e4c2c985bd17ca2e1c72088bb1cf509a61e085930b7a09a21ccc3c10df20f0489c867107310eb65a985bb16dd0e668ee871707820fc489586b51a1a0dcc0c0818502de11146df8cf31b3a3d1c07981dd1ace3f54108426987ee09a21c5c17d221d0e1e5a88ecd165d0e168e185e886af151c1ab844f0b650dde86584fd15d50dd62c98df086e3024c04782ec86d746241c54159880205641c24153806e0cec40f864b07da054a1abc5471dc6369a184c6cd003109a63388e4c827f0994134864f0be61ae409f414f86120a4209fc14f027d02e61aa80b8835f00b40d7421f87e6087a1a0c0fd11310c9e075869684f300bc13c4277895a09da123c0fb048d091607d8244862f03cc1bb4313861610ca104c0d304110b6e01a877080d70e6403540c180c2030215ec06305790b5e17c879a856b079c3e640678966019a145c31b064d09e6010831280e707840394277897e2942129cc9d15d1093607a8f7c848f141c820424583c2083a11fcfaf15ed)))) (q (q (ReplayFast.packedGroup 6 0x3260df80c8810337bc2828080848f1f246d841218006033c090835b02cd032e06580d301a226ac6f280cf12de353c0828cd31bde091c37c878f0e621cf401e80030d6a1aec07480cb1846203c077809f058e083c6e381b71b62016424e81bd13f611a41aa88251b05083e00186b90d6a1aec61182cb11c2378a0aaccd30df23dea004c1b701720552001c11d085a032c069800301a2083c6dd89ab1bca002466986f90e5a203a216c0031bde091e27784f121d637b2107c00919a600f400186f91bde167439887350e721cf43ba87c101da36c410784ef09e21d3a107c6f91bde03a40679009013e14ac6c185050e1103263678d828013002445b8dea801303fc6a78087020a36ec0838de509ca37c40018def01d2002427784f11bda113c8c585150b2a36c40dd81db01921e240d08d83022a197a064c50700c61db43b487630f8203243b787b5063e083a004cdef0a0e04146dd80ff1a9e13946f880030df2091c3dd87b91e821ebc39e90091b0610b400484950ada197e0b58d92885b03fc6a78105085a36ea146c28d1b6110b6216871e89cb1d840828dbb020e379433d8d4f1bde197c6f5800301d2034c02684c90ee213bc2788ded089e14542408db10ac6076c6c184e50d9a37da3b8c7610cf6353c32f8deb020a36ec6f785070df203a429587b90e7a40240c28d828ec3000c33d80d30cbe37ac3b0876b1b751d866a78cd31bde141c37c80e90e461dcc3dd852b01da13bc27887559b621d3e8d88dec8e3f03a40679009013e1e7c38f467b8df203fc0808cd31b763dec6f7865f1bd6141c37c80e90e721f0429881031bca0d461a88dee823b04746a7465f916a000a2d5c50b0cf50bee33c8dec800737cc0018deb023a353c17d8dbb020a0f162d583c51bd916ae0828cd3007a37bc28486f922e2034c225c4ef12f10bee04380631bde142437c80e903c20bec22587490e46334c08383511bc90bee2d58def0a12197c66981071bca0bdc1798de91bc61d3c3dc87af0e7a1d846f6844709e20bec3aa476181d2034436680ef1b8e415c16383db0ee2028a366c4ef1319197e2d58def0a121be407487230f7614ac27784f1131a37b22d5cdf70b5637940838cd3021236ec03186f91bde1b3432f877d1ee51c8e37c87608d9b36ec0438def0df201cc39786cc8b57021c0318def0df20be4341834108961eec6dd8f4f020a1b321a8c6851be9047608180ff055d000e6f980030e4637b422a811d1a9e040c6f282f91bee13ec444411d9be637bc28486f9023a1cfc3a18f4f0f821d3c6f281070d9904766f980030e4637b422a80cb0b56334c08381051bca36ec17c82f31bee378c44484ef1d8a03bc8048dc71b06047411983508b5737bc284879b1bca04242d5479b8df21d3c3bec7bb0ec33d3c3c745ab8e4637b46f785090df203a46118dbb0ec21cd439c87750f8214ac29884ef0b8e197c8408df7206216ac4888771837636c23b0c6f90f1d1c8e6f785090df202043dd8f4f0e46379408181070d9a353a391c6f90e46353c3c788b719a51d561ed8db08e471be407f87a119a5020637c8def01d214ac2788d4f02061c8c6f240039bde37cc28486f90102353c07f8103020237943918cd31b7637bc37c80e900ba1eec3db8f4f00e6000c038474f8df21c8c6f740819bde37cc28486f901d2034c04380811b26017c0f587d70e9e1edc3e8852b09de13c46f685c70b2a17042b5874b9b4237c2040cdef1be6142437c80e901a6034406580811b7604145f68cd31bca00f403887390f821c8e4618df4878b334c01e8def0a121be459a4081810e37bc6f985090df20344391807300ba000466981071bca02046f683c50e5b0b1c16782cb1b8e415c6f1408180ba334c0408eb28e471be46f780e90e5e1edc29584f11bda3acc262911f19a51be66f780d3095a1be46f884af1fde37aa38fcd830e131b3c6f646f981a636846f78deb0def12c46fa46eb83ba1b660bc8d928d9f06dc0dd8db102321d52366c78f19a519365f987068b4f385c596455d82e6036a16dc6711ca504b61fd81ad06b60f9416d82c10e4e04b223dcb110bc508c632686df0d7e11b42ed847b0aba1af445382310ec1119e23380b107f6193c13083711592169a34ec2b30d39070e1fe81c28d9711c41e943b59ca20ed46ce46a592ca04cc53e45158b522012272c1bd0086044404480630a2a0be406487470ed21cf40d0809f0b2a13bc27241298d6e1ae4094426d84da294a2afc55f09091a86045901a8d2f03cc7b48f7a826b122c34b829b05420f046ec8df5026a394a34bccf30bee33c233dc67f0a5919ce02d8a988cdf0684329c5950b8519162de859310410c4618889bc87071b541c142b7856e1be40c588be8c771b7438446338966222a2a4c3d10a9109ae500824b137d09661358259007118c62be8eca8c5327ec1f346258c8e1c543d5462180c6023428687488c370bd48cb460b80b63d52303c233017209ba2f7c58f144e1acc37b45ed81fa1e4c7c782c709de443226acf2d1e4215d428984d51b1517a67059176819b007c06645d79902175c2598c7e884b19c42e18f550849179e6f585131be5177e2e1867107e62dec72845d791aa36b446a8d3d1af5171623487de8b4f0cbc01c826b1145168623e89268b3f0acc8d545978c8e254423d84670071160e3708289067d) (ReplayFast.packedGroup 6 0x13bc6a780f10a5504f60848acc823b19fc6fa4117895a131466980f70239041627784fb05f502f625f8df4807b03ac3c7803d0e6a37cc3ba88f4808b378c1938de4802b1d8c86d40058f1e03ac80e40039bde02f400181691b26001428385051bd637b42628095008a0aba002c0051be6000c09e8df1002a15b44318dea802b000c0028df300ae37bc05e84ad020a000461181171bd600540f481e31bd236c408c81c504fa1fd486e8bc90b2a3ae42158ded05c6211c2788d4e822f00146f981f500ae37bc05e8001089a131428f8df519a6007407b80e705e2320c6d88119038a1fd40a18038802b04f46f88def017a12b475f80150e5e045c46c8cd2822f05f4001c0bd0106000a00acf211e5a125400a815c800737bc6dd80fb000a37cc09e80bd095a334c08b81551a9e1e3c01e81990e7207fc3e086cf1bda1414001415581f6000413d811d89de13ec6f685051f09045e6698def1b7600146f980bd095a06dc01e81171a9d00f607d803d0f1e1cc439a873d0eea027c87080ed09de1d5208bc1b719a604f46f88def039636c40ed8ffa800b04f46f88def022e06dc0028d9302d6334c0aa811d1b75055600281691b2504760f08ffa800b045c0db8def0a1204f46f880bd095a07ac2b5815519a60474796818102ba36ec002830e82ab045c0db8def017a12b42628deb024205f46dd41179bde142409e8df1017a045c6dd81691b2606040aa811d895a04720c0c56b03d63cb43e588770b8236c42ca827c823b03dc7d44117827a02f408b82052251045e0828117023905560be8cd2827b02f409e84c31bd504f60c08dbb02de364c0ee818519a601746f780fb017a12b428383170aea15c46f980571bea007409e8db10112052c39f87670e92067c6f281551a9e06ec8dc90e10b35067e00080c505ee37dc4b48de882ab0614669805d030236ec0b78d9303ba37bc07d80bd062e15d46f98057027a36c40448507095a052c3a482ad095a3dec3978f2d1e4a0c6c0ee8f47036e309434b414b9fae334a09ecdf519a6017405e84ad1a9607ec6f68fd70273007428380010f76188417880e70a4637dc2d586a105f213bc2788de31bca43dc6a7412181f613543b791a8817b04840828df1017a37ac0958def095e2b342b3855b1585048609c84ef020a06046dd816f1b26061466980f30b2602f46f58def0716141c18b85751be60484134845108a6113c2e18ded0b2a16cc3cf81fb0f5a172c3db85230a5a37dc9038c98824337bc0908592827306146698105030236ec0b78d930b2602f46f5847f1bde0e2c18b85751be604860908ae11bea1a1433f8de51bee0c3428841218c8e2c0438a852322621eaa05ec057020a308c7e980bd023a25142ed8b0f0dba16f41ba411d81721fca05ec0bd0272041402b8fd3089a00e42b08278823715ac7fa8df2820f016c57141059bde158c6f88105020e37ac0848df50bc237dc33f8ae11f2a003c5714109897637d2083c5631be237bc257810518462b342b4856d1be6364c0a5813d03fe403c44f85c30a8e0d6c1bb8add0b96148c6fb866115bd04162b18edd0292158c000846b1b2213146a784ad19a61e3c39a87791be2154c02d8588818f12d46fa40bd803a37d2051c30d0a3a3f1203ec0f10af2027a035c1751b25011628585091bee2aa46f940099bee12ac6f6400389e214aa000c11d00fa37cc0018dbb1bde142437c80e9010e01ac29587b90f6e1ef439e87750012091404f8001008a00f40398dc719a60a846f2831d0145002605e8d83000636ec00480cf036e06ec14640bd9bde01f46f980031b76142437c80e9008606fc03580818786027a035c0091bde034c27784f109d237b2001c07d1be6034c06780d112de04246a78de50006360c03587670102083c6d881e7037a04440cf408180d61cfc06780d101a625bc6a7810519a600f40048def01d21f6c0508ded09de13a2035c0cf01a2034c4b78d4f020a1c8c6694003801201f46f9827d1b62079c00180cf01a2034c4b78d4f010e0414669803d021237946f7807d1be6142437c83c905ee0bcc6f483d71bc500262ca806b010236c405e8d4f037606f46dd8d83020a04240048055054d0026001859500d602046d880bd1a9e06f46c1811b00fa369c00440bd80fa000c2ca80811b4e36c403581b7020236ec0dc8d8302360d543fe40819bde01f46f9850900060f646f483dd03da378c0408d4f01fe040c0808cd31bca36ec3d4841f0eea0e62040c00307b237a41ee8de300fa37cc0f68def0a1203a40408de5020e334c02e872312f5020600183dd1bc6022c1ec8de905fa01f46f981ed01d2020466981051b76031c05e40819bde01f46f985090df200f41cb406b80d636ec08280811a9e01f41e28df280d737bc03e8df30a12000c07481e102aa37a40358d93038204842e041c180fa37cc06985750ad61d2c6f5415580fa37cc0f080e9041a031e03e8df31bde1be43bb87c11ee61c2c33e903d1bed02066f7807d1be6000c07480ff020604046698de51b760174040806b1bd210ec20f82f7048a1dbc44380c682431f443bb820c810304046dd80ff01d2364c8d487731e9e055203ec08100fa334a065cde51b7637a421d89668193077c0ee8de900d6364a040c0cb1b76033c03681211b2607740aa87350e721dd43e091a3010237b406481c11a9d)) (q (ReplayFast.packedGroup 6 0xea42e1404387de074201ec4ef21ed004e0018d83021e01aa005c00b0006360c0098d4f037637ac6f7800501e206fc0de8dbb1b62062c669838b11161cbc0ba8d9309aa0c646f94013889e002c27d8053002600f42c68486807b000427d9109065e004401e800b037637d4029800109f602d428d851d1be629541e08617026100f627d8978806b14747b740139bde000427d910900a602d422784810c7a17942a980031b0600d4669803f036e002c0dd8deb058e025425980f700e21cc43a88729026e0434009825904a2371a01ac053000213ec05a800b089e1324240863d0b1e1b2c02d84391bdd002e00180351a9e002c024803d09f61314076403d806a353c00580490002388c0218df31be237ac2b485e70006360c01e8db1022200d46a781b709f60ad42ca8df510720f0430b8b4e8017010c6f984cd001637ba021c0351a9e13ec875403d806a353c01e8df30a3616a48b6403d9bde00d46a78df1099a011402181c71b76078422780fb041a1dcc3b787770f8a1f0427d809f1ee600f42734043806a353c2668def0086002a022c0351a9e13346f7800b036e010e27d8dc08017334c07b800a806b000c6c18035008a36ea01ac0031b0600d46d881bd000900d62668081008637cc6698df1014637ac25b80eb1bde00140db88fb0069028e2668081008637cc6698003014636c400281b711f6065a051c4550006360c0de822b033102060f28df11bd637bc2578deb1be2000c6c18def000a03c40db81bd1b6205c401acd930006360c0408df30b52437401a8eb0810315b4087850703d6135445687b70f8614c452c858680fb000c6c18045837e0012021ccd301d6002e6f88ded0006360c669803f1bde12f428480710f2a1cbc39a8779001600f67908ded0a3214746f58df70ad219fc24c85fd0dd2161a005cdf11bde334c25e85090006360c01f80710e721f0429584ef0e6a1de4274859500123acc6f5805b0ad2161a004ccd31be237bc25e80031b0600fc038872f1e5a36546c980090e721f0428484cb005237d2004c0031b0607c40fb82471b75001604082af0102334c6f780bd010201141638cd3001201640018d83007a04446d88091021e364c005810d00fa37bc0788043000200143c784ef09e23d3c6f6844f14e214541198df31bc614240c08dbb01460c4c6fb8de903da1a82040c0090006360c01e810f1b2601f46f78df505423794342808315c205e425d8df08013000c6c1803d021e364c0888db103ee01f46f780970002371c1568081058e10cc1678de5060e0d2c20e80831bea000c6c1817902e237c46dd84bb15c2084c33f84f1001102066fa82ad1b8e000c6c1803d021e364c009807d1bde03c4021809d0e7e1dec3e2824f04a204bc04181791be212ec570862b0b1101166b78cd2807b37bc0018d83008600f46f88045089e027c0408cd3000a1e3c27787310ea204dc2a98121055a016426584808243000c6c180431bde00f46f88045013e0204669884b0009020602281e5010103b62278dc30b8d020604084ef1bd600f46f88045089e03b42b490cd1be503b66f78045089e02042778df501da19fc4448df681db37bc6f58507007a37c4022809f01e214c43dd87c5001e161a040cdef1bd6141c01e8df1008a027c07880031b06010c040409f895e08ac6f54045807a37c46f781090006360c0218def1bda13c4078809f0e861f0433c403d9bde03c40018d83008603b4669803d1bda3f64870403d81da334c6f780f10006025c0dd8deb071618cc3978f2d007a36ec0228df31b1601aa022c00301e2025c0dd8deb0c661ce43e08507089e02540a18d4b008900f601e8dee81db15f46f780f10006360c02684c9031636ec0bc8d9301da37ac0908ded089e077402186e71e2613bc6d2412181e2010c278809f0ea61cfc3ad8d5b0ae2155a076c18b1b7605e46c981dd1bde000c6c181bb1bda13c4373407d824237c433e8def0006360c02180ed1bda13c4282810900f903b6076844d024237c433e8def0006360c021822b039637cc284807d0f2a13bc66985c7009a13146e141cb81da08ac6f781cb1b7600f466981e5898a3aca0e5c0ed0456113400081730332334c26291472141066604a80031b06010c3c7800509de171c28a80458b2a01146d840ed824237c433e8def01e2000c6c180431bd612bc283807d09de13c46f6844f01da36ec8668def1bd6141c6f884af0cfa37cc3ca853119a61edc26a81711b2503b628380031b06010c257807d09e237b427780f10f6a1ef43ba820d01da07846d885151be504860cc867d1bde03c40018d83008604846f584c71d6637b42788505013e1d0c3e0852e8383062c6dd41219bde141c33e80031b06010c0908ded09e21bdc03e4121833205e46c9818b1b7637bc37b8def0a0e19f40018d83008601f409084ef21d637ca0ccc67d1bde03c40018d830086334c0cc878f000a1ce427887c11bda06ec6f585070a6106ee2618eb2833337bc05e8cd28303000c6c181bf007901160018d83037a044439787310ec61cf40d080031b0606f400081e703ca37cc6f4851b135a2644022417d8e2a44c20b5cd93021e362a0b4c5690aea1b646f8411d823a1e52014c01d000214c4461867f1bca00a46fb415d8006360c0ff81f503f6364c6dd8db1037246a20aac0c71be1050e28d880522da) (q (ReplayFast.packedGroup 6 0x25a41ed913a8087364c6f5800b1bda000c6c18cd3007e01241c580431961012666980151b2637ac2ba8df306de00f46dd81f50006360c01f800b1bda37ac223850d1bde03dc038872f0e723c843d687c122e61e7c26b852d0cae16547a98df6802b364c00a8dee80871e9c3ce8ebb0e7202ec7b0401589de000c6c1810f001637b46f5844700c600f46dd808d000213c46a780530e82442439981b71b62078c00a80f701fa334c6f2818b05b20b7c6f88de31b8e15b475f82291fe500560f180031b06043c6f5803d1b76002c6f680150eb21d6c3b2862103420bc42cc8df303ea25bc2918df705f20bfc6f282d91bc500560f180031b0637ac01e8dbb1ec215b46f8818b19a60e2c01f8071002a1cba01ec0031b06000401e81e11bde01f407d8d4f00a213bc6c881b7041a1dcc3ad80431bd601240b5404380fa353c000805109de014c05b8043089a120c8c4894480a3010c6f7805100be01746c98cd302f237c4084889a80a300f46f780fb001637b428781e1011a000c6c18081024a01cc3a487470f0a1cac3b7875b1e8a06dc0dc82111b6201ac6f580490716364c028886880d701f46a7800100a602cc6f7844d013e364c0358df70d0637942108cd905c2070a04fc00100fa353c02980b3058e023c08f8909007208fc1ed82250572378a040c07d1a9e010c01e8def01f6002c6f6850f03c202046c9809f009217846fb82f905fe37946f180a319b219f40db852f128e0832024cdef1bd602f41c584af009102f60058ded088e3d3c7a08def01f6000c6c1890d00a23a14669409f80fa353c029808f007a37bc07d81e10b6e002c6f680031b0600043b987bb041a084475381b703720c7c0598db11bca0b6416f811f12120f1c8bd85ac810301f46a7803d1bde03ec0f080811bca027c33e80a31bee01ac3ad8773041a08440db8cd905fa1082035c0031b06043c021806b0079028e178807d1a9e014c0008c23060a0bfc6f48de321ee0b6427f84290695027e0018d83021e00f46f780fb001637b428781e10a5e1eec3de875b0eea056c6ca8d8b04220dec6f88deb083a0ffc6d083931bd102060018d83021e010c01e8def01f6002c6f6850f03c202341f58df706a214bc3dd875b00d7362c2f08dea808702046f584ad00fa353c01e8def03c2000c6c18001098a334c021811700d50206256807d1a9e00f46f780fb03c2002c6f68001088e027c6f88569121a1e9c7a087750101027e256807d1a9e00f46f780fb03c20004264814b0ee602063dd809f041901ae0db8d9080a305a401e404982f237c2021c03f0b3a3d448d1403d801637b401e85051bdd00f601e8df1008612b46f98ff70145010e0358df7008637a40ef8df3001637b404680031b0600040248cd3007e03cc2ce80bd0e6a0bf43ba815d01b901260358df7008637a401e8df3040a000c00080510102012417e80c701b902066f98063010237aa063c1ff032901266f9806b1bee148c0218de903be002c6f6808d0006360c000874d0f3201f46a7808f0092031c0db81b9016636c416381fb01ce0c343c68de4818f077c0058ded011a1f5c3b7908b1bdd01ae035807d1a9d02f602e80bc8147031c6f5406b807a37cc051806b1bdd028e0218de9060a077c0058ded011a000c6c180a319a6017401f80f3017b3c9c2ce40a3808637a41828df3010237ac0318def03be002c6f6808d000203ec6be87850f82027e0db81051b2102062628ff680a303ec6f74043807a37c46f9800b1bda000c6c180011bde01f407d8d4f011e25a46fb804319a600fc25e859d0f2a1cbc39c868300a61e2c3e08de5020a02dc87b8051058e378c6e3822904fd010e01e8df11bde00046f9807d1a9e023c4b48df700d6010c6f5800b1bda111c6fa867f218a3d043dd87b48087000404789691bee080428f804301ce0bc41858de506821a0c3df87cf0cd61134262900a80d737c425684af1fee37aa01ecdf3116a37ac01e86f71bdd010e00580011bc208044d2913a807b000c6c18df30086334c01f80f300e21ce43e0872f0ec63d3c45a8deb1bde01f46a780530102364c0ee806b007902066f9807d1a9e014c0478def01022b3445a8deb001637b428684470006360c0218cd3007e03cc038872f1e42125c36b87390f823d3c031857d011a308c0ff803d03b603240ef8db11bd2047c860839f1f9e00e411285430e3900f6047800b1bda14342238f21092e018c04680010fae0bc40cf80e71bca148c6fb86a10cba378c01e852c808722d46f580031b06000403686eb1bde01f46a78043036e06e46c88db109de07ec0058ded0b86172c2ca85230f3e027c276404380fa353c6f780fb01021bac026806d001637b445a8deb088e14340318205011a010c6d881fb0146148c6fb80bd1bca04d46fa91731e8204e205ec2f90d0617b2051c08f01f6002c6f6850d00c6023400080e705e21e12021c00102f20134001819d008636440d180b6808737bc0018d831b26043c036800b1bda143403184ef0086028c04f8de11bd2032c78e92451bc5028e8b987a30eca19ba021c19d0006010a04fc00b1bda111c031808d1bee04d416b8de4810312b40058ded116a37ac223850d00c6000c6c18001099237bc6698df501f600fc038801d02961cbc3b38f21092e0f044b48de903be25ec6f180dd00d707ec7e68db0808b) (ReplayFast.packedGroup 6 0x2912051ca470156000c05185cf0d361754386870f148a100c50386e106b61e1c43a40ab9fb6281c02d8a4b145e3b3411c8a16814728745238a2f0da6345451c870d0b6e0d7431f409f941e023e20186d501031c3c32c8a4680fb0cdc279841d1cf22c5c85b8bc7123210341d982c102be10ec8dd807d0102003c1d183b0810319c416383f7084a376c7108e3103660bdc1268cf3010601e43228ad7242d01f60e381ef0ce22394124807d00b610e41fb8e4680fb25342aa40739b921ac457e40718dba1c5437986f10c8e17ac261844d09b501ae38a883080bb03ac86c888a807b0fb420a402f80b217ca014c6a514150086324805d0042014c2804021804200f437f805d017200bc00d80631126165c38c86490a0220ec08180d10d2645bc014806b06c20ee4239406b805e0174324803d003620ec44986ff00c6034c4528045078d008601e86ff00ba224c01780630b2e006c3248d730042181c280883b0efe040c15540219ae6008402c804d1ca9017605c802f007a1bfc449871909be138402e80990042016402686111cd60d6c035899d07c501ae100841b1622471a031c0330825017601e86ff0132224c26f84e10c22042c4fd83e0809328cc43940438e0e1abc1ef403d807a010c324805d09be02642d480630e0e012404c80950d6a0f9c100847a80931924021805d013216a4031870722ce138426f809500920e8423d820103fe0f9c31486b906c6178c23784790fe601346528b7880c71c0c35783e48093137c32487aa8087192401e804900850176362886680930f542d487070d8a0262021c02f007a192402185a50b6e20dc11e868f0caa10147cd8703115e4412021c5af01321ab4433403d8c9214040178649007a459c41d8649007a1c1c08185e2807b192428086ad136600bc3248f8b107500be01e8893009200bc02e80b1015e010c81f804480bb0cec5eb802e80870fb42d986bb0a66229201ec02f07da19242d484df007a010c02e870680870fb4357833b1f3645dc1f289a50156010a02ec33b007a138404a8649103e01461f682ef045a02bc1608038807b00bc27084df07da00cc00f810b04a500be01e9215226616b42a68049015e00ba024c6490a01010e1f6864905d60bbc1608b08807b02e404c40298efe0abc1bf82b080332a6430f8a94802b0fa415f840f07c5004e0998998801700dc011826e8013274c136400581ea431c0208fd08007002c00180051545000e009800b000627640048a771cb62cc400c8e5d23121bf437f801516550066005800914ee396c59883bb00262cb432d82da801300a4596801900160f4400189d900121bca014c00b0dba0f4470c8ee91662000c4ec91891656004c37e86ff0029006600587151f5a2cc200ac921165d004e005800313b20054551801307fa100c53b8e5b07da0d6c2dc8b3107be2cb42cf8b2e802b002c002c00313b200142d34013817228940058013002a29dc1dd84210e1e0c6c34f86d106d22cb41218bcc802b3bec009c00b0006276432a832910562cc2001c00b00262a8c73c8a77165e1b540018b310cb2004c551870f0b4e0ff48d582b3249621ca001c0131546005453b83e900060f3470b82b680071b540014013801600645988715017228940098a7708061b547cc8f5b0e1e092c18d865511ce2caa00cc3212366004e00a80131635005672d800a8027004c1848b3280272cc419082c70dbe0ef421083fd0a7a0902005c05b1665002600286df14ee1b4455184031f5a2cc48918328800b1f940fe83fd237a2cc2001c0191665000600180011be5000e0098def001637b402184f11a9e014c277803d1b761ccc6d8800519a603dc00a85990011000601e8dbb0002004c6f7800b1bda001466984ad0006360c01f80f700e21ce43e08df50a0a07d40144043800a334c00984ad0006360c01f8def01ee01c439c87c100160bea00ac01309860002009c0031b060014669803f000211342518b451bde140c6fb8013023a37c2009c001089a00542518b45128a00f46dd801302ea000428f8df31bde140c2fa8d93008607ac0028cd301ee37dc02e800b1bda02340018d831bc644ec35082ff1e9e458c3a38e850f9e1ebc33585bb0a4e1362021c0010a3e37cc6c981eb000a334c07b8df700ba002c6f6808d00861cbc7a787630eae37a41ed91651b61010e0028cd301ee000c69f8d82802b37bc6fa800519a612fc5664005800200f46dd8def000a37c422684c502e2364c08d813c800b00f40e04001807a36ec00081711bd6334c1b780031b0600fc002800b1bda48bc6f540059bde37ac00a8df1000200f46dd800502e2334c25b800b1bda143401e8dbb001637b40018d83007e03dc03887390f8214ac27784f10e82353a00ac03d1b7605d40004005807a36ec0008175036e005400280531a9d00566f58df10ad237cc00a8cd31bd637c425b803d1b7600040f880430002048c0018d83007e06dc01e8dbb001637b46f5844700c602340028d4f011e071c6d88def022203dc038872f08a21c741128038808706dc01e8dbb0b86001420281c71a9d005601e8dbb02e200066f5803d1b76364c02180010ada062c6f84001808600546c9800b1bda37ac0008cb1007a36ec0c581548003000c6c1810f001637b4223850d00021e8c3d387af1d76135c6c58725167237cc6d88de90122))))) (q (q (q (ReplayFast.packedGroup 6 0xccc67f80b90e2a0f4470c86b10d8e372412182a10322022401080b91cb60ff403880a51f32124a052c8750e210226035801b0dd900b61e887150de61ad41df802d0112165c048809307cd022604c83470c8e1c5437986b1005e01ac05b80b912a2396c2458dc905420efc2b9833300e20a4400d86ed032243044fe80a501562dec0448000814b122c2eb88cf004900b638a8ea30b2200b404c87150de61ac46e482a10d663b240528b110176137c2d640bb81320ccc38a86f30d62372415080a516020d1c47b80990e2a1bcc3588647005e0d1c03586c122d21402052c161040604640c840998e2a1222043c09907da021c7608f9b23120cec5eb83ed04a9026635c9222810f021c9114057a42a015a043c087024e021c035836b08ee00840b188e90005021e35c808707da38242ee832f014a1e02043c83103fa021c1c983ed0d72382435b8099065e1c542d68af10d1a148405d84d11eaa2b8c0128169023a16f4459416987a6193c2c9818f08ee098490c40bb8d6e07f41c980d30c9e11b441f826105ce0ebc1ed80bb1b21021e1f686b91c12176c35886b701320cbc36082bb069205a438a85ad031a0aec20c805b085e021a0b4c5db07da1ae415d864f23ad058e23b85bc82873f6c76f851708060d3c21084231f323b3c07c81e10285057e02d8b8c82bb1b4432d861f0ba2434c30d8602815729ac4b98a1920d62b12042c0850155056e0428ff282b302143c240c5810a0312060c085018105560428f74829702144204143810a325a09ec0850e7504e6042872a826f02148be4135810a1c82098c0850fad04be0428748825b02143a64125810a3cc2091c0851e9904860428792823f0214784411d8b4217142b2411b8726042a08bd1310dfa4652088c111059a0b3c618411198260b2c60a40d59aa20a2c1668dce811b003c31a408b811638843428e46811719fc3408e1e8113393c2fd8e36810f3d5443c8b8c80fb098403e408580b602e4042811b01aa244c2508549111e23f432d80871106213c4404087810a02e408d89130b1e0234044808712b2424a042c117103a021c045906101720204489808d12161284042810d800615f45d4408d822202343fb80d50ff2045c3f689131cb60472046c11101721fc406a87f9022e1fb40868f9906422034046808b0486092c4038dc91d02202a086c111022e04343f6411da11e203208dc11101aa022404387f91066417c43f411791620fb44898117249e24a208bc3ed1226045c927808d0116414c252891a822f1c5448541119226006c1fd924f011a022c481907b12150436043808b05a5035606a8089011a23ac2d188d681ab022404380d50d7e1c5c85880b90102163c00188271da6200a06ac92d0172043440883f50112023400d81ad002a087c42989331cb2081c3578c031f36146c06a410d821a02e442b410d8112021c088882d20be043446941118fd6234c046808b051e24cc83d892c821b0234043808b2136247c84684771171042601c89fb2449041651983e082070bbc22282e4806f129c254803708c103ee30f862315c103d605c808081e318ac5c640ed8e2a0a02075c0b9141902ae2018f5b08460c8c05540dd8dba1bbc4a283888093204c02440c988a2157a063c3ef035102ee1af8fc080c7176c90b405d80b62972027c04f0399015e89983c680771b6c0ac401f94ce2b6c00f8057007611dc268897524562b2a02bc01f017600ee1ad86c100760fbc704805b15ea2afc00d9189171a277c56c81ad05aa1acc096403b80b600ec1ad89cf12ea2afc57a908d099a123c9158acb20da151c2db90c912962e3201dc35b23120fb402d826515e9007e1dd835b1cba1bfc70485810dfa396c1f982db018e007c54f847706ae177a00fc063058e397437e80c70be61adc72d83bb06b61bfc704858107e619c4904857d0dbe0d9401d801f1d92119c02b8bc9041610142ef405780c6397437e80c71cb60eec904857d06b61bfc704858107e619c42f982c70076058c1fc85de80772b5c01d805300ae01346b38cf300ba2ea456140639cba1bf406385f31cb60eec1ad86ff1c1216041f982db12a21b7c73c83650036090420b80c900c62b5c3f989d1009a0b0c1568e9f07360642064c3f305b62a7c031c0630bbd031e72d83bb06b6397437f8e090b020fcc36f824304c209041fe83690d3e1c3a05dc467003502ae1a78fdb1dbe3e64767851703c2325a040c081014629240fe809e8147291c04f80a3148602ec5259189015502ee04f80a31486020419b849b04c23cfa051c05b14962f9450b89b90103283c0518a0708061b5405d80811491028e52380bb149219640518a0e817702ec72d8a0f140e027c05ec97d0651027e02d8a4b013e291c05e8a490192031c503409f813e290c05e8a49136e291c0158a448193016c5258239148e02f4524809f148619644db82d1142d027e02d8a4b1086027c0648a0701970eec2c040c9948e02f4524805b1496027c063ce170d16283a04fc05b14960f445228a2f0dae02f45248a470cae17543388e530c4e285c23880030e1e190429b83fd05661a9c1a68873141e027c0518a06817b02f402d8a4b018e15cc50b40c780063b3451740bd80b6128452540ab94b22912051ca2f1086028c05d8239142e213c5f28193015628e205dca2f0612292a055ca430462) (ReplayFast.packedGroup 6 0x2f146378c6117c214ec29b8066805f010c2be802d0d821afc02782090a46254c5c680690f22012c29b802e80d331ec62f85ff014a30b2027c02d0d561aa435f86ad0b5a149403486191eaa013a034c6550d7e035a025c5570f21010e041802d1642156476e86bf0d5a127c28c80338a4216b402d8f5507ee31e2016c033005a010c02d8b110d7e2e4c35f8f550d820cac36286c30102000c55a8b8713ea01c48748a931f7e0ff448b89a0808700cc01680830d5e1c0c37d87010b962f04025866518ae010c3218745218203a45fd8da31856013e14c8c4e80970ee4627402d8d5200b41dc820a805b033c0708033010612b4356802d05320a7c0258991203e08040fc85af017608040fc83fd095a1b0435f8c0f17f62f0463b8c2b183a30140798f7b0082089c08a872f0e621cdc7e5814b1e5a1ca43e3837d07021c942a0805b00d1012e025804e80d320241288ab921d218da027c6af0e063e6c357870318ae2f046158c1d0082089c1f0807521821cbc5fd8f230885012e35685b7017606c42d7402d819e038435f86ad005a26ac40085af0c16013a016c02d0096013e35787031f36313a025c6af0e061afc1f081b10c1500b606780e1010612b480f81f90d7e1b0c3628bb518162fdc60080f31ef61cbc39a808100063cb43d98f250e4a06dc466802c8067020c256804f079631441a280830d821afc0198165009601bc5c68c490bee19c4629403398a20d0c19b834500d200cc037c6c10d5a420428f85ad06f2313a019cbb5095a312c1ce87390f821cbc07b80e318a2312403780330fce059c2778bf70b5613546298523189d01be36086c5206a053a034c0e30d561aa435685f5093e18644a982930a4601a42d680bb178231dc62e8c1d18d606d4632404f87960d0c19b8331083a1c0c37d86ad10f6076410c843f0216407c0fc81910b5e02ec6078bc1180a1a5c03781b7009e2f7205dc6bf0c1502de33883f718a502ae35f867107ee31ea052c29918a10226330808881332e5432c8b968113196c5cd40858a42232a01ec01f1fc22932013cbaf177217fc5e2401f807a007c2a28106803f00f400f802715a2000c08383bb1d5215f41d5401f807a041c1dd801f15ba021408380f5021a3aa2042c01f010a041c35f80890e2e385c7698972811300f408380f5003e2b7454d897100063aa42be91a7025608da01ec107004e385c54d8a67003e00f201dc4031d9e00ec2108edf1fb60c0c07c85bf02b100f60a180f4804f2b7400fc027003e1b442fa810703fa1f941f991f4803f17d401e8ae107e646f41fe808905660d9c00f8a6d1f5a2a72044c02707da17d41f98ae1010a22ac35c922315b603ec86992390d1100f601380ed020d007e044803d06b617d41f986d10e1e0ff42fa83f3020e1b7c1bd86d10776007c1d280fb099d00f605c8027007a291a044ce5b020d009e083808900422b840138099014a3eb453340a5820e00845708e5d07761bfc52081070dbe090204cc089004e041c0108ae10bca02e404c89b081132b6c0558819014a009c08380b3137e396c57080fb0112196c34491bd0c120c8c0ae84071e2204b2059c6d10ba2329c7ed8dd108063be476f84231eb6044c33486670ade04f2055cadb014a092c05581071cb63e6453340a5804e02e44d880a515c203ec1e740a58172107404281070e2a396c8f08a011e0619543f48690804f009c05240ab81f6054a052c107138a029456d80b9141a054c12580fb1cb60ce2052c0eb020e1794042801f1f32090c2f986b90d622a745bf86ff1c3102262e8865b0da218042898e04810b02e40528107010a2b840448027148e286472d91e1220d029631d8106810b02e437e80850112291c0448a01004e478432c8efa8113009c54d8705020e022456d898315c20266038801e811302244e5810701322b8472d925114cd02661b280890e0a1bf404c8071010a26fc13590e91cfa0da41fe869c8133022401389c50dfa041c9288e5d14bd022601387050dfa041c9278ae101122a740388e5d14d902268a98705020e493c37e80fb1c362b72042ce5d020d009e56f8085020e385c566802714ce2b742ea80810b163bb456140859cf2041a039c6d1215101c67d6808480cb146c3b5405783d615d409140558b0a000a017cb670c3e2d72016d06b134100966a880d500ca3562010c0210e2a191c0128ec1111a24aa012c0e300e21892010c57300e60084133864712a2015a010c715013238643588dc9054202e40358099068a396c01080ab066633fc323871500e225441a386c109420f4470c8191029e1ad402a9169011202641a28e5b00421994323806b072625440bd84648043191c38a8951013202e403586c1014a12841e88e190d6a1ac40178dc9054200840c89167179211641f340218e2a386435880991b920a84323802f0d6a029472d807108be0084016834700d61b942f2867d02de430442680b318fe233c0128e671a0620bc6b640a581320d14038806b0c4a006c34c40218c8e254404c83331cb601c41488715005a0084842857301320d143238715005a008414f86f30d660d1c05285af0fea072484f40ab83e61992052c09900d6191c38a829f0de60a84016802112a20ccc72d807105220d1c1a2801b044605d40f980dd0862299a016ced7053e3a8a010c58f01320d1472d802d0ae6)) (q (ReplayFast.packedGroup 6 0xcc0c1805503ae00fc01e818f00b2007c35f86c30d8a092c1e58a2d12aa28545e583db004e0102006c00b17c62f9c167800c80b3007c35f86c30d8a27841888bef0afe279a02ac03303120012020c00b18aa310c20f8c0c807f00b458e90728067001436086c3189600b400f8c5109622c8c624402d81060012014cb1d1835009e2bf87d8801f016c5aa4005800a002600591e2800b002c00282ab0012090c362836d01010026019802d077201040078009000a00a402d8243007e1afc3608055004e3e6454a40558d8a0202013d0d3071e1a146138f99004d01060058005055e0ee402086bf0ce5010600580050af61afc3628f9900b900ce0058005055d003e0148243177a002436086bf17861a140078ba521da2e7a016c00500160aac25686c10d8600b45de89bb089a2ee42588bc2805b00b4256806f0d821b0c002800b04ba3f4a016c2770053001401940198d861b0423f870100d10026004800b17660014610800b188248f461d818702da05fc6218bf51812368c0ee842100ed00260058be700b600b400486c3000500260058bb30d86006436286bf0052002c620923d00121cd43ba8c3b0796205c2108401084e08340998080807b1b0435f86c3167e2cea016c05b0032002c6208bb3247a1bec12d86bf036e002439a8775156a2a4c2108401041a109a00cc00b077230ea004cf7900161b043618701095a12cc23f806918790016002800b0d821afc3628019188231b4004800f00b2019c016824b05922e7c61a83211d060ecc55c402d8016001400c8c6d00b20a54381870100ea00f41734019800a015402c802d007a1b0435f86c5008200240078b8d00f60ee47cc801880f7003c36286c10d7e0024005824b173e1a1433f8671188d01060058c45183e0b2461c402d80b20014016803d87723a0a016c055001600b491e80050e061c041738075188a307c61c8041095a293401e90a118f6438c633404180160014381870100aa0b9c03a8c4518720bcc0168c1f0082381c341867118f501d636086bf001e216a02cc05500160ac2017c6c10d7e1b140178ab880ab001414a8c510d7e003c05b402d805a0a545da402d800a2f0c00786bf0d82002c5d98bbd0d0a2e7c49886c5001203f4381870105622eb422e824b05de0b9c3f78e83177608d41c88505176e2eac17b81e9024100160168bc30016001402a802d0bea1c0c3808c6d00ea31ec3078c5f149a314414a805880eb1aac354865500f6184a002c055005a01d4002860f18da31ec03dc07b183e0a54628407b8d060be436086c300f612b423f857709de1e945ef407b8082227439c87c1068100160058075247a0a0c02a802d0bea1b043628c6d18be254c52685070caa40d46648c1f0082227439787311e421ca48b98c670fde35cc61c807b000a3c3c1284075805a2f0a02cc2ef183e1fbc020889d18ce3ec47c84055805a002c622402d80aa002c01682951875015602a800b005a2ecc62084bf0bea30542f887370f8e023202ac00b005a2ecc62084bf003e03dc2fa87030d7e1b0c380867f188e183c61e84cb0a0e15f402a8295199230542f880410e5e1cc48248f210e7a1ca461f87dd0fde11245ea82ef1ae60134128824f0142027431591c1029901560058c3b005b17d402a802d0d021a14637860f18b212e4005923d00ce010481990490e62318c39e851d0fde2f6c22580ee805b17d402a8059095a02343ea802c80cf306414a8c4a80b31b04361801f097212fc62c8fd30c1e11fc2bb805918de13bc5ed80671831015636086c3177a1a1402a801f09622ee423f85771fa6183c2778ba700b22f145d6806785f21e9202acbbd0d0a17d402a9073177e12b45de868500161b0438186bf0e021b1431a8b9f0fa63c845da8295175a117426182ef17721fbc8b98bba80ab1afc3618894809f187c078404d801604445ea8bcf05922f4a025c2010835010e00f86c300aa253a019c00b055500be1258a1480331b0435f8018805b1ce43d0402785ea01fc44e400b805a002c2f08027005e00b40198bb918b20a840268042806700b4013802f003e12c40198bbc804f00bc027400b805e002c14d82991769002e033802d0d821bec35f8701004e0a94005845f002e3142005c067001600b400f86c10d7e012c00b85c906762e3431789f68097012c013c027005e003c5e1402780ce00bc01686bf171a2514013406780ce254a017c02f00cf00b4380806700d315dc3af40678d821b0c016847e805f01b4016801f149a00b400f84bf09723162005c02d0d821b0c36282c7005e002c4dd402f80d200bc019c2a5189500be034802f006600b400f8067177a01be62c84b918d901a60178033005a007c026855100cf00b42bb404d805a15dc1528c49054a00b400f84b118a100ce016801f0d821b0c3808bdb08fe1d7c2808bd9089e12cc242804d174d00be01782c70065010e00f86c10d861c0462c84bf00862ee2027cbc300970a94628404388fe033413c804a80670c1c01686c304f20b12017c097005a007c36086c30e0211fc066875f005e00cc25c82790086012e026854a80872ec41668bac8067307c1668c38805f305c1668c32805b00b438186af1c1100b635f86ad005a00bc24f80850a32147c019402f80b6010c2be8083005a1bec35f8701005e1474347895301560fdc3f7804b0f22) (q (ReplayFast.packedGroup 6 0x3e4c0af80eb0d661adc3094027800a01ac049810b07de0f8435d812101d613347c9815e800b024c08583ef0e36009c00283e307c20b7435d81d30242019400440058126042c1f780ad05820b741eb81d303aa03cc0f9800502d604842e58107020a040a002c06b099a3e4c0af86e1000a4334273805d0207051475b40ad80d6042c1f783e50d761ad435c835b0242002426691f3015a42747c983150c3a057a049c103024e0cdc08480750126016c8a1852900d5049e084871b005e040a084c169020701fc03584d3127a003a075c01507de048400491f323f2146c4a0813a802f02c400b810b16da005410f855d01ce04740b540d5a4260482066c06b02be02dc1b340ad87de0f941f182012175024e075809301a9029e38d84a481270fbc049810b02da129476080a70a36048435d8107020a0f8412c8109086e10d40568102814f05b4085821f1d820fbc07f876b0d760d8c1b082e914e20482049c653014e126c0498261066e05c2053c0cd04c201f419b823b08ce118c09380eb0bea19c432783ef04c20dc4053832f04c628cc1ca8525098a22120b8c64f07de0bbc05682e7058211a40d2416382c638f20b6c10b07de05ac02e8009012a116c393810882d7042c0914169805e1c5407441678c26057a0b2cd651c3e0b3c6eb41639c8616646d94045808a01320b0c4f900ed05765a7806916b5056e02a856482b3057c034805a827f04fc722401f891a007a0a7c491003d0536258801e829712bc00f413f8966007a09ec4bf003d04e625c801e825b12ec00f412b896a007a094c62d003d049e2ca84ea801316bc00441238b620022090c5b30011047626f80088233069c004411583620022089c4e3001104462708008821b06cc004410b835a0022083c54d001104162a7800880af144c02b40ff87d2041207dd2090c1903de02f815a81e70fb42f440198bb61b8400c40f1a3d642f4854403b880600ec21140ef912e016a04bc0890cc6025a047c08d0496023a074c0e907da192c91d80b9048601ac04380eda1da016a074c33b01d103ae09f808681d30acc05c806b010e016c2e983350c8103762db88710c15035e0d5800881ab1c6c1c640cda312057a02dc05b170d02f602d845c8177016c21c40b780b60fda059c05b119102ae02d8914814b016c47140a380b624d2050c05b16cd027e02d8a82813b016c51b409980b62ad204bc05b14e9023e02d89d4811b016c510408980b62c1a042c05b163101fe02d8b1280f7016c4d0407780b627d203ac05b172501be02d8a9280d7016c5c840698c46007a033c05b0872391a02eca5500110166044809880ab151c004401986b60062026c5ad0011010e6d38008808304a456b4005800a458201fc0050b6900f6002860480670014192402f800a19d2014c005200d009e00290688033001435e400b94360202004c009001600642c5800280332d2400c8ecd003d006600589b900132ab405c8009003228140058e5b014628fa00cc0b9001200640478a3e8033002c05e80090172027a004c00900520062004c00b150a396c0058a8504722a14004801f001615145948ecd16950026542801900160024316802680132a1400c8009001608e400f9153164e3b345a4400980160ef42f7800880332da400c800b004201c45b7401980322a12016c627003d0066016801900162dbc4f4806b16d100b600c800916d227a4233802d003e205433e800b23120eec3388e451c8e189c5bb402d8472002a00cc2c70036002200bc3ef042e2dd2004c0b90102002400b800b004200b472d8019150d00b600b800b1cb6002454280298166050a004c0091559009e11c801e802f005c5b78009155a02e403880808033252476f4017950a0d6c2688019132e1b7c0138017074e242429e83e0804f00645b783fd132a196438786d31311006626880b901022dc42a280030266487490440178776265a006c005098100260068b710d9213f4004400d9cf20022005c05b16e1002602d8b710b1602e40408993150a41ac0014005805a0064006800b0df61c0434a801f000a1b0435f8953002e317c2578c6c800b003400586fb0e021a440028083001200140bc800d000a1b0435586a90d7e00a2004c00d000a1b0435586a90d7e009c0168009005331cc00b8615053a3132013c027005a00344a9800b0e021bec34880050d821afc361801718f62ff46228c6d05f2142c02f868301fa11fc0c584ef1822077409c4027916a009c014800d00161bec3808695000a1ab463a8c4318e231a462d8683075a07942d64029801a122c4a9802718ea2fe46388c730aea17dc5a74027800a132435f86c30b2500360168033000a1c0c37d8701003e063c0c1800d17de193425a801917d500360198005031e00fc0068b1d001631cc8f189d6801b00cc00280290e02002c381800d05de0a7407f82e70a720b1c0bb818f00aa007c01f86bf0d861ab40138c0d18862fe4614889118aa25a41ed85af1dde155a014c2a30009003600280330306063c00f803f00161b0435f86c3001a2784014802718e6478c1ac402997c6010c5f7400d80aa001401981830e0600343bf81d10796063c01f8029005e010c0058c4300820b241ed8c36801b00140198183031e015400f803f0e061afc36181d700b20134006803d180e2f3c60d81bf07e21f6201ec703000a) (ReplayFast.packedGroup 6 0x40158179030a062c14d8d971b0a36f470f80190dba386437e86ff005200f46b281651b960bbc06181bf208e24dc1a78382805300ac00c829b1c3e001400b8e3d0dba0a2408b8027031636f407c81791b2e077402f80791bae163c01880c9005238cc4a0850d007e097c1ee8e2b04ea384a01fc1210ca6058a00cc02b0536387c013818b1b7a03e40bc8d9703ba06146c2810f00be375c01c837b050a1f843ac875b0e7a32346b2803d1c7a231c719850d0c42031442482f71c8e384c71590a307b6006201ec005004e163c84b4039800a03e46eb8047004e163c74180371c2638cc11482f3057a38f413c9097072a35940618e2a8057001467780270b1e007400680370dba045c23f8fd31c32014c37e875e804f001475489451c8238cc0958e448033058c0914017800a0f3400280170006006446890b08027004c0014019803203d400b841d000604cc205401b8da21b4c5a74019843a00141fa871710d9005e2c58004801b00440068e38802b1524002400f800a1b7419f400d827a38ca005ca7f1f5a2d4a002c00d0172002c00280988017006400a800f0016191c00b8055004e11a423e89510071003e00a80170016003c23880ba801f0054007806b00361b4c015401b8032006c00b800b00aa009c01e80d713da2a2400c803d0232005400b80430292075c826803e8087006400b800500160154365803d0232006c0e281c702b6062c26e821b007e039406f403f8016005c73085cb009100f600c8015002e015402190eb0241006e00b800b08d2005c00c8055002a006c01e80d700ba048428d876b039e22344f9403d802e002c00c8055004e095a00dc0170032015400d80278122024a00dc0170282095c0054019802a006403f815f13be01aa00cc01500320274032808c803317d400a800b003602240a1809f003214d40598094803716ec29f859b109e002c00b806b1f7218e404b84710b050056031800b801a01dc02d80b90015003600a8005801a009c05c801707d2006c040803d0ca24464022803f000901160358651002e11ac23b805b0ba601140948920808b02843318672807f090c23b80ed00d500f603580b9003602040068027007e0284339834f007a3454042403d814602e401e8080807f005c8aa865901561c342db80b30092010c0868005099a3c3c02d846904b100ae00b807f00ea196403d870d0b6e02cc03b8049013613d200dc01b001a02e402d808100de494403b401b804e005c23b84710176006c056807a801b2f1c0064027804e38fc00b4027868a176403580b903fa451402d8027001a1a4c336802b011a023c4f5402b802e003c03d8d150136015427b84cd0089009e0fe8076801b02e4006815f00d6005c368866101ba1c32006c15f0172005c3688671016e00ac0558051009e1634013800d0dc61c3400b85b70166010c02a815b021a0124002844f007d009e02d802702bd014601580b70ce2005c1e580508057005c23b801708d602dc1f4806b02be02e402d815900560cdc3288f068057445c05e802b00ed018e23b801680a311c4033404f8176056473a404980aa013201cc039021a018a01ed21b0009005e05c80810036005a011c129070900761de801d0046004471c40239cba1bf490485451d663684226894501b2008a00ece5d0dfa0ef42a2801d0022012401e8cea8093007472e86fd077a151409e8e33007b11342538eb30047008c280805301963f4a011d00d232a11fa008c011027205346774011827e33c2006cbc71cf207f485b80b700d60acc03e80ee800b00540028115019e038c07f86bb066e10441f68361035e0384090803d08821bf400882ee800b013c0688015065a0fb415f8d41000a0b9405a802301ca0034024404f802a013c0288337001b005400686bb00e61bf403183d917a101ce35d83ed05ce0f74031c121219a0022028c0870046013c35d800500a2018c07380b5022601cc1724063802a07f481e806b0d721ad435d83ed00c6016c052822d05ca040422083d9024213348f98f9302cd029635d82b307ba0352043c3370029014602786bb002a0fb4328800d022204841ee833705cd0036006865106c61aec1f689fb00a202bc19e82ed023a01ce1ee812080c70d841b186bb093623bc1ee80110241013e00a81fd00ea01ac027806300b6174c32c801507da225c15980f1216e4552027c06b002a07f420e800507da0b1c0af804f00b601cc32783ed005a11b423a859f087901ce327806b0cb21a2418d80b105cd013e0af85d50cb2013c03983b7222e1a1c3448f8900c20bd48fd80fd0a0e1e5c08f87830812371200bc07b2456000a00ac0e900ea021c02d806b002a0d6c05c86590ba60fb416380811e1e225c15980f111561a7c36983fd06d22aac05287130842108c114850f0646005a00ac06b00ea1964043805b0ba60fb48aa8f0f0e1a13342db80f1019a1aec00a804c810f03d41b2808707da029a066c6a3069a1a7c07840b185660332056c16100fd025674a806a8127025409040659a2a01aa00dc005003500f6073817303e6217c004402780ea01dc5678080802f07841174015a2aa1a9c29f80a115561a2c04f400587de024c08580050ca202c401e81690e360e1c29c8016800b03a4049810b000a2c5c8aa802707fa0054563816a802b024c0858005002a01ac26691f323f2)))) (q (q (ReplayFast.packedGroup 5 0x2e4040803d0d66001c76f85b7108a24fc009810b0011000e0038002803318c40004015800215f401f8033002a000c00f80b90102006400e401f9522008c5454019800604cc1a78019004601c400f4019920e006401d8b52806700c4000401d8172020490e8000800f0044000c001006e001c00e4017802e3faa00ec033128a0074096814b1c71007601989451c6a0534725400d9d663ff40264007800e0032002c01d0009008601080048087045c002403f82fa001200bc017072500f67748004807339740024037a412001201accc3000900ce754800480631644002402b8dbe0012014c7150009009e00b8aaa803f005c5574019802e2aca008c58f0009003e1e88004800f00142a4858f000d00360028373002e00142c889a310b2020c76e86b10b9a420422680e501a6038c3ae80fb0696488c06d8fc902a2066a003c083042a173406980e301f5000600280010b22216404189a31dba08e435985cd02ae420406980e3009a37f407d8163038a3f1a000c00500020074002801f00021b7c0138179230d0006002801f0002009c0068031001e05e40c2818b1b2e36146de80070bea1b740be80bf1c56004475980330d760f6401f40118c2e1bd433b4007802e009c00781791b2e062c6de81dd1c8a003470f80290062007c0008011095238f4719850d0bf646840158006801f003400f82ae801b001400f8019004e163c1508cef001a2514226800f137500c600b85031c3e00c41c98e2a806300a400f800105ea01840138031026204bc39783011b2e05e40b7817519de36144288dbc8063009c0f481df1b2e05d46de4029804e0d4c07c818b1b79001e00f800105ea009c09b8125000e051c0aa817919dd007e00b8019052e33bc00f8289001a08847238fef1fee0e4c721870b1c55007e0028297003a0a5c01b800c80330014013801902fa396c00f8179030a062c6cb8d851b7a0774087802900720a6c70f4029800a005c013801f02f2365c0c28d85021e375c023818b1b7a077400c8e5b02fa000411380111c7a00a47198447018203dc715802b8aea046c7214029800a005c0008027003e05e400c8e451cb605f47f084a91c8e0e4c2fc81471519007e01582ac8033006413882ad002e007c71e8dd70032089c030802702f206140c58d971b0a36f40ee8047021e00a40188e33088e030409a80f71c561d642ba830b0fc2390c1bd804a8063001401380790b1e251408b8fd280533d5c00c401f9d6600641388029002300140138eb31c66163c7228011007a17ec0bc8185031601e46b28b4f1b2e36146de9095029e007c277827280530aa401a8616803300146eb80270172) (ReplayFast.packedGroup 3 0x44018857d00b20a1c01183850aae14dc0ae4007800600ac01e8001002200c42be8039000a00d437e86ff02f201e40c2818b0be60e9c85a87b1114601041ed80c7021a35043bf80250152001c2ab8286800f000c1bd8d9d1b0e36fc8238d668007000c01380070012010c12180b9145e3e6453f4009969e00cc003802116a629fc32d802d080638bc00b8e52800f00540038003169e002c01340038032000a003c003000215f40038ecb004d001e0018015000200c405c8009000e00645a7806922a6291a003c0010062001c23f8009000200c400180150afa3b2c5a7806922a6054c01489e5005e2ea44c740099516)) (q (ReplayFast.packedGroup 2 0x5e414b91868017000c000800980620012003c003000200c40038005000600ac00081790536461a003c003005600f40008031000e00246798e211ca205e40c2818b1b3a361c6df810f01f2394c00584a708ae003404590828017000c6ce8e5106f638ec1da8057004e0c7c0ae4009800e0004001802b007a) (q (ReplayFast.packedGroup 1 0x1b40024007800600040188005000e16dc00583fd00361c42005c00102f2000c015835b074d001e0038003005600f43384007800600ac00080070016) (ReplayFast.packedGroup 0 0x7800300020024002800102f2000c1448eb4800b000c0008031000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33235 : (runProg 6 (evenMask 217) (s33235,get4 s33235 0) p33235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h98 h104 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4094 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z5315,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R Z6254 u28 28),Z1559,Z1559⟩,⟨(R Z2634 u179 179),(R Z7624 u104 104),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4435 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),(R Z5475 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u98 Z1760 98),Z6715,(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2885⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4658 u48 48) u112 112) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5715,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6865,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z585 76),Z5015,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1361,(R (R Z5838 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2245,(R Z7077 u104 104),Z2245,Z2245⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z5371,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6406,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z7696 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨(R u84 Z1008 84),(R Z5608 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1803,Z6748,Z1803,Z1803⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,(R Z5758 u107 107),Z1197,Z1197⟩,⟨(R u71 Z2022 71),Z6888,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨Z621,(R (R Z5040 u48 48) u112 112),Z621,Z621⟩,⟨Z1387,(R Z5864 u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7262,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4286 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z5395,Z859,Z859⟩,⟨Z1656,(R Z6514 u104 104),Z1656,Z1656⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7759 u28 28) u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4563 u48 48) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1054 93),(R Z5663 u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1838,Z6779,Z1838,Z1838⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z473,(R Z4933 u117 117),Z473,Z473⟩,⟨Z1224,Z5781,Z1224,Z1224⟩,⟨(R u57 Z2097 57),Z6940,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3378⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5212,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1432 76),Z6018,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2423 u48 48),(R Z7469 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4323,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5436 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1740 98),Z6650,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u63 Z2836 63),(R (R Z7825 u104 104) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4612 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R (R Z5690 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1902,Z6822,Z1902,Z1902⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z520 76),Z4960,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5809 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u98 Z2171 98),Z6991,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3430⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6098,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2547 121),(R (R Z7559 u104 104) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4104,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,Z5321,Z772,Z772⟩,⟨(R u63 Z1572 63),Z6306,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2655,(R Z7633 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4448,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5486,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u98 Z1764 98),Z6720,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),(R (R Z4662 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5725 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z6869 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u76 Z589 76),(R Z5021 u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1369,(R (R (R Z5843 u48 48) u112 112) u117 117),Z1369,Z1369⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7153 u104 104),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4240 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5378 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1634,Z6434,Z1634,Z1634⟩,⟨Z2674,(R (R Z7725 u104 104) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z288,Z4516,Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),Z5615,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1816 u107 107),Z6758,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z2949 121)⟩,⟨⟨Z436,(R Z4711 u117 117),Z436,Z436⟩,⟨(R Z1207 u20 20),Z5765,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2046,Z6892,Z2046,Z2046⟩,Z3325⟩,⟨⟨(R u93 Z631 93),(R Z5047 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨Z2336,Z7300,Z2336,Z2336⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4292,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,(R (R Z5400 u48 48) u112 112),Z881,Z881⟩,⟨(R u1 Z1674 1),(R Z6542 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2812 126),(R Z7763 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4575 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5669,Z1077,Z1077⟩,⟨(R u98 Z1859 98),(R Z6791 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 Z479 76),Z4941,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1228,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1228,Z1228⟩,⟨(R u121 Z2117 121),Z6953,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨Z681,(R (R Z5240 u48 48) u112 112),Z681,Z681⟩,⟨(R u76 Z1436 76),Z6034,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7502 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,Z5448,Z908,Z908⟩,⟨(R u98 Z1746 98),(R Z6674 u104 104),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u63 Z2843 63),Z7831,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z334,(R (R Z4622 u48 48) u112 112),Z334,Z334⟩,⟨Z1125,Z5695,Z1125,Z1125⟩,⟨(R Z1921 u117 117),(R Z6839 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z573 76),Z4981,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5817 u48 48) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2194,Z7003,Z2194,Z2194⟩,Z3446⟩,⟨⟨(R u7 Z722 7),(R (R Z5285 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6134,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7588 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4115,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z5346,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u93 Z1582 93),(R Z6342 u116 116),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2659,Z7642,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4460,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R Z5491 u48 48) u112 112),Z969,Z969⟩,⟨Z1770,(R Z6729 u116 116),Z1770,Z1770⟩,(R Z2926 u116 116)⟩,⟨⟨(R u1 Z392 1),(R (R Z4666 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5735 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z593 76),(R Z5027 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1375,(R (R (R Z5848 u48 48) u112 112) u117 117),Z1375,Z1375⟩,⟨(R u76 Z2288 76),Z7185,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4256,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z5384 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z6450,Z1639,Z1639⟩,⟨Z2683,(R Z7740 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z293,(R Z4539 u117 117),Z293,Z293⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5634 u48 48) u112 112) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,(R Z6762 u116 116),Z1824,Z1824⟩,(R u121 Z2955 121)⟩,⟨⟨Z457,Z4721,Z457,Z457⟩,⟨(R u84 Z1213 84),(R (R Z5771 u48 48) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2055 u48 48),Z6897,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3352⟩,⟨⟨(R u93 Z641 93),Z5196,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),Z5982,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7322 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4300 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z5405,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z6562 u28 28) u116 116),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u126 Z2818 126),(R Z7767 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5680 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1877,Z6806,Z1877,Z1877⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z485,Z4947,Z485,Z485⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),(R Z6972 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3413⟩,⟨⟨(R Z701 u110 110),(R (R Z5261 u48 48) u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6050,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2509 57),Z7513,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4348,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z917,Z5454,Z917,Z917⟩,⟨(R u98 Z1752 98),Z6690,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7844 u104 104) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,Z5700,Z1129,Z1129⟩,⟨Z1928,(R (R Z6846 u28 28) u116 116),Z1928,Z1928⟩,(R Z3118 u116 116)⟩,⟨⟨(R u76 Z577 76),(R (R Z4995 u48 48) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1336,(R (R Z5821 u48 48) u112 112),Z1336,Z1336⟩,⟨Z2204,(R Z7022 u104 104),Z2204,Z2204⟩,Z3470⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5294 u48 48) u112 112) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),Z6158,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u98 Z2596 98),(R Z7593 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4205,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z790 76),Z5358,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u93 Z1591 93),(R Z6382 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2663 u116 116),(R Z7668 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z265,Z4476,Z265,Z265⟩,⟨(R u84 Z1001 84),Z5506,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z6741,Z1790,Z1790⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5750,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z597 76),(R (R Z5036 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1379,Z5855,Z1379,Z1379⟩,⟨Z2310,(R Z7253 u28 28),Z2310,Z2310⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4268,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R (R Z5390 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,(R Z6486 u116 116),Z1652,Z1652⟩,⟨Z2731,(R (R Z7752 u28 28) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z298,Z4547,Z298,Z298⟩,⟨(R Z1044 u29 29),Z5641,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1828,Z6767,Z1828,Z1828⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1220 84),Z5776,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),Z6925,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359⟩,⟨⟨Z653,Z5202,Z653,Z653⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6002,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2412,(R Z7381 u116 116),Z2412,Z2412⟩,Z3690⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4308,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z897,(R Z5412 u117 117),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z6634 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2827 63),Z7779,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5685,Z1105,Z1105⟩,⟨Z1895,(R Z6813 u104 104),Z1895,Z1895⟩,(R u57 Z3033 57)⟩,⟨⟨Z512,Z4955,Z512,Z512⟩,⟨(R u121 Z1271 121),(R (R Z5803 u107 107) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6982 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z705,(R (R Z5270 u48 48) u112 112),Z705,Z705⟩,⟨(R u93 Z1485 93),Z6074,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2525 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4422,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z940 u20 20),Z5467,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1756 98),Z6706,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2876 u127 127),(R Z7852 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4652 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5710 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6853,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u76 Z581 76),Z5006,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1340,Z5830,Z1340,Z1340⟩,⟨(R Z2210 u171 171),Z7062,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3489⟩,⟨⟨(R u71 Z745 71),Z5301,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1545 126),Z6218,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2620,(R Z7613 u104 104),Z2620,Z2620⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4095 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z5317,Z754,Z754⟩,⟨(R u63 Z1560 63),Z6270,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2635 u179 179),(R (R Z7625 u104 104) u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4439,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z947 84),(R Z5479 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u98 Z1761 98),Z6716,(R u98 Z1761 98),(R u98 Z1761 98)⟩,Z2888⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4659 u48 48) u112 112) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5718 u48 48) u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6866,Z1977,Z1977⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z586 76),Z5016,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R (R Z5839 u48 48) u112 112) u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2250,(R Z7097 u28 28),Z2250,Z2250⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4233,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z808 u112 112),(R Z5373 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6410 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z7698,Z2669,Z2669⟩⟩,⟨⟨Z271,Z4496,Z271,Z271⟩,⟨(R u84 Z1010 84),(R (R Z5610 u48 48) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1813 u107 107),Z6752,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z428 65),(R Z4696 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1202,(R Z5759 u107 107),Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z6889,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨(R Z625 u29 29),Z5042,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1388,Z5866,Z1388,Z1388⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7273 u104 104),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4288 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5397 u48 48) u112 112),Z864,Z864⟩,⟨Z1657,Z6518,Z1657,Z1657⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7760 u28 28) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4564 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1060 93),(R (R Z5665 u48 48) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u98 Z1846 98),Z6786,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z476,Z4935,Z476,Z476⟩,⟨(R u84 Z1225 84),(R Z5783 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2099 57),(R Z6941 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3380⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5215 u48 48) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1433,(R Z6022 u116 116),Z1433,Z1433⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7472 u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4324,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z5443,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 Z1741 98),(R Z6654 u104 104),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u63 Z2839 63),Z7827,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4613 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,(R (R Z5691 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1908,Z6823,Z1908,Z1908⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u76 Z522 76),(R Z4962 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5811 u107 107) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u98 Z2177 98),(R Z6995 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6114,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4107 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z779 u12 12),Z5325,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1574 u29 29),(R Z6310 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2656,Z7634,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4450,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,(R (R Z5488 u48 48) u112 112),Z956,Z956⟩,⟨Z1765,(R Z6721 u28 28),Z1765,Z1765⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z386 u104 104),(R (R Z4663 u48 48) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R (R Z5732 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z6871,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1370,(R (R Z5844 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z5379,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1635,Z6438,Z1635,Z1635⟩,⟨Z2677,(R (R Z7736 u28 28) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z289,(R Z4520 u107 107),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z6759 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2951 121)⟩,⟨⟨Z440,(R Z4712 u117 117),Z440,Z440⟩,⟨(R u84 Z1209 84),(R (R Z5768 u48 48) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2052 u48 48),Z6894,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3326⟩,⟨⟨Z632,(R Z5051 u117 117),Z632,Z632⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨Z2339,Z7301,Z2339,Z2339⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4296,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R Z5401 u48 48) u112 112),Z882,Z882⟩,⟨(R (R Z1680 u34 34) u161 161),(R (R Z6550 u28 28) u104 104),(R (R Z1680 u34 34) u161 161),(R (R Z1680 u34 34) u161 161)⟩,⟨(R u126 Z2813 126),(R (R Z7764 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4576 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5670,Z1079,Z1079⟩,⟨(R (R Z1869 u104 104) u116 116),Z6795,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z481 76),Z4942,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1232,(R Z5793 u107 107),Z1232,Z1232⟩,⟨(R u121 Z2119 121),(R Z6954 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨Z683,(R (R Z5251 u48 48) u112 112),Z683,Z683⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6038,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7503,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4341 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z5449,Z909,Z909⟩,⟨(R u98 Z1749 98),(R Z6678 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2848,(R (R Z7835 u104 104) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4623 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,Z5696,Z1126,Z1126⟩,⟨(R Z1922 u117 117),(R Z6841 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z574 76),(R (R Z4984 u48 48) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5818 u48 48) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2196,(R Z7017 u104 104),Z2196,Z2196⟩,Z3447⟩,⟨⟨(R u7 Z723 7),Z5290,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6142,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7590 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z784 u12 12) u48 48),Z5347,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1584,Z6354,Z1584,Z1584⟩,⟨(R Z2660 u116 116),(R (R Z7647 u28 28) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4464,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z5492 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1773,Z6731,Z1773,Z1773⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u1 Z396 1),(R (R Z4667 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),(R (R Z5736 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6878,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z594 76),(R (R Z5029 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1376,(R (R Z5850 u48 48) u112 112),Z1376,Z1376⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7217 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5386 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,Z6466,Z1640,Z1640⟩,⟨(R Z2689 u20 20),(R (R Z7749 u28 28) u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z294,(R Z4540 u117 117),Z294,Z294⟩,⟨Z1023,(R (R Z5635 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,(R u121 Z2956 121)⟩,⟨⟨Z459,Z4723,Z459,Z459⟩,⟨(R u84 Z1215 84),(R (R Z5772 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2056 u48 48),Z6898,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3353⟩,⟨⟨(R u93 Z644 93),Z5197,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1425 84),Z5986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7357 u28 28) u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3666⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4303,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z891 84),Z5406,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6566 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2821 u117 117),(R (R Z7768 u28 28) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4583,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5682,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1879,(R Z6808 u28 28),Z1879,Z1879⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z486,(R Z4948 u117 117),Z486,Z486⟩,⟨(R u121 Z1265 121),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6973,Z2136,Z2136⟩,Z3415⟩,⟨⟨(R Z702 u110 110),Z5263,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1479 93),Z6054,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u57 Z2512 57),(R Z7520 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3793⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4350,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z928,(R (R Z5457 u48 48) u112 112),Z928,Z928⟩,⟨(R u98 Z1753 98),(R Z6694 u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7846 u104 104) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4649 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5702 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z6847 u28 28),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u76 Z578 76),Z4997,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1337,(R Z5824 u117 117),Z1337,Z1337⟩,⟨Z2206,(R Z7028 u104 104),Z2206,Z2206⟩,Z3471⟩,⟨⟨(R u71 Z739 71),(R (R Z5295 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),(R Z6162 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2608 u116 116),(R Z7594 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),Z5363,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1604 u127 127),Z6386,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2664 u116 116),(R Z7671 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,(R (R Z4485 u48 48) u112 112),Z267,Z267⟩,⟨(R u84 Z1002 84),(R (R Z5591 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,(R Z6743 u104 104),Z1791,Z1791⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z421 65),Z4683,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u76 Z598 76),(R (R Z5037 u48 48) u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1384,(R Z5857 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7254 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3551⟩⟩,⟨⟨⟨Z35,Z4272,Z35,Z35⟩,⟨(R u65 Z851 65),Z5391,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1653,(R Z6494 u28 28),Z1653,Z1653⟩,⟨Z2735,(R Z7753 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),Z4548,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R (R Z5656 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1835,Z6770,Z1835,Z1835⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z469 76),(R (R Z4930 u48 48) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1221 84),Z5777,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2091 57),Z6926,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372⟩,⟨⟨Z654,(R Z5204 u117 117),Z654,Z654⟩,⟨(R u84 Z1429 84),Z6006,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2413 63),(R Z7413 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4320,Z88,Z88⟩,⟨Z899,(R Z5413 u117 117),Z899,Z899⟩,⟨(R u65 Z1703 65),Z6638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),(R Z7821 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4602 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,(R (R Z5687 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1897,Z6814,Z1897,Z1897⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z514 u12 12),Z4956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5804 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6983,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨(R u7 Z707 7),Z5271,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1487 93),(R Z6082 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2535 121),(R Z7530 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4424,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z941 u20 20),(R Z5469 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1757 98),(R Z6710 u116 116),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z4654 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z5711,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z1957 98),Z6855,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u76 Z582 76),Z5007,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1341,(R Z5832 u117 117),Z1341,Z1341⟩,⟨(R Z2212 u171 171),(R Z7063 u104 104),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3491⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1546 126),Z6222,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2623,Z7615,Z2623,Z2623⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4096 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5319,Z758,Z758⟩,⟨(R u63 Z1562 63),Z6282,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2651,(R Z7630 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z194,(R (R Z4442 u48 48) u112 112),Z194,Z194⟩,⟨(R u84 Z948 84),(R (R Z5481 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u98 Z1762 98),Z6717,(R u98 Z1762 98),(R u98 Z1762 98)⟩,Z2897⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4660 u48 48) u112 112) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5722 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z6867 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z587 76),(R Z5017 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5840 u48 48) u112 112),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2256,(R (R Z7132 u28 28) u104 104),Z2256,Z2256⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z5375 u48 48) u112 112),Z811,Z811⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6422,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z7713 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z285,(R Z4500 u117 117),Z285,Z285⟩,⟨(R u84 Z1013 84),Z5611,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1814,Z6755,Z1814,Z1814⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z430 65),Z4700,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),(R (R Z5761 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u104 104),Z6890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3322⟩,⟨⟨(R u93 Z628 93),(R Z5043 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1389,(R Z5869 u117 117),Z1389,Z1389⟩,⟨Z2332,(R Z7276 u116 116),Z2332,Z2332⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4290,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,(R (R Z5398 u48 48) u112 112),Z869,Z869⟩,⟨Z1658,(R Z6526 u116 116),Z1658,Z1658⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z315 7),Z4567,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),Z5667,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z1848 98),(R Z6788 u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z477 76),Z4937,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1226 84),(R Z5784 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2100 57),(R Z6949 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382⟩,⟨⟨Z679,Z5235,Z679,Z679⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6026,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7481 u104 104) u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R Z5445 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1743 98),Z6662,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u63 Z2840 63),(R Z7828 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4614 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z5693,Z1123,Z1123⟩,⟨Z1919,Z6826,Z1919,Z1919⟩,Z3071⟩,⟨⟨(R u76 Z525 76),Z4964,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,(R (R Z5812 u107 107) u117 117),Z1288,Z1288⟩,⟨(R Z2185 u110 110),(R (R Z6996 u28 28) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3443⟩,⟨⟨(R u7 Z719 7),(R (R Z5281 u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6118,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2560,(R Z7578 u28 28),Z2560,Z2560⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4111,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z5340,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u93 Z1580 93),Z6334,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2657,Z7636,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z5489 u48 48) u112 112),Z958,Z958⟩,⟨Z1767,(R Z6726 u104 104),Z1767,Z1767⟩,Z2913⟩,⟨⟨Z387,(R (R Z4664 u48 48) u112 112),Z387,Z387⟩,⟨(R u71 Z1165 71),(R (R Z5733 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z6874 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z591 76),(R Z5023 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1372,(R (R Z5845 u48 48) u112 112),Z1372,Z1372⟩,⟨(R u76 Z2283 76),(R (R Z7165 u104 104) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z5380,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,(R Z6442 u116 116),Z1637,Z1637⟩,⟨Z2678,(R Z7738 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z290,(R (R Z4526 u48 48) u112 112),Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5625 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1818,Z6760,Z1818,Z1818⟩,(R u121 Z2952 121)⟩,⟨⟨Z446,(R Z4715 u117 117),Z446,Z446⟩,⟨Z1210,(R (R Z5769 u48 48) u112 112),Z1210,Z1210⟩,⟨Z2053,Z6895,Z2053,Z2053⟩,Z3328⟩,⟨⟨(R u93 Z635 93),(R Z5052 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7302 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3661⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4298 u117 117),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z884,Z5403,Z884,Z884⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6554 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u126 Z2815 126),(R Z7765 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4578,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R (R Z5673 u48 48) u107 107) u112 112),Z1082,Z1082⟩,⟨Z1871,Z6797,Z1871,Z1871⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z482 76),(R (R Z4945 u48 48) u112 112),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1235,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z6957 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z689,Z5253,Z689,Z689⟩,⟨(R u84 Z1438 84),Z6042,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7510 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3752⟩⟩,⟨⟨⟨Z141,(R (R Z4342 u48 48) u112 112),Z141,Z141⟩,⟨Z910,(R Z5450 u117 117),Z910,Z910⟩,⟨(R u98 Z1750 98),(R (R Z6682 u104 104) u116 116),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2857,(R Z7840 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4624 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R Z5698 u117 117),Z1127,Z1127⟩,⟨(R Z1923 u117 117),(R Z6842 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z575 76),Z4985,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5819 u48 48) u112 112) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2198,Z7019,Z2198,Z2198⟩,Z3449⟩,⟨⟨(R u7 Z725 7),(R (R Z5292 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6150 u104 104),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7591 u28 28),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),Z5350,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1585,Z6358,Z1585,Z1585⟩,⟨(R Z2661 u116 116),(R Z7649 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4472,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z5497,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1787,Z6732,Z1787,Z1787⟩,(R Z2928 u104 104)⟩,⟨⟨(R u1 Z398 1),(R (R Z4668 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z5741,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z6879 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z595 76),(R Z5032 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1377,(R Z5853 u117 117),Z1377,Z1377⟩,⟨Z2295,(R Z7250 u28 28),Z2295,Z2295⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4264,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5387 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,(R Z6474 u104 104),Z1641,Z1641⟩,⟨(R Z2691 u20 20),(R Z7750 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z295,Z4543,Z295,Z295⟩,⟨Z1027,(R (R Z5636 u48 48) u112 112),Z1027,Z1027⟩,⟨Z1826,Z6765,Z1826,Z1826⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z461 u12 12),Z4724,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1217,Z5774,Z1217,Z1217⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,Z3355⟩,⟨⟨Z647,Z5198,Z647,Z647⟩,⟨(R u76 Z1426 76),(R Z5990 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2347 u125 125),Z7367,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4304,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z5409,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1698 65),Z6586,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z7776,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5683 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z491,Z4950,Z491,Z491⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2140,Z6976,Z2140,Z2140⟩,Z3418⟩,⟨⟨(R Z703 u110 110),Z5266,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1481 93),Z6058,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2518 57),Z7521,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4352,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z935,Z5462,Z935,Z935⟩,⟨(R u98 Z1754 98),Z6698,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2874 u117 117),(R (R Z7848 u104 104) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4650 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5703 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6849,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3120⟩,⟨⟨(R u76 Z579 76),Z5000,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1338,Z5825,Z1338,Z1338⟩,⟨Z2207,(R (R Z7029 u104 104) u116 116),Z2207,Z2207⟩,Z3472⟩,⟨⟨(R u71 Z740 71),(R (R Z5296 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1542 126),Z6190,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,(R (R Z7595 u28 28) u116 116),Z2613,Z2613⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4227 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R (R Z5366 u48 48) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,Z6390,Z1606,Z1606⟩,⟨Z2665,(R Z7685 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z268,(R (R Z4486 u48 48) u112 112),Z268,Z268⟩,⟨(R u84 Z1004 84),(R Z5594 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1794,Z6745,Z1794,Z1794⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),Z4684,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R Z5755 u107 107),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6886,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317⟩,⟨⟨Z599,(R (R (R Z5038 u48 48) u112 112) u117 117),Z599,Z599⟩,⟨Z1385,(R Z5858 u117 117),Z1385,Z1385⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7256 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z5393 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,Z6506,Z1654,Z1654⟩,⟨Z2738,(R (R Z7754 u28 28) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4561 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u29 29),Z5658,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1836,Z6772,Z1836,Z1836⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u76 Z470 76),Z4931,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1222,(R Z5779 u117 117),Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R Z6927 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373⟩,⟨⟨Z657,Z5206,Z657,Z657⟩,⟨(R u76 Z1430 76),(R Z6010 u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2415 63),(R (R Z7448 u28 28) u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),Z5415,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z6642,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2832,(R Z7823 u104 104),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4608 u107 107) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R (R Z5688 u48 48) u112 112),Z1112,Z1112⟩,⟨Z1898,Z6815,Z1898,Z1898⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z515 u12 12),(R Z4957 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5805 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z6986,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R u7 Z710 7),Z5272,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1490 93),Z6090,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2541 121),(R Z7547 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4428,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z942 u20 20),Z5471,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u98 Z1758 98),Z6713,(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2878⟩,⟨⟨(R u7 Z344 7),(R (R Z4655 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),Z5712,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,Z6863,Z1960,Z1960⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z583 76),Z5010,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1355,(R Z5833 u117 117),Z1355,Z1355⟩,⟨Z2242,Z7075,Z2242,Z2242⟩,Z3495⟩,⟨⟨(R u71 Z748 71),(R Z5308 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z6226 u116 116),Z1553,Z1553⟩,⟨Z2630,(R Z7616 u116 116),Z2630,Z2630⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R (R Z5320 u48 48) u112 112),Z761,Z761⟩,⟨(R u63 Z1563 63),Z6294,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2652,Z7631,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4443 u48 48) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5482,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u98 Z1763 98),Z6718,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),(R (R Z4661 u48 48) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5723 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z6868,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u76 Z588 76),Z5019,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5841 u48 48) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7136 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4239 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z5376,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6430 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2672,Z7717,Z2672,Z2672⟩⟩,⟨⟨Z287,Z4504,Z287,Z287⟩,⟨(R u84 Z1017 84),Z5612,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1815 u107 107),Z6757,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z431 65),Z4704,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),(R Z5764 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,(R Z6891 u28 28),Z2042,Z2042⟩,Z3323⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨Z2334,(R (R Z7285 u104 104) u116 116),Z2334,Z2334⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z873,(R (R (R Z5399 u48 48) u112 112) u117 117),Z873,Z873⟩,⟨(R u1 Z1672 1),Z6530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),(R (R Z7762 u28 28) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4572,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5668 u117 117),Z1076,Z1076⟩,⟨Z1853,Z6790,Z1853,Z1853⟩,Z3018⟩,⟨⟨(R u76 Z478 76),Z4940,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1227 84),Z5786,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2115 121),Z6950,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨Z680,Z5237,Z680,Z680⟩,⟨(R u84 Z1435 84),Z6030,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7491 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4330,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5447 u48 48) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u98 Z1744 98),(R Z6666 u116 116),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u63 Z2842 63),(R Z7830 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4616 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,(R Z5694 u117 117),Z1124,Z1124⟩,⟨(R Z1920 u117 117),Z6838,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z545 u107 107),Z4979,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1296,(R Z5814 u107 107),Z1296,Z1296⟩,⟨Z2191,(R Z7000 u28 28),Z2191,Z2191⟩,Z3445⟩,⟨⟨(R u7 Z720 7),(R Z5283 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6126,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2564,Z7587,Z2564,Z2564⟩,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4112,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z782 u48 48),(R (R Z5345 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u93 Z1581 93),Z6338,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2658,(R Z7641 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4459,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R (R (R Z5490 u48 48) u112 112) u117 117),Z961,Z961⟩,⟨Z1768,Z6728,Z1768,Z1768⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u1 Z389 1),(R (R Z4665 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5734 u48 48) u112 112) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z6875 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z592 76),(R (R Z5025 u107 107) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1373,(R (R (R Z5847 u48 48) u112 112) u117 117),Z1373,Z1373⟩,⟨(R u76 Z2284 76),Z7179,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1638,Z6446,Z1638,Z1638⟩,⟨Z2680,(R (R Z7739 u28 28) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5632 u48 48) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1823,Z6761,Z1823,Z1823⟩,(R u121 Z2953 121)⟩,⟨⟨Z450,(R Z4716 u117 117),Z450,Z450⟩,⟨Z1212,(R (R (R Z5770 u48 48) u112 112) u117 117),Z1212,Z1212⟩,⟨(R Z2054 u48 48),(R Z6896 u104 104),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3351⟩,⟨⟨(R u93 Z637 93),Z5054,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1421,Z5978,Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),Z7314,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4299 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z5404 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6558 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u126 Z2816 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4580,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5677 u107 107),Z1088,Z1088⟩,⟨Z1874,Z6803,Z1874,Z1874⟩,(R u57 Z3022 57)⟩,⟨⟨Z483,Z4946,Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R Z700 u110 110),Z5256,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u76 Z1439 76),Z6046,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,(R Z7512 u28 28),Z2507,Z2507⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4343 u48 48) u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z915,Z5451,Z915,Z915⟩,⟨(R u98 Z1751 98),(R Z6686 u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2858,(R Z7843 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R Z4636 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,Z5699,Z1128,Z1128⟩,⟨Z1924,(R (R Z6843 u28 28) u104 104),Z1924,Z1924⟩,Z3107⟩,⟨⟨(R u76 Z576 76),Z4989,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1322,(R (R Z5820 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2202,(R Z7020 u116 116),Z2202,Z2202⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R (R Z5293 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6154,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4204,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,(R (R Z5356 u48 48) u112 112),Z787,Z787⟩,⟨(R u93 Z1590 93),Z6374,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2662 u116 116),Z7667,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4474,Z247,Z247⟩,⟨(R u84 Z999 84),Z5500,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1788,Z6733,Z1788,Z1788⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5748 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z6881 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z596 76),Z5034,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1378,Z5854,Z1378,Z1378⟩,⟨Z2306,(R (R Z7252 u28 28) u104 104),Z2306,Z2306⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4266,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5388 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,Z6478,Z1642,Z1642⟩,⟨(R Z2692 u20 20),(R Z7751 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z296,Z4544,Z296,Z296⟩,⟨Z1030,Z5638,Z1030,Z1030⟩,⟨Z1827,Z6766,Z1827,Z1827⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z462 u12 12),Z4921,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1219 84),(R Z5775 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357⟩,⟨⟨Z652,(R (R Z5201 u48 48) u112 112),Z652,Z652⟩,⟨Z1427,Z5994,Z1427,Z1427⟩,⟨Z2401,(R Z7378 u104 104),Z2401,Z2401⟩,Z3689⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4307,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z894 84),Z5410,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1700 65),Z6590,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,(R Z7777 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5684,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,Z6812,Z1894,Z1894⟩,(R u57 Z3032 57)⟩,⟨⟨Z493,Z4954,Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5802 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z6980 u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R Z704 u110 110),(R Z5268 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1484 93),Z6066,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2524 57),(R (R Z7526 u28 28) u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4364,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5466 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u98 Z1755 98),(R Z6702 u116 116),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7849 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4651 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z5705,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6850,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z580 76),(R (R Z5005 u48 48) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1339,(R Z5828 u117 117),Z1339,Z1339⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,Z3475⟩,⟨⟨(R u71 Z742 71),Z5298,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),(R Z6194 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4228 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,(R Z5369 u117 117),Z798,Z798⟩,⟨Z1614,(R Z6394 u116 116),Z1614,Z1614⟩,⟨Z2667,(R (R Z7692 u28 28) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z269,(R (R Z4488 u48 48) u112 112),Z269,Z269⟩,⟨(R u84 Z1007 84),(R (R Z5601 u48 48) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1797,(R Z6746 u116 116),Z1797,Z1797⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R (R Z5757 u107 107) u117 117),Z1191,Z1191⟩,⟨(R u71 Z2021 71),Z6887,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318⟩,⟨⟨(R Z620 u29 29),(R (R Z5039 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1386,Z5860,Z1386,Z1386⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7261,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4280 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5394,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1655,Z6510,Z1655,Z1655⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7756 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4562 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1051 93),Z5661,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1837,Z6776,Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨Z1223,Z5780,Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z6939,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨Z663,Z5210,Z663,Z663⟩,⟨(R u84 Z1431 84),Z6014,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2418 63),(R Z7452 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),Z5431,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 Z1739 98),(R Z6646 u116 116),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u63 Z2834 63),(R Z7824 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4611 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R (R Z5689 u48 48) u112 112) u117 117),Z1114,Z1114⟩,⟨Z1899,Z6817,Z1899,Z1899⟩,(R u121 Z3048 121)⟩,⟨⟨Z519,(R (R Z4959 u48 48) u112 112),Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5808 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u98 Z2164 98),(R Z6990 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3428⟩,⟨⟨(R u7 Z713 7),(R Z5273 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6094 u116 116),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7550 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4431,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z943,(R (R (R Z5474 u48 48) u107 107) u112 112),Z943,Z943⟩,⟨(R u98 Z1759 98),Z6714,(R u98 Z1759 98),(R u98 Z1759 98)⟩,Z2884⟩,⟨⟨(R u71 Z361 71),(R (R Z4656 u48 48) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5713 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z1969 98),(R Z6864 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z584 76),(R (R Z5014 u48 48) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1358,Z5835,Z1358,Z1358⟩,⟨Z2244,Z7076,Z2244,Z2244⟩,Z3498⟩,⟨⟨(R u71 Z749 71),Z5310,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z6234,Z1558,Z1558⟩,⟨Z2632,(R Z7618 u104 104),Z2632,Z2632⟩,Z4080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33235 ok33235)
