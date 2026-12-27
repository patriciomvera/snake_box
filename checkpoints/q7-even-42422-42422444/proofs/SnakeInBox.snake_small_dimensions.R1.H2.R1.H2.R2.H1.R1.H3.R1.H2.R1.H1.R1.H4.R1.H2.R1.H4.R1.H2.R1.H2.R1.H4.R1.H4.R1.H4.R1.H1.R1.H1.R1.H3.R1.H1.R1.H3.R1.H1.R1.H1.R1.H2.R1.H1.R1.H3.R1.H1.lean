import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478555529244) (lf 57349) (lf 57349)) (node (lf 2214846487) (lf 8486340038001930223660) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 1080983764853407834) (lf 4362469408) (lf 4362469408)) (node (lf 57731139018789) (lf 134702925938750) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 134699302060040) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856913457) (lf 666609713886167052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 102266259726498) (lf 123152416636982) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728659) (lf 1130525562327777302) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 101715631349911) (lf 9150422815860589019164) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 8855464081656258527296) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 134701315047462) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 1080962875676033076) (lf 1597573) (lf 1597573)) (node (lf 12819095703) (lf 981879283881033772) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 9150666047623862812768) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 134706147213382) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 774704907479523460) (lf 136348502524010) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611185285) (lf 9150593965840568942644) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 137998104920076) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 738667311682322444) (lf 2056437) (lf 2056437))) (node (node (lf 86321931657363) (lf 9150593950447406153752) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 1117024657037197366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1130514567479771162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 7010483408616565243930) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161560200) (lf 9150539909450900865052) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526453) (lf 1008918473831350348) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 134701583482922) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 1071950177185087530) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 442375) (lf 2483200005) (lf 2483200005)) (node (lf 88521357631641) (lf 1116987273641803820) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 131956831289446) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621357445551800420) (lf 6124949611188743929864) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433745) (lf 6641602569237720039448) (lf 1433745) (lf 1433745)) (node (lf 88859811120685952352403462) (lf 954865381221548086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 1103472078591655956) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 6641530511650192507012) (lf 774704901438930972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 137999447277600) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7969849211738563002400) (lf 3326221) (lf 3326221))) (node (node (lf 120409073868947) (lf 125354795368476) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 8412697198885266473044) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967070927) (lf 16442245168) (lf 14967070927) (lf 14967070927)) (node (lf 3178857) (lf 12348883014) (lf 3178857) (lf 3178857)))) (node (node (node (lf 581639) (lf 1008922871206674443) (lf 581639) (lf 581639)) (node (lf 8265006124671624741008) (lf 8412553066105004310580) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1777861) (lf 1103473177297993736) (lf 1777861) (lf 1777861)) (node (lf 1957999) (lf 738665108900970504) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 864774695634255896) (lf 9731940489) (lf 9731940489)) (node (lf 32438747504683) (lf 1080976068271767606) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974497) (lf 1130525562193559572) (lf 1974497) (lf 1974497)) (node (lf 141303956299993) (lf 101165002260500) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18143619768341) (lf 9150395794262824747036) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 9150666026733141884986) (lf 3557187619) (lf 3557187619)) (node (lf 123709622493337) (lf 1130514568150859812) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162395) (lf 972878685588357156) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 8412526040109193527340) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 9150621005030519259220) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101272225) (lf 134703731900490) (lf 15101272225) (lf 15101272225)) (node (lf 954846692946640920) (lf 1071967769371164742) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548869) (lf 810742494416699403) (lf 548869) (lf 548869)) (node (lf 4228112411) (lf 105564659515436) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 136354072559706) (lf 106115624272032) (lf 106115624272032)) (node (lf 57181383196708) (lf 1130522266879852612) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 42334217805837) (lf 1035953267681312868) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894275619) (lf 9150539922645040398388) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263389532354) (lf 1130484879725854732) (lf 113263389532354) (lf 113263389532354)) (node (lf 7584153648) (lf 666609715362562060) (lf 7584153648) (lf 7584153648))) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 1035953265466703926) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1103469879971020826) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018097) (lf 101165136658454) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 864776897476165660) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002839869819446395028) (lf 126456722931776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 1130522264866586662) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 8781559997477323096102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 12080701492) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 1008900881645305900) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855473108646722584676) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 134703731245130) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828892453707908) (lf 1117024658043895920) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 14832738445) (lf 1103489670241091596) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 972854491231944716) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670547) (lf 9150611964845915668504) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 8043645209526441345082) (lf 3288719399) (lf 3288719399)) (node (lf 14967054487) (lf 137999044902938) (lf 14967054487) (lf 14967054487)) (node (lf 3350935) (lf 1071941381092065306) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 981870487788011548) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280857) (lf 1026932872340865100) (lf 136901614280857) (lf 136901614280857)) (node (lf 8265136760400524181660) (lf 1130522265135022122) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211591) (lf 12348882992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 10000343173) (lf 10000343173)) (node (lf 88521223381137) (lf 136350985551916) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369674949) (lf 16643981418) (lf 15369674949) (lf 15369674949)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 8264916047727113371672) (lf 1695879) (lf 1695879)) (node (lf 1035923583015338118) (lf 1080966172666970166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 1130496974890811412) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 828750302298767380) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230220957683957892) (lf 8412490002516081475612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622125) (lf 8412724206189379584058) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956297240) (lf 134700912672800) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3260687) (lf 1071944679626948640) (lf 3260687) (lf 3260687))) (node (node (lf 981886983818403986) (lf 126454307012636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 102816351084699) (lf 8486511196778003169364) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018337) (lf 138003205521456) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342697) (lf 118759604682840) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 1080980467862077524) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 9150449850652492824628) (lf 2885984291) (lf 2885984291)) (node (lf 14497120392) (lf 137997836484616) (lf 14497120392) (lf 14497120392)) (node (lf 62129856897103) (lf 855785093397463048) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187977) (lf 1026904284635512856) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 1026937269984591926) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069697327248) (lf 1130534358286712852) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1153058410315284664) (lf 101165002719252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48930482233367) (lf 918820090991263772) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550840499) (lf 8412670166292385923136) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 134701181108260) (lf 16711950553) (lf 16711950553)) (node (lf 3293467) (lf 909817289648947236) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230797) (lf 98967589650476) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299262110) (lf 14227947604) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (node (lf 83571944275992) (lf 1071975465952804952) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 548875) (lf 1008900880973791243) (lf 548875) (lf 548875)) (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 140750441873568) (lf 9150612004428334268512) (lf 140750441873568) (lf 140750441873568)) (node (lf 1099008066820260004) (lf 138001863475268) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000834017453136398098442) (lf 15301640199) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10773348923200854310916) (lf 8486484157588052852788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1103469879031496716) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 666609717644263436) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 9150539907251877609496) (lf 46731190542357) (lf 46731190542357)) (node (lf 24741830492172) (lf 15301640246) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734747664404) (lf 1130496975293464602) (lf 46734747664404) (lf 46734747664404)) (node (lf 17248952513) (lf 972859988790263830) (lf 17248952513) (lf 17248952513))) (node (node (lf 119309428007061) (lf 918820093004709916) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680279) (lf 136352327729216) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224362949183415074970) (lf 1103512761730449446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211569) (lf 101166478835754) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 116553870131207) (lf 1089541) (lf 1089541)) (node (lf 53328528777233) (lf 1026915280154820652) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953868503918561476612) (lf 15301689444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130857387704486) (lf 138003205652568) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 385041) (lf 16643981323) (lf 385041) (lf 385041)) (node (lf 125906229436549) (lf 9150620987438333214772) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419))) (node (node (lf 117108525703317) (lf 126454038577176) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 112162668904506) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568621060246) (lf 1130496975696117792) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260681) (lf 747685506053357600) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 1008892085552283676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 1035940071595622476) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 1103512761998884906) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342663) (lf 882809992917844030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 1116998268757737483) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938193) (lf 1008905279020384308) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830449360938) (lf 5903633718300100444168) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 927837191354318982) (lf 94568200896536) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416491657) (lf 1008911876090232886) (lf 12416491657) (lf 12416491657)) (node (lf 1974479) (lf 138001058529300) (lf 1974479) (lf 1974479)) (node (lf 2040055) (lf 6272631656766815633428) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 810733698457960476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215908654132681342992) (lf 123157785346106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564368537) (lf 1103475378200330276) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 828753601907441700) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126002723126591642) (lf 123159530176596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510280736) (lf 16845176880) (lf 6510280736) (lf 6510280736)) (node (lf 3187075) (lf 909831583300108350) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 14227767303) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532131) (lf 8412634130898297126964) (lf 11208532131) (lf 11208532131)) (node (lf 58829174300739) (lf 1130507969201946632) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192058031) (lf 972852292208869384) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 1116976278525100056) (lf 1812111379) (lf 1812111379)) (node (lf 90068884532267569981440010) (lf 1117009263874179126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586627) (lf 1130494776001740822) (lf 6107586627) (lf 6107586627)) (node (lf 2056411) (lf 909808493555925012) (lf 2056411) (lf 2056411))) (node (node (lf 48929945329673) (lf 85769020948508) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824083) (lf 116561118134336) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 1130496976098770982) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 101166210220070) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 1008900880973873196) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935485086) (lf 8412724223781565628506) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 1103489673596534846) (lf 15504023779) (lf 15504023779)) (lf 10200743943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862086109429812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 8855392013067104190508) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 134704670638150) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 1117019160485757030) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517413499043) (lf 8412724202890844700724) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336164282380) (lf 1130494775330652172) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 8412724187497681911832) (lf 46732801122309) (lf 46732801122309)) (node (lf 130303739076749) (lf 15435874358) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 138001058578458) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8191264178321450680342) (lf 3187075) (lf 3187075))) (node (node (lf 7969714099905612644488) (lf 8412670146501176623132) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 65425170161687) (lf 8855392030659290234956) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853197) (lf 134702523826218) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 855777392386883626) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 123151745204235) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 1035922479409578028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295802051) (lf 1080990361923174502) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243941) (lf 1130534363252768862) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 8486204919017992585240) (lf 647215) (lf 647215)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 909804095509413900) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 9150666008041444212760) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 8486457139288823463994) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 138001058627616) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 101165807747104) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 1117004865827848268) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 134702925594672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227993) (lf 999903583229689918) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221798021) (lf 13691314252) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 1080962874132054068) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12027736546106338197510) (lf 1103469878763061256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 675614717875765256) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 8486313005409049673752) (lf 3288473613) (lf 3288473613)) (node (lf 101166211170440) (lf 954875276826345526) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679505) (lf 134700107087892) (lf 1679505) (lf 1679505)) (node (lf 66528373178456) (lf 828753600833699860) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10671562903) (lf 8412526031313100505116) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661712) (lf 8855473085556978401338) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2040025) (lf 138001058660388) (lf 2040025) (lf 2040025)) (node (lf 3211543) (lf 972867685371478052) (lf 3211543) (lf 3211543))) (node (node (lf 17594132414484) (lf 7527082324569524437036) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356211759) (lf 9150611997831264501844) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248821471) (lf 138001461477438) (lf 17248821471) (lf 17248821471)) (node (lf 810731504870522904) (lf 909834881834991684) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 5903624713299868942348) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 1080983764853276726) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 7969714098252183502870) (lf 2056413) (lf 2056413))) (node (node (lf 84122774184073) (lf 8043618171436002656284) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 8486511185782886891584) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083866) (lf 138001058676774) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162407) (lf 909828290939273254) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 1116987273641377836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738289045536) (lf 125358956118106) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (lf 864776894657298439))))) (node (node (node (node (node (lf 90117) (lf 1116978477548142603) (lf 90117) (lf 90117)) (node (lf 4228128799) (lf 837764095804915756) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389089) (lf 1117012562409242714) (lf 106115691389089) (lf 106115691389089)) (node (lf 57181383442500) (lf 138001460822078) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 614411) (lf 15033171975) (lf 614411) (lf 614411)) (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 137997836943368) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584202856) (lf 828743704692031500) (lf 7584202856) (lf 7584202856))) (node (node (lf 14161207443) (lf 9150503878454858579992) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 1080987063388209206) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 134700241584150) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 765694404723032086) (lf 2007261) (lf 2007261))) (node (node (lf 119307817394327) (lf 102265050841116) (lf 119307817394327) (lf 119307817394327)) (node (lf 101716973625493) (lf 9150611986836148224064) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 137999849930790) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 7969849215037097885734) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 1080962874132037643) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 8855419034664868462636) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 131956428636256) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 138004682096710) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918820095555379332) (lf 868359) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369347237) (lf 123157382692916) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 134702523580428) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 828753600296828940) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (node (lf 129753983254668) (lf 16107044918) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002018649834291348) (lf 1130522264061280282) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 828753601236353050) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 9150593979034708475980) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 138000118366250) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 104465953177648) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 1105974) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910173) (lf 11543593004) (lf 106113677910173) (lf 106113677910173)) (node (lf 14295867589) (lf 136354877866086) (lf 14295867589) (lf 14295867589)) (node (lf 1621361843598311524) (lf 6272523563778688778248) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1695889) (lf 7084324427007554584600) (lf 1695889) (lf 1695889)) (node (lf 11745419427) (lf 981886979388424246) (lf 11745419427) (lf 11745419427)) (node (lf 1958095) (lf 1130493676355878932) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 7969669061156398088212) (lf 2007253) (lf 2007253))) (node (node (lf 7822122132367603810436) (lf 6862963500321660567580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 981886980462428218) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297300) (lf 1130514567882424352) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3162383) (lf 909815090625691680) (lf 3162383) (lf 3162383))) (node (node (lf 837756402579759250) (lf 1035913683316555804) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32438948806682) (lf 981901274113589332) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967070879) (lf 16844898352) (lf 14967070879) (lf 14967070879)) (node (lf 3211625) (lf 130854232637510) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122439) (lf 1026937272333533268) (lf 1122439) (lf 1122439)) (node (lf 8265006124671490523280) (lf 837768493851426868) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1613961) (lf 1130494775062216712) (lf 1613961) (lf 1613961)) (node (lf 62129856929895) (lf 828753600028393480) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 954846689523843096) (lf 10805715085) (lf 10805715085)) (node (lf 58827026571307) (lf 1117004865827602486) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843345) (lf 134700107366420) (lf 1843345) (lf 1843345)) (node (lf 141303956299961) (lf 855785094202769428) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 13745439023113) (lf 98966515908636) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 131953878499386) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 1103500666968145956) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 101166076461092) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 810742498040643628) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 126458065109076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17248821409) (lf 138002266783818) (lf 17248821409) (lf 17248821409)) (node (lf 981868290710913048) (lf 1071975465952673862) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548871) (lf 837764092583575559) (lf 548871) (lf 548871)) (node (lf 6375596059) (lf 918828889097732140) (lf 6375596059) (lf 6375596059)) (node (lf 140750441922744) (lf 8486529217773582450784) (lf 140750441922744) (lf 140750441922744)) (node (lf 125909316706469) (lf 1103503967650562116) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 125353386131556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140078338053) (lf 116560312827956) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593524939) (lf 1130485979237498892) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175194349) (lf 7453151215494289850380) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004465171) (lf 8412670144302153367576) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941055082509) (lf 125351439925302) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1130491477735243802) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 972878684648833046) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349909) (lf 9150449837458353291292) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098977826827436180) (lf 1116998268758081600) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 1130525563401519142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 972870983906361386) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 12080021515) (lf 1597587) (lf 1597587)) (node (lf 53330676293663) (lf 9150593961442522431532) (lf 53330676293663) (lf 53330676293663)) (node (lf 55530505150531) (lf 9150621013826612281444) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 138002266128458) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 16107233392) (lf 139275) (lf 139275)) (node (lf 99517413499013) (lf 9150611980239078457396) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906480269) (lf 1130511268005314572) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 76972793659404) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 125354526933016) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 864793390150582330) (lf 4228259887) (lf 4228259887)) (node (lf 16577667223) (lf 1130534358689366042) (lf 16577667223) (lf 16577667223)) (node (lf 3178761) (lf 7969732118148251156512) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 8855419025868775440412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 8855464088253328293964) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 111055641034800) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893785) (lf 864790088797044788) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295801989) (lf 136355548954736) (lf 14295801989) (lf 14295801989)) (node (lf 60480320979018) (lf 5903624711100845686792) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433759) (lf 774702705905336344) (lf 1433759) (lf 1433759)) (node (lf 12416508069) (lf 1116994970222805046) (lf 12416508069) (lf 12416508069)) (node (lf 1695949) (lf 134700106907668) (lf 1695949) (lf 1695949)) (node (lf 8121147447) (lf 7010483405318030360596) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309060) (lf 774704904928591900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 8486511182484352008250) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 137999447556128) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 7969903254934091546656) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952621714) (lf 1080949679992946716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078634) (lf 1008922871877861460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510329944) (lf 134705073340464) (lf 6510329944) (lf 6510329944)) (node (lf 3285391) (lf 1071975470918910040) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 1080980466318344203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 105565196386356) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 134702523547656) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 101164197134344) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1319057) (lf 1035911484024471576) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 1035944469373550646) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 1071957876316946452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346057) (lf 954848888547098652) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170915) (lf 8486457142587358347328) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 137999715991588) (lf 15101272217) (lf 15101272217)) (node (lf 3178785) (lf 972867685371658276) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 918828887084285996) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935583406) (lf 9150666041026793046100) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181475939) (lf 16443179112) (lf 7181475939) (lf 7181475939)) (lf 1080947482513244184)))) (node (node (node (node (lf 286739) (lf 94565113888779) (lf 286739) (lf 286739)) (node (lf 10805829787) (lf 8265096202707324796972) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 125359358771296) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 1130534361507938372) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017453136196747268) (lf 15301927012) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185315) (lf 8855419039062914973748) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1130491476795719692) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 26391299260428) (lf 126450951569462) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216432660) (lf 134700509560858) (lf 48384216432660) (lf 48384216432660)) (node (lf 17248821441) (lf 999881586957139990) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349897) (lf 8855355975473992138780) (lf 101715631349897) (lf 101715631349897)) (node (lf 30239992635415) (lf 8265096220299510841420) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1130534359494672422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244337) (lf 972878685991010346) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 116557292929078) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 8855464070661142249516) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 9150666049822886068324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135255434215590) (lf 1103512765085892696) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 647185) (lf 6346382606463792283672) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 972878683977744396) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190661) (lf 1080947480969691160) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 8043735281518988918842) (lf 7449468971) (lf 7449468971)) (node (lf 135254427451542) (lf 134700912214048) (lf 135254427451542) (lf 135254427451542)) (node (lf 3293449) (lf 972865486348222496) (lf 3293449) (lf 3293449))) (node (node (lf 102815008792731) (lf 8855446047466539712540) (lf 102815008792731) (lf 102815008792731)) (node (lf 1116998273120764056) (lf 8855473095452583051340) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1576312652513787934) (lf 1130534359763107882) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195211) (lf 104465953243198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 1026919677798301748) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1130484879457419272) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177957) (lf 6124994647185017716744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 7527082313574408159256) (lf 1187857) (lf 1187857)) (node (lf 101166211170440) (lf 1026926274868150326) (lf 101166211170440) (lf 101166211170440)) (node (lf 16175079631) (lf 1103486372243030036) (lf 16175079631) (lf 16175079631)) (node (lf 2023655) (lf 738671705970737172) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856673923078) (lf 7527082315773431414812) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124826914795126800) (lf 9150611983537613340730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843417) (lf 1130496975964553252) (lf 1843417) (lf 1843417)) (node (lf 3227925) (lf 7969741127546529169444) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 134706147213360) (lf 15101321437) (lf 15101321437)) (node (lf 3219847) (lf 972881979022819390) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496839159814) (lf 14228185172) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11476967587) (lf 8486421107193269551156) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1103489669972656136) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235982) (lf 8781623031379431981064) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5570207763) (lf 10200989720) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 14227767350) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107586579) (lf 1130496975025029142) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 81370840350740) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233353) (lf 1080949679992520732) (lf 48930482233353) (lf 48930482233353)) (node (lf 837768498751226002) (lf 9150566950839874437184) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232909840411) (lf 134701314867238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 855785095410728998) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 1026915279751790636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015844126878) (lf 8486511200076538052698) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789635) (lf 1130511271360757822) (lf 15369789635) (lf 15369789635)) (lf 10201653272)))) (node (node (node (node (lf 1106053) (lf 1008905281637974068) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 1080987063388291168) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616163) (lf 138003608223814) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 112710479093893) (lf 15436144742) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565667) (lf 8486511179185817124916) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167939596) (lf 1103475376589717516) (lf 5167939596) (lf 5167939596)) (node (lf 679987) (lf 828750301761896460) (lf 679987) (lf 679987))) (node (node (lf 83417800140907063963435012) (lf 8486511163792654336024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119165653132) (lf 131948912394294) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406084) (lf 1130507970409906202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 972859989864153110) (lf 3195139) (lf 3195139))) (node (node (lf 7969822190145161576596) (lf 8486457122796149047324) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 531458844581576742) (lf 9150539935839179931724) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832853149) (lf 138001058709546) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 8781505956480817807402) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 125353386082358) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 9150620983040286703660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369543875) (lf 1117019159479009382) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 134706147213416) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 8855139800492854706200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 131953475846196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 972854491232124940) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 131951596797976) (lf 117108525670533) (lf 117108525670533)) (node (lf 11745452199) (lf 954865382698156090) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1130507970812559392) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 909828290536620064) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 1026906484061798428) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 9150666036628746534988) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 138001460478000) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277145) (lf 104465953521726) (lf 3277145) (lf 3277145)))) (node (node (node (lf 73735) (lf 13690830859) (lf 73735) (lf 73735)) (node (lf 8264866511433774596240) (lf 12080037940) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1468229558381068294) (lf 1130491476527284232) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906676909) (lf 828750301493461000) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 810731502924365848) (lf 2214731785) (lf 2214731785)) (node (lf 12349390984) (lf 1026932871938015286) (lf 12349390984) (lf 12349390984)) (node (lf 16175079629) (lf 137998641971220) (lf 16175079629) (lf 16175079629)) (node (lf 8121139304) (lf 747678908983590932) (lf 8121139304) (lf 8121139304))) (node (node (lf 10671546515) (lf 8486313007608072929308) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1777817) (lf 1130507971080994852) (lf 1777817) (lf 1777817)) (node (lf 3227927) (lf 90166933192740) (lf 3227927) (lf 3227927))) (node (node (lf 17594132414476) (lf 7822230229749414133804) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576148527) (lf 125358553464916) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321377) (lf 134703329247300) (lf 15101321377) (lf 15101321377)) (node (lf 83571943850008) (lf 972888576092618822) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 1253513) (lf 14630469643) (lf 1253513) (lf 1253513)) (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 1103500665089097736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 6051198665889813790732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 8412580072309605793816) (lf 12013707411) (lf 12013707411)) (node (lf 95669055742114) (lf 14630469686) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916691) (lf 1103489670912180246) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 738672806958759958) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 8264979100320919928860) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 8855446067257749012544) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033282596890) (lf 1103486373450989606) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211559) (lf 972878685722574886) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489035404) (lf 11543167020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362584112) (lf 1035947768177016922) (lf 4362584112) (lf 4362584112)) (node (lf 1035953273856082082) (lf 1130522266477199422) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 864776894657298443))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 155653) (lf 155653)) (node (lf 6375612447) (lf 9150422824656682041388) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 14630600794) (lf 141300197744825) (lf 141300197744825)) (node (lf 57181383442468) (lf 1130534361105285182) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 954862084163272756) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1130534357481406472) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129789796400) (lf 7010429357724455305228) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161240211) (lf 112160387203096) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131685) (lf 1117015860944044086) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 137998776467478) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 82468070096918) (lf 1941725) (lf 1941725))) (node (node (lf 101715094462601) (lf 8043645193033766928412) (lf 101715094462601) (lf 101715094462601)) (node (lf 1098979476296319140) (lf 125357211287616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 909818389160575014) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 119858310889516) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 136354475212896) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780391) (lf 1130522267282505802) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 918828891648401540) (lf 1106026) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056197) (lf 8486529193584326639668) (lf 12148056197) (lf 12148056197)) (node (lf 14832738501) (lf 138001058463756) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 7969759128750899150860) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235091) (lf 8486529178191163850776) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 16643981366) (lf 1433647) (lf 1433647)) (node (lf 14564352151) (lf 1130525562596212762) (lf 14564352151) (lf 14564352151)) (node (lf 3293443) (lf 855785094605422618) (lf 3293443) (lf 3293443))) (node (node (lf 32437539397651) (lf 8412697168098940895260) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 123158993305676) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 12348604464) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 442379) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954589) (lf 9150666019036560490540) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369609413) (lf 1117024657037197418) (lf 15369609413) (lf 15369609413)) (node (lf 61030076801099) (lf 630578717843881992) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1302663) (lf 7822194189957278826520) (lf 1302663) (lf 1302663)) (node (lf 15503515811) (lf 1026922976333217846) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 1103473178103300116) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 828747003763834900) (lf 2007221) (lf 2007221))) (node (node (lf 7822230220957885309074) (lf 7527046286976412385308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040583343) (lf 9150566947541339553850) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960920) (lf 1103503965234642976) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3211535) (lf 972865486348402720) (lf 3211535) (lf 3211535))) (node (node (lf 981871590655615122) (lf 8855473069064303984668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 138002265882672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3228009) (lf 972888582535184458) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1237127) (lf 1035944471588290644) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 9150422829054728552500) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 1130496974085505032) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929871) (lf 7969741112153366380552) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187981) (lf 981868287690719256) (lf 1187981) (lf 1187981)) (node (lf 58826892337187) (lf 13690830902) (lf 58826892337187) (lf 58826892337187)) (node (lf 1974417) (lf 137998642249748) (lf 1974417) (lf 1974417)) (node (lf 141303956054201) (lf 101165002440724) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346069) (lf 837755296490635292) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959873587) (lf 136351925076026) (lf 3959873587) (lf 3959873587)) (node (lf 14564368537) (lf 1130522264732368932) (lf 14564368537) (lf 14564368537)) (node (lf 3244315) (lf 855774093852000292) (lf 3244315) (lf 3244315))) (node (node (lf 86322065875085) (lf 8855247897879028072492) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 1080980466318524500) (lf 106115691405487) (lf 106115691405487)) (node (lf 9445746397716005191840) (lf 134704671424600) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1008889885857349643) (lf 1071978764487606342) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 155659) (lf 981879282806915079) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 8855355984270085161004) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119008) (lf 1026943867457142880) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 130307497435301) (lf 1130525565414785092) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 1080989263955099748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 8265123228703135580212) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459299010) (lf 1103466580496564236) (lf 119860459299010) (lf 119860459299010)) (node (lf 17248952559) (lf 7969660049559096819724) (lf 17248952559) (lf 17248952559))) (node (node (lf 46732801122323) (lf 8486457120597125791768) (lf 46732801122323) (lf 46732801122323)) (node (lf 26391299309604) (lf 1080989262411497526) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 1130493676758532122) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018049) (lf 101165136936982) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394325) (lf 105563585773596) (lf 119307817394325) (lf 119307817394325)) (node (lf 1098979476296204436) (lf 12885770304) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675162) (lf 134701315325990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 93465468076074) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 112155286749191) (lf 1597603) (lf 1597603)) (node (lf 35736342732825) (lf 123156845821996) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 126459138850916) (lf 55531042086981) (lf 55531042086981)) (node (lf 135255904018658) (lf 1130534361910591562) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 139271) (lf 16643981319) (lf 139271) (lf 139271)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (node (lf 121509793800333) (lf 134699570216972) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 855785093665898508) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657349) (lf 8855473066865280729112) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (node (lf 135254830153938) (lf 1130493677161185312) (lf 135254830153938) (lf 135254830153938)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 9150611993433217990732) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 134701583761450) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260743) (lf 118753161953328) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 954868679756480523) (lf 13221568645) (lf 13221568645)) (node (lf 123705863938201) (lf 918833285130797108) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543813) (lf 1103458883646619656) (lf 15369543813) (lf 15369543813)) (node (lf 60480320978986) (lf 828743704423596040) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695903) (lf 8855211858086892765208) (lf 1695903) (lf 1695903)) (node (lf 11208532105) (lf 12482723894) (lf 11208532105) (lf 11208532105)) (node (lf 15101190349) (lf 137998641790996) (lf 15101190349) (lf 15101190349)) (node (lf 7986798647) (lf 7969714097152671875092) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 1008908578226700346) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777877) (lf 1130534359092019232) (lf 1777877) (lf 1777877)) (node (lf 3326223) (lf 972865487422292000) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 1116978477548781596) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 8855446078252865290324) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332622901280) (lf 138003608223792) (lf 53332622901280) (lf 53332622901280)) (node (lf 3309935) (lf 130854232637544) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 1117009264881107028) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422871587) (lf 7822338320538517733428) (lf 3422871587) (lf 3422871587)) (node (lf 58829040083011) (lf 138001058430984) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503521126143398363182) (lf 972878683709308936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 83569997692952) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 116555346772022) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 882786897804951572) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143619751945) (lf 1026906483658768412) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 8855392024062220468288) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 1103512761596231716) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 8191327236412815376420) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 954857684640120876) (lf 121506840682645) (lf 121506840682645)) (node (lf 105565935583390) (lf 131955623329876) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 134706147819630) (lf 7181492323) (lf 7181492323)) (lf 1116976279532273688)))) (node (node (node (node (lf 548883) (lf 98965106638900) (lf 548883) (lf 548883)) (node (lf 10805829783) (lf 8486457131592242069548) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 134703730999366) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 9150566944242804670516) (lf 12148056227) (lf 12148056227)) (node (lf 5167988804) (lf 1103472078054785036) (lf 5167988804) (lf 5167988804)) (node (lf 974899) (lf 675616914617319436) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 981868288764755992) (lf 29139004465157) (lf 29139004465157)) (node (lf 95119232770189) (lf 1080990361923141686) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 137999044444186) (lf 117112149942421) (lf 117112149942421)) (node (lf 1157561459784024256) (lf 82470351978518) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119309428072601) (lf 112160655638556) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638307581975) (lf 8412670172889455689804) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 134701583302698) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 101166479114282) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 116553870131211) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 9150611975841031946284) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 131956697071716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255904018598) (lf 134705073422430) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 385055) (lf 8043483061248158040088) (lf 385055) (lf 385055)) (node (lf 1368103) (lf 1116991671688314932) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 134699570495500) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 101164465848332) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235077) (lf 1116976278525526040) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 8265096210403906191418) (lf 4228243495) (lf 4228243495)) (node (lf 135254830153878) (lf 137999447097376) (lf 135254830153878) (lf 135254830153878)) (node (lf 3326217) (lf 855785095008075808) (lf 3326217) (lf 3326217))) (node (node (lf 120407194837147) (lf 9150593952646429409308) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 9150621000632472748108) (lf 1531963) (lf 1531963)) (node (lf 1576312102422429726) (lf 16443179056) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3260747) (lf 909831590682116158) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 1035926877187260468) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1130485978969063432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177933) (lf 828744803935240200) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 8043591147639215128600) (lf 1140957193) (lf 1140957193)) (node (lf 12349391012) (lf 1080969471201902646) (lf 12349391012) (lf 12349391012)) (node (lf 1843405) (lf 1130507970007253012) (lf 1843405) (lf 1843405)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 7822230220953321111580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494649641645491191824) (lf 125356808634426) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950553) (lf 134701180649508) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 7969759141945038684196) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 136349911810076) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1026937270387376212) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 138004682096688) (lf 15101321433) (lf 15101321433)) (node (lf 702645113813434392) (lf 8781623061066245931070) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 10268778629) (lf 14227767307) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 918833287144243252) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 134699301781512) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235950) (lf 5534689831825006821388) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1812127763) (lf 8855274908481676066840) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 1026940568519524406) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 137998776008726) (lf 1745107) (lf 1745107)) (node (lf 2105595) (lf 1071938082557460500) (lf 2105595) (lf 2105595))) (node (node (lf 396334361072533512) (lf 10469425180) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1482805) (lf 119859653066816) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 137999849750566) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 882806693175001126) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084564) (lf 94565113970732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581121) (lf 123159932829786) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 134702925660222) (lf 15369789603) (lf 15369789603)) (lf 810733703893778460)))) (node (node (node (node (lf 1204357) (lf 1026919680147488820) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1117015860944126048) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 16442523718) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 15435874315) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436579) (lf 1008905279691817012) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980293) (lf 1130496974353940492) (lf 13758980293) (lf 13758980293)) (node (lf 64877763379250) (lf 7010483400919983849484) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 83418980732527781374738436) (lf 1008889886529028120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129753983303844) (lf 136347495776310) (lf 129753983303844) (lf 129753983303844)) (node (lf 9003002018649834406036) (lf 1130511268944838682) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 1071939182069088278) (lf 3219847) (lf 3219847))) (node (node (lf 7969822186296669536392) (lf 954848890023739420) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 531458844581576726) (lf 116561923440716) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 909820588183830570) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 126452897726518) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919820304) (lf 126455380754476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 15435907174) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 5460866824533992112136) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 9150287705672744402968) (lf 1187975) (lf 1187975)) (node (lf 10847144912192639614982) (lf 136351522422836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 1130488178797658132) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1071933684510670860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 8855392020763685584954) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 1103489671583268896) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 972878685319921696) (lf 3260685) (lf 3260685))) (node (node (lf 102815008776339) (lf 8855464061865049227292) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293674) (lf 131955086458956) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321423) (lf 134703328297008) (lf 15101321423) (lf 15101321423)) (node (lf 3277151) (lf 1071961177267748926) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1008922871206674439) (lf 188423) (lf 188423)) (node (lf 8265006124671624773784) (lf 7084387492795500675124) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468229558850871302) (lf 1103472077786349576) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906480301) (lf 7969714090555602108424) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 9150395792063801491480) (lf 3288473609) (lf 3288473609)) (node (lf 12349374600) (lf 1035940071326974006) (lf 12349374600) (lf 12349374600)) (node (lf 15101173905) (lf 1130514567077117972) (lf 15101173905) (lf 15101173905)) (node (lf 8121139288) (lf 765693303735009300) (lf 8121139288) (lf 8121139288))) (node (node (lf 711652314142883974) (lf 810733701947621404) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691421747) (lf 1116994970223198266) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 1103489671851704356) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 15944663597068) (lf 8043591158634331406380) (lf 15944663597068) (lf 15944663597068)) (node (lf 96111964126363120197550110) (lf 1035944469642133588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 16443179078) (lf 141302345490593) (lf 141302345490593)) (node (lf 864774695634010123) (lf 999910174259494982) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 106507) (lf 1026943867054456843) (lf 106507) (lf 106507)) (node (lf 15235080355) (lf 8043735278220454035508) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 1103503963624030216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 6124985642184786214924) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 8855301930079440338968) (lf 14161191059) (lf 14161191059)) (node (lf 102266259734699) (lf 1026943867054456886) (lf 102266259734699) (lf 102266259734699)) (node (lf 1794259) (lf 137998776188950) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 119307280507029) (lf 8412553052910864777244) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557064724) (lf 9150593972437638709312) (lf 3557064724) (lf 3557064724)) (node (lf 122610379350219) (lf 1130507971215212582) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 999900283486847014) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 7084387488397454164012) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 8855473103149164445786) (lf 4362584096) (lf 4362584096)) (node (lf 1876069) (lf 1103503967247908926) (lf 1876069) (lf 1876069)) (lf 954848891969896476))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 286725) (lf 286725)) (node (lf 2080595991) (lf 102266124582956) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 131956025983066) (lf 141300197744801) (lf 141300197744801)) (node (lf 55531914428452) (lf 134703328313412) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42333143932933) (lf 15033171979) (lf 42333143932933) (lf 42333143932933)) (node (lf 29140078338083) (lf 8855392017465150701620) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 1103463281961631756) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584202800) (lf 7231790286609372577804) (lf 7584202800) (lf 7584202800))) (node (node (lf 7748434236364146507923) (lf 8043735262827291246616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131661) (lf 15033172022) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1130534358420930582) (lf 1744981) (lf 1744981)) (node (lf 1153058959936815324) (lf 855785094336987158) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119309428007063) (lf 8412580074508629049372) (lf 119309428007063) (lf 119309428007063)) (node (lf 1098979476296319124) (lf 8855473088855513284672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 1103500667102363686) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 909818391173873702) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 1116991671687872523) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 8412724198492798189612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1017928978064244931) (lf 1035953265735155812) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 1130525565817438282) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453732493) (lf 868363) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15369412773) (lf 1026919678201331764) (lf 15369412773) (lf 15369412773)) (node (lf 13758931085) (lf 1130507969470382092) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 765688909446594572) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626131) (lf 8855464059666025971736) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 7527136375461634375738) (lf 3288719403) (lf 3288719403)) (node (lf 16577716441) (lf 134700510019610) (lf 16577716441) (lf 16577716441)) (node (lf 3318163) (lf 909811792090808346) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 1103500667370799146) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 118759604551728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 1116994971229945914) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 131952938975276) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931077) (lf 16107044970) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801067) (lf 828739306377019400) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433735) (lf 8043555118842196099096) (lf 1433735) (lf 1433735)) (node (lf 15503581351) (lf 102261695397942) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 1130494775867523092) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 7010456383720266088468) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 7822194192156302082076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176664260774) (lf 119859250413626) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549304248486494232) (lf 1130525562998865952) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3244303) (lf 87967910117408) (lf 3244303) (lf 3244303))) (node (node (lf 981886983952629915) (lf 9150620974244193681436) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911211163) (lf 8412724220483030745172) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 134704670638128) (lf 1843297) (lf 1843297)) (node (lf 3309929) (lf 1071967774337515594) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1368199) (lf 116557293109332) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 1777801) (lf 134699301601288) (lf 1777801) (lf 1777801)) (node (lf 62129856929839) (lf 765686706665242632) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1008889885857595416) (lf 10805715081) (lf 10805715081)) (node (lf 58827831877675) (lf 1008922871206674486) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079569) (lf 1103512760522489876) (lf 16175079569) (lf 16175079569)) (node (lf 1153058410315284696) (lf 972878684514615316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 18143619768329) (lf 864776894657511452) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 9150503900445091135552) (lf 3959840787) (lf 3959840787)) (node (lf 136903762026649) (lf 1130525563267301412) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277083) (lf 7969849213937586257956) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230805) (lf 9150395803058917769260) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405471) (lf 1117009263874359380) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 134705074077790) (lf 1859683) (lf 1859683)) (node (lf 1026904286984699928) (lf 1071967769371410506) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 286731) (lf 1008900883591462956) (lf 286731) (lf 286731)) (node (lf 6375596055) (lf 9150503889449974857772) (lf 6375596055) (lf 6375596055)) (node (lf 140750441922720) (lf 8855464099248444571744) (lf 140750441922720) (lf 140750441922720)) (node (lf 1099008066820260036) (lf 134703328591940) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017446539126980612) (lf 1117018060974129252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 8412697181293080428596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516738) (lf 1130488178260787212) (lf 119860593516738) (lf 119860593516738)) (node (lf 140753663541484) (lf 8191020978444014092300) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004497941) (lf 8855392002071987912728) (lf 29139004497941) (lf 29139004497941)) (node (lf 26391299309580) (lf 1117018059967332406) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 1130494776270176282) (lf 48384216547348) (lf 48384216547348)) (node (lf 17248952545) (lf 909809593067552790) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094446217) (lf 8412634117704157593628) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 131954281152576) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 137999850209318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178801) (lf 855785095679164458) (lf 3178801) (lf 3178801)))) (node (node (node (lf 873787397950718084) (lf 112155286749195) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528777241) (lf 8486529189186280128556) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150469) (lf 1117018059967381604) (lf 55530505150469) (lf 55530505150469)) (node (lf 1108016365720846502) (lf 134704670769240) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 16644104312) (lf 253969) (lf 253969)) (node (lf 125905692565637) (lf 8855473082258443518004) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854107422429315212) (lf 137998105100300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023603) (lf 101164465569804) (lf 2023603) (lf 2023603))) (node (node (lf 99516339658901) (lf 9150620972045170425880) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 9150503897146556252218) (lf 3154468903) (lf 3154468903)) (node (lf 122060287918230) (lf 1130494776672829472) (lf 122060287918230) (lf 122060287918230)) (node (lf 3227913) (lf 7969741125347505913888) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136902151184537) (lf 125358016593996) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034719) (lf 138000118644778) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293511) (lf 130849266253872) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 1080969471201902599) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 981883680853508148) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320782378) (lf 7969660047360073564168) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695919) (lf 9150359763266782461976) (lf 1695919) (lf 1695919)) (node (lf 12416508041) (lf 954868679756480566) (lf 12416508041) (lf 12416508041)) (node (lf 1843407) (lf 134702523645972) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 720657311219318804) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 94568469331996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 8855446063959214129210) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711885013) (lf 1130494776941264932) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1071944679627227168) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 10469851164) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 9150593983432754987092) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510329888) (lf 16442523696) (lf 6510329888) (lf 6510329888)) (node (lf 3252619) (lf 7969876249829001691198) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188959098322862084) (lf 1117009263874179083) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6644097059) (lf 8265060178308352278580) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1103486371437723656) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 101164197412872) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 1080947480969265176) (lf 1543675923) (lf 1543675923)) (node (lf 90068884478223274941366282) (lf 1080980466318344246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 1130493676490096662) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410180837560) (lf 8781532965983954173972) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 48930482233365) (lf 1035913683047727132) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550824099) (lf 9150539929242110165056) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1130534359360454692) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 981879282806997036) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299262110) (lf 136353669906516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 138004682702958) (lf 7181459523) (lf 7181459523)) (lf 1116976278524854283)))) (node (node (node (node (lf 548899) (lf 864790088797028363) (lf 548899) (lf 548899)) (node (lf 12819112095) (lf 954857686116761644) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8855473106447699329120) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 138002265882694) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 112710479126669) (lf 1080990363466727526) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 119858847760436) (lf 15369281699) (lf 15369281699)) (node (lf 5167988748) (lf 1130493675819008012) (lf 5167988748) (lf 5167988748)) (node (lf 811091) (lf 828747003226963980) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 119856968712216) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739125901) (lf 1117019159478976566) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 134702523695130) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 1071939182068809750) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 8043735265026314502172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 65425170161703) (lf 954875278302806092) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853205) (lf 138000118186026) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 7231979454286396899370) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 123154362794038) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 125355869110316) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931139) (lf 136354743648356) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365720846502) (lf 138003608305758) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647199) (lf 8412417942723020161048) (lf 647199) (lf 647199)) (node (lf 56628540203047) (lf 12080463924) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 137998105378828) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 855760899712466956) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 10201415704) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 8412670162993851039802) (lf 7449468967) (lf 7449468967)) (node (lf 135254830104726) (lf 134702523744288) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178765) (lf 882806692772347936) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115755) (lf 126457528238156) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321435) (lf 16845832240) (lf 15101321435) (lf 15101321435)) (node (lf 3178841) (lf 972881985465417790) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 112157300195339) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454617) (lf 98963160481844) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468216364241534982) (lf 1130488177992351752) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16175177901) (lf 7969669054559328321544) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 8412526029114077249560) (lf 2214731789) (lf 2214731789)) (node (lf 11141415048) (lf 12885426230) (lf 11141415048) (lf 11141415048)) (node (lf 1974477) (lf 1103489670777962516) (lf 1974477) (lf 1974477)) (node (lf 66528440295513) (lf 738671709728833556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10268893331) (lf 8043591149838238384156) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678096) (lf 1035930175990972474) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101272217) (lf 137999715532836) (lf 15101272217) (lf 15101272217)) (node (lf 3162391) (lf 765702103586127908) (lf 3162391) (lf 3162391))) (node (node (lf 144131132739452940) (lf 810742494550982700) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 35738356244527) (lf 8855464092651374805076) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025179297) (lf 134702926594110) (lf 123710025179297) (lf 123710025179297)) (node (lf 774702701744422923) (lf 1071961172301643838) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 1122437) (lf 1117012562409111563) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 137997836664840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 5682263784414951669772) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 9150422813661565763608) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 1035947767908483126) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 138001058545686) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 828750302432985110) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 7527109337371195686940) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557179428) (lf 8412724209487914467392) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083914) (lf 134702523793446) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309861) (lf 101166210400294) (lf 3309861) (lf 3309861))) (node (node (lf 990879889489084556) (lf 1080958476085542956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356162593) (lf 8486529214475047567450) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 138001460543550) (lf 15504007363) (lf 15504007363)) (lf 810733698323546123)))) (node (node (node (node (lf 1335429) (lf 1035926879402246196) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8412697176895033917484) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 15033253984) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 16845176902) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 131950455947370) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148121765) (lf 8855446060660679245876) (lf 12148121765) (lf 12148121765)) (node (lf 13758980237) (lf 134699570036748) (lf 13758980237) (lf 13758980237)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 8855446045267516456984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 129753983303820) (lf 868406) (lf 129753983303820) (lf 129753983303820)) (node (lf 9002984002601856041108) (lf 137999044624410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 828750302701420570) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576584) (lf 8855392004271011168284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 531454995955236886) (lf 8412724216084984234060) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 972870983906541610) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 136348502523958) (lf 4630618117) (lf 4630618117)) (node (lf 87046201075363972919787536) (lf 1080958476085968940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 9150666050922397696102) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 6051162634893771505672) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (node (lf 10847144912193109417990) (lf 864793387331960886) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695947) (lf 1130491477332590612) (lf 1695947) (lf 1695947)) (node (lf 2040053) (lf 5903633724897170210836) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 6641602571436743295004) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452267) (lf 9150539925943575281722) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 1130511269347491872) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 101165808025632) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 9150611967044938924060) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293658) (lf 136353133035596) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321375) (lf 138001863180336) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 111063023042630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1008922873824018516) (lf 319495) (lf 319495)) (node (lf 8265006124671624773776) (lf 8264979113515059462196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106338197510) (lf 1130493675550572552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080994217999302828) (lf 6272631650169745866760) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288604689) (lf 98966247473176) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 112157300195382) (lf 1400875) (lf 1400875)) (node (lf 16174915729) (lf 1103503964429336596) (lf 16174915729) (lf 16174915729)) (node (lf 8121024600) (lf 828755799856988180) (lf 8121024600) (lf 8121024600))) (node (node (lf 1253401) (lf 8855247889082935050268) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 12483117114) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 137999715713060) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 101166076182564) (lf 3293463) (lf 3293463))) (node (node (lf 17594132365324) (lf 8264952087519248678956) (lf 17594132365324) (lf 17594132365324)) (node (lf 11732417495893935505438) (lf 8855473099850629562452) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101304993) (lf 16845832262) (lf 15101304993) (lf 15101304993)) (node (lf 918817895927611416) (lf 111057654333510) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 221195) (lf 1080987063388209163) (lf 221195) (lf 221195)) (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1130525561388253192) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 6272559594774731063308) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 9150449835259330035736) (lf 10403111059) (lf 10403111059)) (node (lf 102266125508770) (lf 1035951066443415606) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728707) (lf 1130514567211335702) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 747680006213517334) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929289) (lf 837755299711893532) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350171) (lf 1130511269750145062) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260711) (lf 101166210678822) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 8043618180232095678508) (lf 2214846491) (lf 2214846491)) (node (lf 35738289045536) (lf 126458467762266) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731139264549) (lf 1130525565012131902) (lf 57731139264549) (lf 57731139264549)) (lf 1008892087498440732))))))
set_option maxRecDepth 524288 in
private def p38108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434c016801f0dee0d04174831d034a1bd437986f107d6422c1f983f5014a028406681fd044a088410b8491039a123c20882cf0d1e43a41718cf519de33ac67f8d01060a19242b98a2085c7017487786491486192425b86f105c60c146868d671ad615cc3408c0085c734d468a8c6902ce036c17150e9a1d233ca877c333010237146b08d431c4e0c1406f84bd213943a66988d971a2236ac6d280df065a01fc07a84bd0ae6002a174c6f321dd069637b86f305d206948748341063a43be13c8300a1db186422f50e9834a0ba437b86f321d207f418e90eb867a0fca874cdd5034a364c17483030dee1bcc18e833d060200a48698d2b00fe43a487180df1a9a436c6f750e98de60cf41808025211612c484780d1044a38e2871c32900be1bcc873909c834b06940fe90e305d20c546d980811baa0c9c1128e39211e0884683805d042e353406f80bb0e861c643c7830306a21bcc873c3f507d5069637981a521530d041f941a5a1c60ba46ea90e7190a037418a8db31b2609ac02f90a9039a428469580512116028c193808106061bcc1f583f506a21e3c38c84a7093e1c5c3c28e131c5a0bb401c8417034a0062856c6f1213a423c85650cd83c64282854d0a9219a439c64250cda1860d046c980c71baa1bcc1f583f52199439e1688deea1cb1f443bc50e3a1be0ba2870c7d30ec5437e37b86f3063e0c8c19e90d6a1bb0c8c86bc273060143463e887a68f6b1d8c391c7d30e89002e0d687630ece1c7439187450f6a02ec005847685d30ba46f742e380ba020437990d101760b841718b5ea1a303d402e90d6a1431bcc37881c685d342bc6d982e900c6031c64290db1a9a42846ea42e9a1a2436c1748dd4a1b71bcc10b840307dd0ba68578db305d20c146b790d11a9a0b4464290a180b6037c85083270102430c1128221043a38e46838d2b211e059c07a90d98176435e3a390d58e3e1d6c0a850d3843a4202868c2e9215e36cc37980c101960d046c98dd5060a0c1c6b78cb900a202840e683eb07ea100c6a690cd05a23212866d0cd02be05b40b38ce91a0e433e07b815ca19b037c850805f04721dbc38f872f00e5432615c90c78eba1f2c3bf50c5829e01ac85bc7570fa21caa855c76d212b1f4c3a842e98de642dc17483ea901b119c29642e98de60fcc1fa90af1b661bc437990c513fe2884174880d2156020406080cf1baa42546a684031bdd43168578db321660fd485b90ab0de202048628e392186030406783250682364c6ea805f218d431604090b307ea431485b90ab0de60fcc84786f1019e0c941a090b11b263754695805f213a15cc06c90c91c59432e24f848aa193122c24f8cb8a18b42cc85e8e391a0e017485b90ab0de20fd486280c1019e0c9419e8dd51b660204863d09520263532862d0b721871bcc1f950c18ebe09ac15c90bf8e4e1e0285ec5ab21771acc3548536a17317ac32550b78d661aa411282210a6d42d63c080bb0e4e1d2a859c6f307d542c637986f1213d42be379833d05f942b68098e38a1574284854cd4d1bde429e37990a588060faa850c1fd0de61bc40ff82012141428e13582b8a143341c695909f81fe072a84ec351213702ec84cc78f212f1f443a150958de61bc406f83510f1e1e5438c87230e861dc405d908f1c7217142e3823d039a424c0e38d2aa12707340e781d119d232e4848c04f0141423e25c8e22a11b1bcc06280c707e5422e3799089817e421e06083f2a10b1be435986a10892146a841c2a72099420637986f103950fb635886a90c5d0fae1f680cb07d5110e36184430b46146a83fc6c30a9e1baa13ec27b04fa1af282ec5a720b941f635f85630dcd41ee12a8410a0f308bc2e6507789ca034283ac6bf0e121ba2839c6bf0e121b9a838c277005d41b635f84f50a9e41b22bcc4ed0af10ea609783a8a0df08d41fe506d827a14721d4c6bf06d20ea41c3506b8d8613d42a885a502621472834c23307f9419e0758410a0cb1afc37350638de60f341e7836f05f54186014802b0bf5025e2d3809704a207da82fc281067e0bea82ec24f012e07da82dc33b05f54166360860f0e0a146a82bc27504e60f4282ac3cd07a209cc829c33d05f5414637f859d04ba096c10b840aa09f0e0407d8140a09b1b141d08384a09705dc824c0f70281411e8238bb5a09218e431f8bb4a0932eec31d8bb2a08f2eb45d5863d174d1bbe38586ee8003001c0008329057641161a990438ef241063e8878e87a31bcc1e8503f817e030c2e2503d8186033412d503b8f5a40e63e5875ca06f0da41c2503584321712819c0c9005d09de13a82770d7940c6262848ea05f1b44373502d89920342815c6ab0d6e14c2814c70d0ddd409e073821502fe096a812c56f2026405a811c0f70285098e05e80c504bd097613180bf04b940862b486eea03f1afc377501d8196097a80dc6f316bd14d629a86ad0a5d40662f185df0e0d17662ec85d30e0d405e63c857318fd405636282a70c2d403e20e900ea02708642ed901189821712807c49d201b12fc243429d85620a74017500b8d9640262a086dca00f169c383500588de15da801c27905f140062cf87069fff11bc2bd4ffd899e138c0684ffb820a07127fcc6cb0db93fde27c84fb005d3fd636e8ff38d2a0dda7f8c6650cce02ea7f7c36507aa0ef27f6c27906760b227f5c34d0619) (ReplayFast.packedGroup 6 0x32628aec0ad034a456e313861f1c3d45668738356a2af343c30f8d28a2ab03948a9c05101414546040805f04d643a4177877b0fa61e1a8a7c2530821453602f90e8a26f1bcc89b8c38a08b361463c90e901ba41128a5c1ff03a244be05d808d225b1d0c3e88736a25303942538da980a602926c4c047014135963798b5a987f1bcc3788bfd16b2069c4e247278df2011c02481f8815b0b8c8a086a90d6218dc0d280ab065a1c9c86f90af015a32746b88da301b212ec6b28c6500f61be437b86f50d661aa4350846308ce1a3c6d786e71b52146c3408bdf125a14fc61f4d65806643ac03782bb0e56005c38c87a708b102b639390df05c61aa43588637034a02ac19680ad1aca36241838a3c9b13450464c8caf189e43a425d90ea9acb01ec6c4472785c61aa43588637044242c405581a51aca44a487e914b0e4e2fee25f912e8e4f0cb43788b570e4e037c06e8c5b18ae31e4812864917f52d5e25b84bb1c2d1c9e8a086f30de21c9c6c18d1f1c2e43a4324877d16ae2fec38f81a922851c9e8a690e90f0243ac3938c790f5e44b28a6c6f30de2343c6c2864908322d5c5fd845903521ca63d880bb0e521d32875c7790f021c64393872b0f5e43aa8a5c2e3225245040d280ab065a35c46d18c650976037470480cf225e369420c84590f4e1ebc38c87270e561e0403780070575452638f91438e8e02ea894c2212275440e05d87430e8e1c6438f872b0f5643ae881806e9acb0b8c35486b10c6e0694055807b225236246b24e318f9e1eaa708c33d1b35382611090c29acb01ec11080ab034a1bdc37a86f308c6119c3478d650d0243ac6d74d658d521bd435086e70df21acc28d86f70d62183c379892d18522f7c61f853f1b5238c4704833d05fa180418a8d649b13450435486b10c6e0cb437c86f70dea1acc350846308ce1a3c28d86e71c221a04496914317be30fc3c7853f0e3236243bc90e89c23450470f8e111b1e12ec20a9147a1d211648a2c7810f7e1eba8a1c6f318722d641738352a283017c0308d82a253038417186a90d6218dc0d280ab01be43ec89486f70dea1bc426090130d1e44bc6a58d430d02192461c51298442019437884c12026034419e8d30a2470aec890c265060143ee35986a9101911ee6a390a71bd102b606f80ad065a11ec8748d2f214e35e2874c26b057511ee06f80b3015a1e0439387af08ba35048538dde81570b8c0d28d75224243ec05580d32246088489d8d9721d2011c13582212162345419b91290ef61e0438e872708f61ebc6e6913f898243c402f912f1b8a44f66e191318c4e44b2894c33700be44a2874cc6901b634d485382da88f743c43c387b321d244bc6e286490ae60bbc23d830309220292897c6f12195448e87d912f18d2036c8918d34a25f0b8c0d29121225e44ec87d80d31b6e011c6ba8d970dee1ac435486a105a218bc6e88d570c220c7430f9131014944de1738b58a263129c24f8dbf1b8a18043248c26a25f33d487d80d3015644840d290f105c635d419b80cb019a087410b8d151a6a03d406d8c6922220b446e8861f225d444637a86f3222144be023805f0dee1bcc6ab826705761dec3c0871d0e4e1c6c3d7912f005a104c1808019063a011405284a71b7d44be378848f1b8a370c896c41908bd43ee0d290f105c635d419b805f0de643ec06581fd043a345403f80bb0e8e1c7c3be8dd10c3e0aec132826b0602365a87dd12105c635d40d291372276365c89690fb226144b6135833700be44a48588d1521e20cdc02f86f10efa1c7c3a380bb225a082c8978d34a2771bcc87551398c4e116289bc6f300fe020468a8d9721020cf489ac029060144c6878833700be1bcc05d87470e3e1df41f9833d1b2e09ac894512b867a0c02891c6f322460faa87dd12d21f644968668d34a243069487882e31aea0cdc02f86f30de2437c65090af00fa365c1f591252256448405d83f3019e44b469a913119ea43ec10790a11b9a44ce12985c4a2631bc48588d15041644be8098dcca25b07fc1008d15216233d2895c26b066e017c3a3871f0efa44a615d91278c3e3742892c6f307d6328406b8d352247100c6db512180fa07f410b80bb01ae34d2878c4bb1b8543a625e84bf1b8a370c32484190ae611f2171c6f306820b8c0fe83f285c7069487482e306821bcc878911d842e0fca878c6f50de64444199808106821bcc16582cf07d60fcc1fa822504424474890911f1926322c64b90f1189d448669a8d5718d243c467a511f81020c1c06c9100a23b12f488dc4bb1c3543a617190df215e0d040d286f321d20fca88cc0ed01ea434c688511780d600140a75109a21202ea88ac08b06a21ce4889c7d30f21442e25f80d085c70b8c16586f50de6442c10b911188220faa887c7cf0eb544363ad87cf0e8d442e1a090c2a2131d2c1aa91078e4e1e5a882d1051a4a083c6755105840e082c680510380121162880c32d213a017487fc06119f943f603f80811a2143ee68a820719e943e6688820719e543d687a8d58a1ef07ac84850f5860a366a879c7d10ead43c602e803701b6059c877c06b212f02ec84b872a85c70d0417180670d621aa431682c8a1d3085c10e8221044a07f46cb8d1119e636ac698832d00fe017425e80df01761d0c38c878f065a1bcc1f583f506ae30063408dae94431f2c3b342e38052)) (q (ReplayFast.packedGroup 6 0x34828c0cd190742295a8bfc345015545f61a290c2a2f708748bcc6f301560d141f950f781c643da8bbc7510fa61cb28bac35f077d45be68886491a41405e80b8c56a2d31bc4809435986b242ba8b0c6b10d5244da8afc4c301a1447619383291ae1436e26485c4a15f02ac1a286f50de642cc704d11d08210d6685786f301560d1486d8e09218603340fe821d044a19f433c90fd0cfe457c1678bb307d60fd41ac87930f9e1cbc8b48cf318aa33b4680832700b6458484d5169976601748b48d311a8e350419384b9213545a602e916b064e426c8b0916918fd45ae02e8c6522d3059c0395161897212d463b90f91c2d457e35886a90c65456e25c8d82a1a703e48695091817e42428acd15922b632240e78c8ea2b707540e88cbca2b332fc68581d31925330e661816119dd451e35886a92186033489bc6330cf944ce032822102b91c8e05d87230f0d44463e887849acb35948b58c9ca20b175429950f9a14a33f4019816700d5439e378848b214a1244019808ca14f1f3c3be504599e633246328e1f82c6053a6c7c0dd01b2313a6b2c30b060e354a61fc76f16b31f3c397471f80be45a238ec16704711c6625d8d828727017461f40ad81da03d438f40ab8de60fac38c82e30e3a36140d280ab015a359470f8d710102360c25d86a90d6218dc8b08cf107261bdc37a86f307ea100c697820122021a3c6c782e70d0218745ac4d659b0612ec67886f322220fac10b916707ea033c19e91591ae2447c8af4719815a0694055832d0de61bc402f871922220fac8b380cf067a3594247802b0826434c8228cfd19e612ec3139146a08b0fd46cd8ddf1a3212ec103911f17f632926b2c7190e3a378a38cc05f07261c7405681a501560cb417186f70dea1ac435490a70e320b44347862f1aca33fc63c8e2b0d02187c49681671a86436c19e8da5226e41126b2d15b1aca28f45fd90de9ad70d7c1bb4d65a2b6387c62086811aca0b9c6d7471987261c7405582e3034a1bdc37a86b10d521a3c31787191ac235ac70f86810c3e0c746a9913714791c6635886a10dee184416b87191c3e0c7487386810cc636bc1828a3ca1cf291c182830b1b4632746d7862701c2011c61480a50c0212846cf4e1f8de61bc470f471984ce017c19686f722c638ac87382bb147a1a043bc831d0e320cf43c7916706a6037c6a150e786060c148578da4a1c703ac2f082609873037406c8bfb189d1c7e8698d0e87271bcc1f5871d015a1bcc37883930e3e33fc70f8cf28e3f0e4c38e80ad01560b8c0d286f30de21c7c61c8d711c3f0cf4180802d091e384606683f29873387c7088c389c3f1bc402e832d080630e4067833d091e368c698802b082612ec31380df0402434c22f87ab21fa452261cc6f30d661aa41f982250a6d1c7e3798da51b0a0cf417e830122ce0c0c0148d4321a6037c1008d2107e601fc11290e3097a389a1c9c71d0726378c05683932222459c06783f5034a02ac378848f0056434c3788bfb2026441438f90a51c3612f488f471f8976447c6524393810202b405582e3034a1bdc37a86b10d52100c347862f187245bc899871f0402037c1c984bb1c3d4296378848b093e32ba61ccd8f0d02360c30e8c389767037c06e8c5a8e3b02ac17181a5214a1c745d9864921ce037c85984030e3d439e0d28bb30c9245d438e90a5096e020c055832d05c60e4c0fe8201040e439c183871f08061bdc37a86b10d521a3c3178b8d069a30e430f8cb7219a34a2873c26b0de60bbc3c287190f1e439c1a850a78de60eac1f5471f8dee1bd435886a90d1e18bc8998d4a8727017c19686f321c602ec18287470e3e1df4851839307d62ff61d08377156d2ece8ba871d214a017c0d284b7010602ac1968bb3215e2ff48538d31040202ec3a3871f0efa43e463282d11b5e354c30f8267057543e602f820101761d1c38f877d0e861c64395816700d6001c6d7861f0575429e853871c987f02ec3a3871f0eb605525fed0af01a6037c06e80d91a62319464e82170806064c02380a509aa09825d9d1750e3a429402f81a5096e020c05680ab065a1bdc18190df17660c741688daf18ca1a0406e909b03fa080487c90cd1a612ece86f830322ea42940d284b7010602ac17186f70dea1bcc37886b10d520cf418091670052434c8bb90e301be342c347862f1a961a0430f8bfd187e30e4237809f176545de10082071a1545d685281a5096e020c05680ab05c61bcc8ba8cf3067a0bf41809167060600a467690d301be33ac0ff90e2a2eb19248b751738f0e45c68898352a2df1bdc37a86b10d521a3c3178d0522671a0430f8c388e3b02b467b911122ce033c10b86f307d61c74103820f0de234648998de88e3b02b48889167067a1bcc35483eb07ea085c84590a5034a12dc04180ab065a1bc43598d9b223e32948668d1901ea404c6f485730e3a0374636916d88ce14c238ec05f21c602ec18183050e8a356438e80510ec602840e681aca2d70c1464b50a585c642946bc5169806a01aa8acc6f1040e083c6878d8b226744cc85050a585c61bcc8ac90a51a5d45660d282e3015602b4678805d096e020c19686f301be080405d87430e321e3c6c7868122b1459e379911ca2c736148aec6271c2d02b6056915d22c545963e98738a137426c1a9516385c606946c1861d1b1d458606c915f97f6) (q (ReplayFast.packedGroup 6 0x2ec8f78d4f23e300dc03551ef81b602fc02d806b006200cc64c80a11aea0c5488e51ed819a032c35886a90e3244dc6c951eb82ce036c19490c4a3d3186433e51e78cfa37521ebc3d723ab016c0b381fd23aa2fdc3ab87d10e56059c06d81fd0196016c862806b06520cbc01b91b6a3ab059c06d91cd03fa43141948d1487af1be411491cd03ee07340b380db03fa033402d86f11a1e01fc07a8bf70eae1d743ad87d10f961f3c39587490eca06ac0d683d71b0a122c25091d51afd0f5e03f81fd0ae6362c1128d7d23120f5c23980baa3cb385c8f1c4d70915478602d90eea3bf0cc41938dbaa3bb324c8c08cbea3b712cc70d51d9806600d464c9181198d475e02d91d5807201b28e9c3391b6547468d0867f1b46370c6a08df7066203748e7c3f706ad473610f91cba16242ea6a9d1a11b360b2c6a950ed819a032c06286f11bf2123c8768df6a393104c22b4def9ade0b2c6f750ed805a104c87682c8a243032c37990a30572448467951c781961bcc85182b9222f448469850c580b6445c3df87810572004c00390c4a22f016c399875f222d471625e908ea3871bc457d51c181760f843a487cb0f3546fe858821319da087467c83f7043e34048de81fd0de64274181836719e60b9c59651bd897233f28ddcdbb072a33d28dcd10f0ec91e363a582ed0f7e1e328dbc6f31aae435c6cb51b59a560eec6d951b3891e37128d8c0f722651ec63cf87b0a25b44b405d51af8e8a02ea3dac3bb01761ed40d551ad9b2e0eec6dd51ab88760a728d4cc3f0471469e02d80d5011601b48d2cb590e752fde07a814e974f2fdc2378ba6a34702041765151a2a202ea8d0c6f32335467e02d80db040208e40a7910f0edd467629c85e4a33709e419d8300a3331efc3925195803a011c0fd81c8a2a31f2c3a450af8cc218da820c4ed0a7e143a3c2c74b01751d4668d90b119f10ba61af837882371bc4379811b215e410485887511b7633e402e87851a76037c10091510196033410f8dff232a367418082e9005a35f424783291bf2020c25a909b0cfe19e48c9d1931c09465606f8081064e465470286790cfe426c8cbc4b91bed465625e9194a2a342c43a88cf90f0a34ec100805d1b761be437886f30396071c0148023005603e40fd91991b3a45448cb8e05232a12c425b848f1bf14656193808101be46528cbc6a90d6645c42648536a2e3039406851519b763674193808101be1bc4067848f1bf2465c1a18d7d22a209ac30c82ef0ce61e1c33f9170a32f36ec6ce83270102037c8cb8e04a33342c467c820101be017437886f306ce0c0404f80cf064a0cfc2458e051bf2020c8cbc4b7232b426c8c9c6811c051e163a890b119f201746dd86f10de6084c0e581c7219a00a401580f9039a329c66a807d01b200ec04587390e6e1f4c3e887450f0a464c18080cf064a0cfc2478e051bf212dc05d9013041e37fa8c9cca700fa36ec6ce832705de09ac1348d7d1ab646461658dd8a31f36ec37886f50de60fd420782130396071c866802901f207346538cd500fa036401d808b0e721f4c3c88351064a0c9c8c6c3011b391d4637a86f72312290c8a3840b081e0e8410990cd0646406c55b835f0ea141068578d1b208246261fa90f92035410608d90af1a36290c68a832b0dea1bdc8a3840b231a344487e9189063a343c168826b18ae0bbc06e878520820d428c6c6f5215e346c8a3840b07420b7c80d8ab723170d7c1e151478de6451a8c4c6f714860c741658d18a30f017c37990a3057244846885147a1f22caa857c11b22f6345485780ab22fe451a8c2c0cd22c142be1ac917f0dee0ba485782cb063943e658f83d51719046e08d901a991f094c2074bfd9bb20b2c6ad83051b7522968528df886cf1bcc1b3444f84e60bfa206c21d07e50d9e17f82fd0052032c840411b82360d9c1e18365163d0d9e1b38b1e876f00e4037436786ce0f4c18186a10d621bd437b83d5114a2e341db8d1905960e841d58d0f1a2a103c55b8937072a0c1c6758c8f042a0574071805121ee00a40528cbd0566044c307844f17d10ede35086b50d621bdc686904d156e0a343088c3086cf0edc1e986f5163e0f545c68367081a2ff4109840e97fb0eac49b86b5209a2adc85886a10de21ac437b86f3039603e45fe861118620a346618d2c97fb0b7c8668d6519420c246ab440d8dea103410990cd194a0c246ac43678de21a8435a86a90dea1bcc1428751081a084c37481cb038e312407c824b04a60e1c49b8c1f06ce2ada3a8c28517f90d9e2a08ff485c318ec36d411b877e0f041b3836506be0b843a8811b22f6315c68c82d11a2a0c14686411b8606346c63890b119f2461465380e11b1246040f18cd51a7605848588cf901c236240f18d3b0402460466a805d029e1d5c3ae87d10f961d3c3bf811b214601046be82cd1ab51d4637886f321f2346c8588cf9230e34ec10981cb219a03e46538cd501aa058c3a85187a16233e406d81670ea142c610d90b08ea3460c02d830300d61cb43e987510236329c8c2c3071b75046e37886f32302335408d81cd038e072405f801d0141460637886f32301460e37886f3006600d46538cd5230303e40f281c8a1f3016c04086f322fe45ec8c083ef019a07f41108225042e33ac6928d0b01b6059c0a787570eba1f443e5872b0e9202ec25c84b521f2) (ReplayFast.packedGroup 6 0xfdc8a9511f8f56116288bc0bb217b1d0c3e8872b00dd42d62b985b4a0871bc46d2857317fd3fc606680cb00b61bc4379848f005a104c1808d712272368a6bfc4bd07f207f402d807f01761d243e5879b0e8e1f3c3be87ab0e861f4439b80ad042a088406686f11fe2122c2478491082610745fd90431afe42d465781d121cd35fe03f8d7f193200e40e8808ca16b016c856c62721d1410e02d8d2f227235027f8c1fd0de23fc46868df89fe31bc437983bb168e0f8c5af85730ae2191c6c28397071f0e3c34e43f9815a08541f0c0db01ba34d2056c191015a47340fe805b19d633c4680807f07c246f47f88d07066e0fe48214ff1815a473467581911a0203340658cf1237a0f8403f81fd00b619f430c8ff121220ca467a5091a16a0aea821c2bb0f021efc3a580bb1fe3037467a4d0d8ae632f63248c04832302b4111822519f20864676819107ee33d20c8c0ad044633c41f0822519f20cd406680cb00b6064415d86190cfa341c1fcc62719f90f8606586f304ca09ac1808cf28323016c0568223044a33e48e68ceb19e2086467680db032201fc19a81fd019a032c37a87810ef21efc3e8874b0f1e46ec2078357228e19fc7f886791a0d064619a81fd01961bcc89087790efa1f443e7878f0f320f741dd8cf305fa0c0c1a88cf4815b06441fc8cbd015a0f82670c1fd19c10f861ca83e101ea0cd40fe805b217a099c8cf466989763502056c0ad03220fe465e839507c20cd402d80dd208619a48488d0d1c7142461ca909107c1343603f83350de634346d583bb159934360fe80cd01961bc4379830105fa00b4181848f213a12dc713466980b60cd41ca80dd20860f8403f91cd03fa032c6868669215a12f48e050ad8de642b48da830305f9410e06680cb0cfa19e430c867f20860afa1f0c335239a07f406591870efa1f3c3cc83e0a17b032c33483bb236d32f68e691171a3602b469d8191029a032c8e18cbd07f242f488f91f11c0a47d606680cb22c147c68e68d1b00fe46340a681fd097a46ec8a9c33700b6037405d87430e8e1f443e7878f0efa0d5c15d86631719447e8e68d1b00fe46340fe80bf0196016c37982432376037419491671c0a12f484e830305fa367488f8305194e454c6ad516786520334065867d0cf2186433f82bb2087410c1ab5117819602b41fc819122ce445c1948d34a22f0334065805b0de634d406e8bf71a9a19f433c86190cfe0d5c3c987cf0efa0aec8749116a3db0c046984bf78cc202aa1fcc0ad239a032c5fb91c307f2346c8b38d0aa38708641128d3a87f3032c0a680ad17ee32f41fa8191216642f41fc832923750fe68c6805b23860aec3c087bf0f5e47b46fc84b507f147b606686f1091e37dc20984b908bd470e06680cb0c3219f4702861f1c050fe603f81fd00b61d2c05d80dd07f142f68c680f503fa016c85e919f99c20ae285ec3291b7533863c087bf0ebe055265ecdff22ce351a5fbc191015a05348e681fd01961bdc37983d3066a0e548e18bf7197a42441138dcd01ba43140b18ce1159a0eec0d38dab12ea0c0417e81eb04e60c8a848c395066a0864686c0f503fa016c0aa875d0f961dfc8e34cbd9a4a08646854bf7829a42f2334c6f315990f6e37886f323860f545a343d78de22dd20c8c0ad1a5e08640a690ba815b0f6c1eb8191015a47d20c8c16701b6016c0c8876f0f9e1cbc3ad806b02ce07f402d800502a106460b380db03fa016c11c81cd03221d5c3ae87d10f961cac3c787490efe01ac0188003000e00cc01c8bf703fa033405f80cb06520d441ab80bb05760c0c33f8669014219e465c4bf7817e32848fc8dbe832307f406d81670472073411f90910dea1bcc1f58229082208948e6805b17ee343469285c91a46054407680ef197a01541c1819102814246379816701b64734065805b0e7a1cac39787d10f9e1d5c3c98bf71a2a0ca41a88303060a0bf46884bf783fa03d40a8473d80b647c21edc1fd07b61cf48f58dbb03fa0f6c39e816701b60cd4862473d87b647341eb816701b607f402d8d0f1afa03d45fb873d233e1d6c64c81cd039e1f3c6638799212247dc6b8833114bb0eec1ee43db845247341eb816701b647b46878d7d07221cf464c83db039a073c663909123ee47346878d7d1ae20eec6638d790dea1bdc379840f063a0e0c1bc8a5ca3ef0c0c02d83151aea353c195803706a201ac8f7cb590f250f6e8e68d0f07ae059c06d81fd0196016c379823923de1dc41ed83bb0f9635c43ca82fd06060d446ba473da39a343c03f83d702ce036c0fe80cb00b61bcc0e8823923de1dc41dd87cb1ae21cf417e83030066022a8f7c0f500fe47ba8f6d1cd02ce036c0fe805b072a346c07a91ed21ab073486a8238a3db0e548fd43d787ea0f5c8fb91eca3f7473468d80f502ce036c0fe805b23f601b48fec72b0fa21d5c0a851fb817e00c40198039194e47e46f9518d81961bcc132826b231947e625380a2a1ab43543b751f7a39a1bcc1f583951a3603d48fac16703fa016c0a887570fa21cac0b380db23e7016c03951ed87ea1bcc1eb83eb02ce47340fe805b1a1e35f403f80f507aa47b40e691ef835643543b251eda39a343c05f86f31306073c0e88233198e32645a8804f23ab135405143d782ce036c8e681fd00b60f5c8ea8d0f00fe2fdc3ab875d0fa21f2c395874923da)))) (q (q (ReplayFast.packedGroup 6 0x18748f34191a39a02b48d090fd03fa033406583590cfa19e430c867f07320cac0c882150432229439791cd015a468487e832b03fa016c05d87450fa61d8c0668d1f1c36368c67e83bb01ea06c484d8573060e429470b48a5819a1bc44528e1b096a4792452c0cd0de212e425991e31c4d06461cc832b019a032c1ac8679015a19f430c8191239a468487e81fd0de2350439784b323c6350a397c05b22050e661ac80ad019a032c33e8619032247348d090fd03fa016c8e1872f1a6235046a3832707311cbe0c891c306b202b406680cb0cfa18648e691a121fa07f402d8217223237dc6ff839989721ca422e43598322473405691a121fa016c37882e322320d641cc80ad23420b8c88c8191239a1bd4379872f114a2d5c6858d31081e2e3e1dd8b2c96af473405691a121fa0b8c88c81fd00b602ec3a487cb0f3608541cc83df16ae33cc1dd8cea96af473405691a121fa0b8c88c81fd00b602ec3a487cb0f360e641ef87430fa21e3c395821503221cbc37b8b571b36354c1658037063a0d440358d6502c643dc6644b57a39a02b48d090fd03fa0eec08d82e722011cbe8e680ad234243f40fe805b1a9a36cc10c8e39211e02ec3a187d10f1e37bc1828350873302b48d082e3223206448e690fd03fa033402d86f10e5e0e646958d4d236a085410c8d071c7203d484780bb0e8a1d1c3e987cf0ec61eac0d885731c5a123c8e48e228733016c8e680ad03220b8c8d091190e5e43f40fe80cd0de246245c78649114a02ec3a387cf0f560e64690848f2392347a452c669097a22921ccc3bb032202b435486b316ae468437b86f31a720b2c696831d060a281a1c8c39907221a725c7c6a90d6634c45abc215043214da452c4bb0432386a397d1a121fa1bc41acd1c31a3638146ce8dff1a1a07f48cb80bb0e8e1f3c3d590ec832302b406680cb032219e417183590e5e0fdc8c9472f832202b406680cb0cf20b8c37a8229081e0d6439791a12232473487e81fd00b61bc437b86f316ae22946958db3236a27f45948b2b063e42742398bfb1c5922968e680ad234243f40fe805b11492d5e8e680ad234243f40fe805b1c0a229684e86658cca2e32397c0cd019619e48c9834d228e0d343798b2d019a032c33c91cd015a46848da82e718010d6637a8229015a033406581910cf20b8c2078359171e46841fb8bfd1b390d6605691a1019a032c0c8867905c6446437a8229081e473437c86f7171e0fdc1ac8d1b010a07440fb831f12990d6606683f71c0a0d6425b84bb11490d668e680ad234243f40fe805b21350d565ab8e23096638b20c8c191239a02b48d090fd03fa016c1aa8359064e0c141838cf90e5e089465991f317f61cac71387d123b644863a180ba99f302b467c82231ace0b2c6f4472fa3e60d541ac8307064e02b433f8229239a468487e81fd00b61cac39787d10f9e1d0c3c980bb23a2473c2598ca722372fec6fc4cf982ce33bc1658cf686b302b40c8867f234201a46d58225044644646ce8cf3239e47bc8b543558dee02b40c8867f239a468487e81fd00b60d6418f8bfb06aa36ac6d18da5044a12cc88c909a86ab1bdc05691a106b20c7c5fd81910cfe473487e81fd00b60c9c88d822519f20d541fb8d1f1a4212cc884511b815a47348d090fd03fa016c70d8e270966426a1aac327015a46840c8867f239a43f402d8cf907ee0eec1aa87930f221f3c3e9872f0f0e0bb4003806e86b302b40c8867f0452468437a8359081e446467c83f7141133e602d8dff044633e41a981670f2e01cc3df873293fb0fdc1dd89fc832303343788191096a12e48f241918cfe473405691a121fa07f402d8191223202ec85987430fa21e3c8e79190a233477c1958d9ca16702ec84d87430fa21e3c8e78d9d060a356a0c8c0ad239a468487e81fd00b642cc1fa9119064e064405d5119815a08848d081fd00b601a4679911902ce47f48b55099a1fa34441359090a127032c379826504d647b2056c0cd019645840564d7f81760fdc0c8d09906ad02b6056822103220fe61fc8337067235f21fccd93066a38120c8c3f9015a08541108191239a07f4065805b0de635fc6c98d2b1a9a381471c908f00fe02ec3a187d10e56424c6d9830104e635bc85ac03700dd424e8e68d2b00fe07f402d908f01761d143e987870ec6033405f86f1077609ac1768303212606ac0d780050ae638b4245849122963fc65fd8cb89aff0fe40568221032247346bf8d8b1bfe34947f88dab0776446c7f88dab04d64734692807f03fa033402d86f101761d143a387d30f9e1e1c3d582f10c92389c2478e1b082644e27f8d1cd1a4a01fc0fe80cd0196016c37886f3060200b4139848f1ace389c01b84b7222d35fe1fc80ad042a08840fe805b0de21bd425e840f1afe448403f80bb0e8e1f3c3d58ff1216a34bc6be8d8522a635d285ad0b50dea088410a840f01961bc4379826504ce463418091b71a6236948a9c3f70ae62dd285ac4bd03fa016c03f80bb0e921f2c3de86f50442085420790b5233e454c6a1857307b542d625e81fd216a37e28cfd15307ee461c1ed515380fe12f43788b7522a6461e2b98dc4a2431bd40568221042a103c25e91cd03fa032c3798d0f1a36342c68a8d1107ee0c0442a826522a535fe37a80ad0442085420784bd239a07f40408d7f1a1e346c6858d1504d6) (ReplayFast.packedGroup 6 0x9ac19886f1238a016c05d87430e8a1f443e9872b0f0e0bb46ea83b7060e107465c84a10919024605686f301220d648d090a91b390d660c88091034a4714105807f06b20ee4192833d1bee35f46dd862709bf037439743b986b20f8c37886f31c1906960d28e0486b306446d98d71066e46f2048c3e303224714105807f00b61bc41ac80cf064a123c20e80912342367c6cb803901ba445a048c3e30de20d64067848f005a0c9406386f309be0bfc048839797f64702048c30303221aa437883e3091e10740158571238a082c03f81a3015a016c37c86f30d6602ec3a187d10e560edc5fd80910a6e14b40ae818302fa07dc8ac8982812301fc02d80bb0e861f4439b86f1091612440d383b90122439c64c8627072d0ede02d83b71c25137e0c88db30b660354880435987c6064484784df2342368c8d091c500fe082c02d8b5701761d1c3e787ab1b660d6430e8daea11f02b437980d301aa440418080252215137e0c883d307f21bc41f191c5041601fc02d86f301761d0c3e8873709be16cc706c301005a374625f848e8c8f00cc04745b38322471403f820b07a60fe402d80bb0e8e1f3c3d58da31ae2189c1ac44df80fe1bc43798db305fa0c04181802d04e612346b78491093e00dc0478cb887c715cc26f8dd10ae638346d284df064a03040c88e2d0ae24714105807f015a016c37983bb16be191c6e280dd01761d243e5879b0f7a0f8c1ef83f507ee350c6f18391211e060413085c70b65383626f83250182031c0c88573238a082c03f80ad00b60cf48d08df91b0a371406e80bb0e8a1d243e987cb0ec61e6c70683e307be0e541fa83f7211e378c6a1818104b205740e680ed035538360c891c500fe082c26f832500b615cc6e280dd23423614716833d1bf215c41dc915d072f02ec3a387cf0efa424415f826f072e1a7226fc1910ae638b426f8da506664714105807f00b6452c70680baa29706442b984df1b4a02b4379914b0e961efc3e68e2d066647141dd8e171c5a464433f866d236f187471551918de62d7c35886a916c6198c3168b5a89bf06442b98e2d238a082c03f84df1c1b03746e24dd1a2fe37e23cbc6250c461a7226fc05b0de646841808d8504e60cdc6e8419180fe02b402d86f103221e5c26f84c7230e123c6d5841d1c1a00e45fd8cb301aa447c19283431b9a362c183826b05da01bc5ac8788a23f131c378848f004e464433c44df8f2e01fc02d8e2709be0c941a18345067e37346c58dff1b5603741358209223e386a8a4c4732035447e25990910c4238da26fc4c30f2e389c03f80ad0de637348c68dab09be0c9c33e86191c36430e06e84b30e5d137e10484de88b3016c22c4799815a430a3cbc07f04161e5c1928343068a1e646fb8dbb1afa46d470147998f2e0cfc1a18325019e15cc105819100fe1bc48db848b17f6123c20991bd2382135c02d86730c32447c6c187991b85447e02d84b92292447a8e0c0dd01aa328288fc05b223d46f6105807f00b644046d180d5006612e488b51b786860c946e28d851c56385c8dac0dd09721884397479984d61bcc339861905761df43e78b630f121e64176834d07bd1e5e2b9820b00fe02b402d86f3236a130c33c867f231a46cc6fc8da51b8a0fbc06e832707ea0d5c3cb87bf0e9602ec25c8e16a3671bc48d951b58ae602b437884c30cf2467c8d9c48f004e46428cfc0ad098646348cf80d100ce45828c6c6f3060200948c6519f9b8a36941e986f50dee1bcc07580e51a86103c658831f23270c1c4fe51918de2464c245518d8dee1bcc17e830101a209cc8c641a9802a115a0c8c1910352031c1a291911bfd06a605686f30352137e1f98dfe83531bcc1dd91911b5600941804191834e06a403f805b0322137c1928345067e440c6ce91971b7603540198307225a022a26fc4c3015a1bc433c919f0916123c26f802701a1467e0c88573015a1bcc8a5c3f31bf106462b986f10de60eec8a58025004e031c06483010321464605686f70de60eec6d5833f05fa0c0413984c32321464e26f80d0a29715cc1dd914b1b46461c70b519181a246360728322a30f1bcc19f8301005a1bc4263848ea2df1864848514b877615cc0d381a900fe02b402d86f10972452c07584c322a63694880848b01aa00cc0688491011a0c94896514b897215cc03f805b0de2130c8a98da51a62440424580db006612448a5916b8656365a8a9c4c30d621aa48d0833f226d42f619f83009ba3358405d8037217902b66e880aca2372fec65951039bfe329c2b9911aa20336ac64e857317f636921f0cca11b9a2fec8c340ad87c202b265eccbd1bf143b66fb90bb8de21bcc852c3bb168d1d363a680ba914b0eec37988a4a11f34042b98cfe9bdf016c88b4dd1842a086485d4d538922122a686c16300d933e60b1815099d7016c0b381509803046c8b78d2a97fb192423e4b578662474a1acc05b08b906462478da4815b02b48e681fd019a032c02d81911a2a0d646dd8217044208941718d3519ea373433e816701ea18646e184b902a240ec22e43598322033406586f106b243c46ea86791b8612cc8f18dc486b306441ac8dc2914b19245af439986620eec00a8017036211d41784359a39a02b48d090fd0322365c19881fd00b602ec3a387cf0f5603343788dd106b21164209841923650d6606680cb0c32)) (q (ReplayFast.packedGroup 6 0x36743cc806f0c320014003867303620ae433f83d506ad452e3788c06a27701bc39587d10f4e115a89cc0bb17ee1d121dcc09100fe38e46d583b91c4e2ff620c8bfca23708241058dfea1cf0cbc851508f8c6e2ffa1f1c6f1096202b42e283e306a90b8e02d82e31c453fc63138bfe9bf71ea45fbc7d30f6506a60d481b08f33016c05d87430fa21cac037800721210bc602980a285c7115c22e8413083242d48b18e2c812302447f882f117ee0b8a178c2f105c6069419cc3450f310b8e1788df701221bc405683390b8a0bc403f805b211e439c0d282e3097636ec6fd9137065a07fc0b9910381761d0c3a387d10f9e1cac3d5806d0012115a873c091015a0bc403f83430cfa439c30c9169223e440c8be8dbb23be430c6fc508f86720bc4048807f00b6446c0d284bb08f6423c3d587cf0e8e02ec0ff80ab226f1bc488b511b8672448c88d84b301221bc405685c505e245841a283e31bf1448e35886a9064a44da6fdc5d51bf5446e19c807f00b6446c702c0bb0e861d1c3e887cf0e561eac7028456a2370bc404886f103fe45841a29117a02634ea881c6f303fe0fcc69d50e7a3421bcc1f98d9c88f712ec02d847b0826106485a916308b942d6378848ea11b4234068447b897611ea847c32d066e35d2563c649158d0bc604882f11fe3036c06e86f1202634d219cc4c101210bc619c82f08f2f0d0c88f43398de21e5c04842f181220bc422c8e1701220ce417883bb1abf11cc1e986f10dea1bcc8c48b2b2026103a598c3f71655116637880ad096217142e3820900b612cc80985d51a8638940b98dc507ee01cc61f823e85e30ce422c82f1114a385a178c45906720cc403f820900b602ec3a187d10f1e0f4c0488d5f1c462cc41788e1696630d0c33c916923a10bc63788091015a357c2e28339066201fc104805b01761d143e9878707761bcc6c1826b05e211bc7118ff10ce6136c5984ff180b645ba1acc20900fe0d626afc4c91c45116619c83311abe229403f820900b602ec3a387cf0f561d0c3e8872b1fe246dc22c4ff180b63816004806e9b3f01440544d5f9b3e357c7168343233d367e19c833100fe082402d80bb0e8e1f3c3be8d5f1b0a43a43108e2a9abf0ce4198807f0412016c05d87470f9e1eac3a287d30f0e1d8c1cc847a8673024419c8d538de21e5e26280ad0ee717141f1c4d509150ce604883e306aa367c19c820900fe016c05d87470f9e1eac3b991a11b4a354c6d147739b3e38147f88e170122082403f8d830aea0ce402d80bb0ee6031c3a387cf0efa1d0c3e8878f0e560ce4056805b0de6370c3cb830305fe00a413282730572357c1ca873d19fa057c0ae479786721bc41a883f7202635023b9c6f305fa0c04181826504e61d1c3e7877d0e861f443b9833900b6357c01b828f05760ae41ae87969fe30ce403f820900b602ec3a387cf0efa1eac7f88d8522c60aec00b845e9fe301fc02d83df81761d1c3e787ab07bd384e3a187d10e56016c379830104e642d46a74e0d84ca4242702c33900fe082402d80bb0e8e1f3c3d58da51ae2368c02d91309b3f02441f18e2d06aa36cc8d083d307f2082403f805b01761d1c3e787ab1c46354e20c847b80b6115a1f1c20900fe016c23d91a11b4618941f187ab0f9e1d1c8b580ba88f7188c312847a8c8f0e548624625872e454c6d1439789660e5a311c32b066a35d223dc4c9041201fc02d80bb0e8e1f3c3d5877d07c6368c23d833f23d115c619f918c88f7016c3798d831b460cfc89143e380b60e5c1efc41908ad0e5e8a98da486b303d40c8c395072502460c8809106b2386c1cb83e3077237fc1ef81ff08f50f7e71c83df066612ec03f805b04d6189c84843b987c601fc10483b887c7035488d43b99c720ccc3788e1b0976016c05d87430fa21cdc6e68bfb097e0edc65943978322024471c8e1b097601fc6d591a11b160cdc31383b9072e37fc10483e2877302441dc43e38e5e386a1acc09106b20ee606e8dcc86b302447138359077237fa1efc2e31b150ee60c880aa872f02b489d43598322024471c8359234222946d543598322024471c84b700fe082402d833901761d143e987871b160d646d58649077609ac17843598122362c0c88e39096e01fc104805b0aea37341ac86811c6d0e3e3e787ab22610d6619c80bb0e8e1f3c3be86f321360c0c17f826521220ae43128623071d02460c883e301220d641cb83b901aa0b8c88143b9812206441f18359072e069419991c5041601fc02d86f101761d0c3e8873705c636ec1dc9102876f0c1c1db4397841601fc1dd83970de2191c067848f08260cc416f91c500b61bdc37980bb0ae21d1c3a4874b0f9e1f2c3df87ab0f361f341ef8bfb063e281c6a9866d08b20d346e14d538de61bdc5af86f50cc61a3c5b1464780ce1bc405684bf091616ce26c80d08ae34714198805b01761d0c3e887371baa1bc47f883b9860e12fc1dbcd530c8d0d661f1839703220f8c0488359076e1bc4067848f08260c948e2820b00fe016c05d87470f9e1eac0558191034a016c6fb91391af90ede16f83d3068d0d661f18397012206441ac83b7238a01fc10581a50666016c05d87470f9e1df485680ab1af90ede0558df686b306441f18091041601fc1dd83590de62d7c35486b10c6e2d6c3318b63015a12fc8d9435986b203547f843599b26) (q (ReplayFast.packedGroup 6 0x1d7602d8da519fe3374040816321b1137e6e28d970c92375219cc07301220fe426f90b1067206a42608d28867301cc1fc84df0de21bcc05681cb01f203b401486a92162349435983390eba384c2e2475d80e60fe48e584de86731bcc06783010671137e1aa80910de234ac6908d0f0f4e189c041809109be3452039c091015a1bc437984c300e61d7403383431a3e42840e580d101f2348a3aec0730986387c8588d29098601cc70f90b1015a428469286f10de6072c01180f919fa0cfc076862300b642b48468d7119e2331c6c2808102c605443ae87cb0e9202ec048811b0de21bd423987b2a15b130c0398e1f216202b48508d250de21bcc0e5802301f233f419f862300b642346b891d919e2331c6c5808102c6456c877508d80e6387c85880ad1a4a1bc437981cb01f2188c66d4cfd815a348c0684cdb99fa423466d4d238df242b2039c4c3015a1be437886f300e642840e5802301f2348c1a180d1215b03ac07281fa9a47130c03990b11a52349437886f3015a072c07c862322c20cfc69190a39b0a33fc66e908d872a058c8624d29812202b437886a90d66083410181a919da17142eb85329a4b02b406d80dd224a4702691c4190966020c31186f10de602b40e580f901da42c402d80bb0e861d143a387d10fa61f3c395871b0eb61df46918d2519e233e46634d258de21bcc05681cb01f203b4858805b04d6006401a8cbb072a428a691c6f10de602b40e580f921623324679908d1ae101ce26180910de23454690832b010601cc1a1867d0c32430c3d3c2030352404c6854073883212cc0488d1501ba02b43788d250b8a01cc2a98d2280e71bc4048805b08ae1e9c3e8872b202601cc0b98d0a9a4b02446878083065606a469291b51a5142968ef91191b2d42360b1871ea08b37446fc504380b6341c6d98d93041a0e548608d009fe31bc437980ad039603e407690b10122046c02d8083096e19246b88cc919e6058c1ca814f0eba1f2c3a480bb01b6035469890cd1939387e0488d1e9c27154c2994d53812230026a7c08107250ce625880910236016c19c808101761d1c3e7875b1a0219246c28cff17f63372680c05b1a0e33a45fd8d92867312c4067805b00d20ce46b88cf301060e5405d910d208932f61068d0719fe329e3248cf297f70e5470f4773866a35c222cc6211a510fb601a8d0c87c743443954339812202b437886f31a42369489a81ca835308341088d0121623492048c0ad0352034c04880ab068a130c846409187c602440d480d506721bc41f68ca7034a2fec65e43ed8de61bc404890a507c702440d480dd06721bc46ea8d97234235d41f1912717fd0f8e0d480dd0672365c8d083ec867306a406e917c835306a4055833903510b8e1fb8b28835306a46fb90bb05c506a61f182e3035212c405686f1096612e422c8dff0ee637e222cc1a9097212cc04883bb1a9e354c22c4d4f85be1bc437b86f31c4e2fec18f8cb317fb0c1c4ff43e387c6370a3d9d0130ae3103c1ebc3db07ad0f8e0d484b3097237146a98dcc85c706a404882e3238a0e5c1dc84bb07c6386a1dcc6f10dea069471c9013081e35341dbc3f707ad0e5e8788dd485c706a405681af1b4612e41cb8d531b5506be2588570835306a40558339035302441dc81a921d9029e07280a683530ee41718d4f00fe016c0d481af2342446405d87450fa61ecc3a187d10e6e02443788e13034a2ff46fc8bfb097e0edc6534e13a1760ee60d791a10772368a5a3c681180d0ee60d791a11b3a0b8c6a7807f00b606a488c80bb0e921f2c3de87450fa61ecc04886f10dea0f6c1eb840f202616d41dc42e39a9e01fc02d81a9035e468488c80bb0e8a1f4c3c3876306860b8c5a384c30cfa18643978df6968f0d0c033809100fe02b41dd81b100260bb418384c3223e19f4068919f0c3203948618cae85c70d0c8d084c30cfa18643978da2835f0b8c8aa82e31bee0b8c6c182e31a9e01fc02d81af07f206a404886f10dea1bdc7098b471c463014331868f180d384e1718da2968f02ec3a187d10f1e1bcc848826507b60bfc181835085c7353c03f805b035e0fe405d87470f9e1df41718b47077635f485681a4968f024437886f3168d11ee07280a085c71aa40d786b10c6e024437882e31afa3fc40d242e3835e353c03f805b07f202ec3a387cf0f560b8c6c98d7108f6033c70942e3835e353c1fc90430d521ac431b80910de23fc403f805b01761d1c3e787ab05c5410e0d786a90d6218dc6a7807f00b60fe405d87450fa61ecc0d486f3019e130425f904322c60bf2821cdb30772189c82141af9a9e06bc89191559bee42ee04890ba9a9f08240ff9137223506be89191df0352024403f805b01761d143e987630f0e45746be83bb036206bc00981cd05da0c0c1838305193245546a7515d8e8e1f3c3be87430fa21e3c261805b21d2186431086730cfe0d5c1ed8e02a24706a4261915322463674104915ca2c70c0c8b541a9835202ac19c81a99b8636ec104917d0122458c8d081a8a2fb130c04880ad0de21bcc2b891ad168d06a60d48d9695870eec1ca8ac2a2d701fc02d809107b642728b1c6a90d6218dc3788d751fe237520d4c07f00b6477c05d87470f9e1eac3a287d30ec60b7c04891ad0351457603f805b01761d1c3e7877d0e8a1f4c3b187430fa21e3c39580911ae2) (ReplayFast.packedGroup 6 0xc041398323004a0c0c0d78623041201fc2b884db00e6318c62d8bb300be0fdc84e457180e631a426dc0e122bd0bb68fa82ec88b334bc8c98c98815b02b46c585730ae10bb637882ed0732404c03990fb18f10e666d283bb1b8a1bd42078d4307ee0e621dcc6b10d5213843ae43998de62cb2176c6f10732404c26d85b10e3e0bb423386f120261aa4359852c85db03ac37890130c4601cc63183b9202e09ac22c818107ae01941dd820900fe01cc35086b10dee0574014801d01da06c43b387cb0f160bb41818305014a317c25383a10c1e0aca38fc3bb0c46082403f86f10dee1bcc18f87550e3e0c1c06c89ff1016280c2b984731b1602ec135878c8eab01cc37886f3202e2ff462745b1877603ac378901300e61bdc37986b318d237342b9845905a20c746ab89ff0612328402380a521ee118c2338443199a36fc6e4850b1665136e07586f12026130c311820900e61ac435486f718ca365c6b88dab00be12d42b9845909b6011c168831d0c66029426b867289b701cc63281930de2404c6d580eb00fe327406c80bb0e861d143a487d10fa61f2c39b87630f7a136c12d85c70b61136e06c807f039a06b416880051aca022a1ccc4c30de21bd4379840f073235c46ba8d2f07760fdc5958b2908de15cc5938d8b09aa17121ccc6f5081e130c311820900fe1bc437b86f300be02b42e28755077609ac4c4879907ae136c8a4839912860d2c69c8a0705a20c721ccc05f041201fc05d87450e8e1f4c3e787630f0e1eac1cc8d4089b7017c26186f307ee037c595846f08e62c9c26d916f0ce51e6603986f10de6316c1fb8b2b0f322ca24c4c0ad0c461bd420784c30de217142e3872301ca01cc37b8c69008e36dc16884d5063a02924a1c6f312850e661cc84568eab1bc426185c50b8e1bd420786230de6365c69883f701be0f5c3aa894396561e6623784d5164d1d56104807f034e08f43b887cb0e9202ec23990f88e47017c104807f0df21bdc379831f03ee26241dd826b0eaa1e644a18c93060e036450182ed08e61c8a4a1c94307761e6437c86f70de60fdc595846f164e2b1e23184ae928701cc3798c5b2326313a3aac3bb00e61bcc6348d35194207444a183090eaa355a4c4c20900fe1bc46cb8c9d1a62074406c83f7130b08f44c489850ee211cc8a847978e9202ea056c05f0dea103c311820900fe1bcc17187730f2e0eec56185710ae6351c1fb80df165611cc05d87450fa61d8c3c380ad060a359c1688de88ae31bd42b84ac3835237323cbc0850dea103c6cb8d3122020eda3b9c6f90dee1bcc18f81f70ee60eec3cb87990ae6351c8c98cb28f331bc43798b2913fe0fdc1838c928f2f1bc43798d35194237340e8857312f11dce3788d97193a34c46d581d107ee15cc4c242e380e61bc43798c6518d2316c80b83bb05c51d7631986728eab0b446db471f8dee0c7c37886f3194232cc2b989ff1aca0b4422cc6f508160f5a1fcc3bb158d0fb626080d087b744b404743b980e61bc43798c6318aa31c480b8ac286ab0d54198832f1af90d563b98d9c8673362c0d4c57307ad02b6176801304d606c46c285731b1502463e5875480e701cc8bf86f3015a0fcc039c091015a1bc437980731a36072c0159045012201cc3a88d1b0de21bcc05681cb01f233540b18d252306020c0d48d7d2342429419c91e1041e080488b8dfe867312cc6fb41a9812201cc3a881a9041e080489b8dfe835301cc04887511a361bc437980ad039603e466a81631a4a1c7c39587d10eae03b402d815080e7024405686f100e60ce48d090a50f2e0d5410181a9098a171469490b10bb6342a1aac6f1012202b435486f30d660d541dc8d1e86ab1bc405686a90de61acc1f683550122016c1ed43ed8122016c85883db9a2a43f469580dd097602ec3a387cf0f5612fc8e490b4867301cc048805b067202bc05b81a9098a42d46948413083a42c468e8d1f007244ea19cc6230de2024405686f30672370c68f8d8301ba42c40e580f919b50ce603986f1015a1aa437986b306720ee68588355839600ac24784c50a6d0ce631183390122016c6958d151a1e455c25d80dd0f3243ac00782ba86730244056805b098e461c85a802b083a420468e8d151a3e343c688803901ba01bc39587d10ef2116487440738122046c03983b92342354c8588cbd0672385c03983b92342354c37886f3015a072c07c8d2521622d5c02d808307b60d5405d43db8122046c8d087a700b61d0c3e8872b07b619241f68cc887b71d0c3e8872b00b60fb467443b9867202443788e1f21620ee410682030352404c67643b980e60ce41fc8e1f0de21bcc05681cb01f2349485890a300e60fe419c8e1f0122046c3ae83db072e12d425b847307710f6e1b380830de21bcc05681cb01f203b469290b100b602ec3a187470fa21f3c395875b1a022fec1ed91d919e2343466343db8106016c05d87470f9e1df43a187d10f1e1cdc181809102360d4c84e866307b6424415f846f000e099c1ca808f19de0c546454bfb80b633d46668bfb1ae91d7637886f3015a072c07c80ed21623fc4821433980e6024408d83392342354c8588d25197a2d5c3ae47b387ee08e23aecd530de21bcc05681cb01f203b485883550122046c02d875d010602ec3a387cf0eb61e9c3d9864919f233a23d9c05b19f233223d3cca71a0d))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc6f4857313fe0c146ac41a987320eec11e80ad234201cc1db81a9059631b20d4c07318d21bc437b86f318be0c740d443b780e640921ccc0ad234201cc63282cf1b350e5e10a80d0871f00b422a423d847a02b403982e398e20b3c6ec423d8dea103c05691a10de608f46e28d431b4a0fdc5c7423d8dea103c05691a10dee1bcc171823d071e0b3418e84db114a35346b7830513f90e3e10486f5081e468485290fd0dee365c6d98d31096e037c1fb82cd0d1e36bc340884f216508f605686f5081e0b8c10491a1214a43f437b8343098619e433f823d071e0eec1cb82cf059a0f5c18e83b71abe0ee41cc83e11a6a036464943e181be035c65043b981d2135c05243b780c2377a1ccc0bb0e861f4439b83991a6a355c65081d1007a0c2404543999aca426a1cbc6f90de21bdc3798049008e1c9c0269159095e25e44bf846f12ed0e460ac8532871f365c69886251b46037c0308d7e847b0d0c26186790dea103c8d086f30ee602141eb857322020f846a383bb07ee08f459542e3a34201cc37886f318ca31a462d82e30776137c1fb834309922cac5948679047b11bc26b8b26815b1bc411e9013015a01cc87d8c56847b02b4687805f1a42020c68d86231a2a046c37a86f3081e342c10183f701be08f46008d2b096e02ec3a187d10f1e42748e783030cc6383417f423d9a36343c08d823d067311cc1db423d81be080c04183390cfe08f219cc0df0406017c6bf423d80be130c33c8673067e186484c40ad8de202b46fc823d20260ce411491371bfe15cc6ec807318e21a8435886f705a2118c6f9861522a6356c6dd86f10dee367418e8305143e1804701423d815a37e411e81a51b7635f435886a90dea1bdc347862f071e380a19ccdff0ae606946dd86f50dee1a3c7018681229508f66ec8d7d00e631c419c823c869f0cfc33e433989921bc435486b30772119c2e282230a6508f669d81ff00fe37fc25a915300e631c42618dbb01be017c19480bb0e8e1f3c3be8d9d047a0b44859423d8652017c33f86730c3243a2056c6f1015a404c11e42ed8aea1a7211ec2ed0d621aa437a86f7047a36146e28e2d0d1e18bc1c78e2a847b1bd417686b10d521bdc19c823d1b161a3c317834e847b0ce411e86b10d521bd437b868f0c5e0d3c71b838f8d02187c620434f8de215cc8a58c050cc62ffa19cc07321f6321211ecdcd0ae637546ba86f10d621aa4893908e83530c144ff40ad85da188c37a840f015a06a46c28dc51a86017c1fb80df047a389c111872319fd06a605680cb0dea103c17686f3035216ac11183d706720bf422c838f1a5e33b41ca8ad7231211bc1a7438f86060f5c2ba8623041201fc1c783f701be451c23983990c8a0e5c678839115ad0e666c9839780be42721c7c3d70aea1bcc6ba91bb15ae4624802834f959a0f5c0d38975013e2b9219cc6f5081e188c37984db067234bc6988d4d19da0e541fc433987ae082403f83f701be451c23987a700ba02ec3a487cb0f360ce432483591ae10ce61048d931b660e5452e41a98dea103c0d48ac2815b1bd420782ed0c46082403f80730de202b463c8d851b8a38b46a1805f07ee037c1cc823d1c4e0ce41a785c50b621dc43e587490f2a02ec33291ce869f12c43ae43399a861be465881f70ae108f60398c791a86082403f86f10de6471405d8b75165a1d0c0d387d10ed608f42e484671c4902b637a840f05da188c37880ad072e06a419c87191a5e35343348d39098217141c7834f00e6316c6a68d2f0d421ac435486f70c6e3504313846305a213843078d3f1a9634b43008c288e470e5456b46699a9a34bc35886a90c6e35043138b88871f017c334820900fe0e3a38cc623041201fc03986f107ee037c3918d9318c61c6426085c50b621dc43e58749228202ea391c0df07ee082403f86f100be1c8c25b80bb0e861f443b587550eba16c42e2475d80be1bcc06782fd060642723aac20900fe037c02f84b701761d1c3e787ab00e644c463b472380be037c1fb820900fe01cc3788c85098217142d887710f961d2405d84b31c4516c62e380e1008e08f40e691d48673188c104807f0df21bc40fb8459019e17142e383391a5e35343348c9300be03641c7c0bb0e8e1f3c3d591311a810ce6104807f07ee037c1c78c9903a21fe419c438f841201fc02f833903a232e425b80bb0e8e0e3c65743398de226120d4c6f5081e0bb42d881a9067116c637a86f10dee35346a385730d1e2d1c6a541a98dea103c2d8820900fe037c02f8623096e02ec3a387cf0f561bd420781a9096e017c8988e1a8b6338e42b983b6872f1bd420786231aea34d41cb8dd5035237342d887231b86189c89f91450e3d1c8e379826504ce0bfc18a8d568e3f017c15d45b180be082403f8ca101ae02ec3a387cf0f5644f222cc6f70de6437417e40ad8dea103c176834709b602b426f806308b203841f6445985da1bd420784db0df21bdc379831f03ee16c422c80ad0dea103c31186f1098217142e387228b6334c464e83f70ae307444c644df80e61bcc6428c6518b619241dd8b3089b7137c8d6901a85db1bdc37982ed067e0bf4180802504e60c8c26d80e322be0bb419f86f30602136c13286230d521acc0668215043219f430c916d042a01cc6318c5500be0aec07a839519c1136e176833f230a1bdc19f86f305fa) (ReplayFast.packedGroup 6 0x40ba3bec5a520a11de637990548eef08046754775840247aa3b9c073202d1dc635f902080df016c037407180b601c2036c05b00d906ae03f81aa8573017c15c408f80fa023a177c08105dd06b603f81ac836301fc0d8445b80c2116a045c07d011511e6041847888af018422b445f80c2117a22ec06108b90af602f82bc8583017c16042bf80be0afa0aac05d02a9054602e815082a701740a9414f80ba053a23bc08308ed023603e808c88fb020c23e43998d7e0e623b3c7cf0f891d8e3e787b88ec31f3c3ba47538f9e1d4a3aec7d122411c5e3e887168eb71e7c3e447578f3e1e923aac7bf0f991d463df87c68e971efc3bb47498f961ef23a3c7cb0f751d163e587708e371f4c38d47258fa61e8a00cc72500311c8639080188e371c6c00c47178e2e0062035c0db00b601aa3a1c05f21cd0fe60ff83f88e7f169483647398da241fa377c6bf0ddd1c9e02a904e8e471afc81446118d8218421c4c6c507110e2e362838a8593019c16443cd8de60f3228ec6c30a391636378858c8b1f1bc42c745918de216422c5c6f10b150576032815c8c1f1b0430746178d82185a309c6c10c25185636086148a471b0c291451f8d86147a28dc6c30a3514863618520870f1b141c3438d8d8a0e321c2c6c507091ba635f86e88ddb1afc37646eb8d7e1baa1e7c6f3079d0f2e37983ca8b271bc42c9471982f646c2373c6cf20e51a8636290368cd3019c7f6466580e631fa322c07318f118960398c688c4701cc63145d780e6317a2d8c07318b515d60398c548ae301cc62b456980e6320a26dc34522bd11d60b9823a88e3019410a818102b901ae8d4806a88b308540328177219d0fe603f80f1039e06aa1f0c4ab20310f6e032821502fe05721ebc65d06390e662ac902e86ab0cac06f83f706a10b8e889878685771f443ab8cea847b08642eb825a8473171427e859082371efc3ce40bb8dfe102a056c7d10ec1024e0498de3015a024c6ec40ad815a1aa485880bb0b621bc435983f88177024c6ec80ad01260ee404181a302361bd420583d708e602ec8d082cd214a08e48528db71a72083402e80df07ee43d484e4239810642c487f8574817702b40d190b10126046c37a840b07ae11cc1dc80830de606a411e862305c608e415d80cb03fa0d546db83991a72435c37980df07ee427405d8abf0e8e0b9c3e78cc90eb615c21ccc0ad0df21bdc8c08ac686ab42c46768cf501be46fa15dd0b10346046c17183990df21a8437886b50d621bdc37990a1039600a407c81fb070e027c15984450c1d024e05690b100e6024c63c8df91b8a33fc16782d10c4601746c28d61072a099c15c87810f7e1cfc15d8213219a428465881cd067301f406c830b007a022a15dc0ad012601cc63c82cf1b0a0b446b082671bf2188c8588cff00ba0e5415c87790fa21e3c6e281a302361bd4379840f1a86037c1fb8abf06a20b9c18183671b49024e0d1811b21621a8435a86f701060ce416782d103520f6c10990cd01ce064c8508323039a07841b3838b06aa0aec0498d6507c20fd4129918f01061bc41068459213a12c425a84730b8a362c1ca89ee88b31ac435086f70c22036464c8cb7192e0e5423189f30c0232aa1f0c6a10d521bd413083b30ad21b9a049c3550dee0c8c0d480830de235d46668ca11aae365c8dd80410612099c15c89ef0f0211bc3df873f01250aee0d48cf119ea34146778c8b1976359413380d90076022c39d87390f9e1f4c3ba877d0f220a4415d863906a50f6e85881a90106068c11c87511afa34ec6dd8e031ab6080419480df04ce0f6c84080cb019a087c6ff91972122186430f867d03490f6e13383290106068c08d80ed01f2335402083db21220aec238866487b718846fb42398dea103c85881a90672020c0d1811b0c460f5c239847508de15d41068645019602fc11c8d351a5e34b41ca9093238e1e043df874b0e4a02ec06c91dd01de136a11cc20d0c4642c40d483db2302189406f83f7017642743a183030fa20d9c6c4876b039a08e21edc3e108b20f6c1fb8d6521390f6e6508d571b2e0c2401e83da8c8b42c40d486230aea1bc437981cb01da03e43228d2f1a5a32fc1ca826700820ae4332c01923321e02322c6f10de6072c07c90a1039a083431190b10352189406f83f7017642743a183030fa20d9c3b58239847205846618305199118960d48d75199a355c8dd8267219215c22bad0b119da33d4677820301be0fdc84e8303060a0d9c67943398106068c08d90b100e61bd46388c6918aa16c4195805d041a103c5d98c5b0aea0fdc1b38303067242722d8c083042642840f081cd219a42c403986f118d231546c78c4f18a60cac02e820d007616c404587390fa61d1405d84b5202631fa2d8c07306060c1c1b38c648aeb020c858807318d22ecc62a8c5b00ba08341fb857518a603bc0b085b1043e31fc25a90d88b6301cc8588c5500ba4354850457580e6319463486f72302313c18f8307141115c60778161029d137e015845489b7010400c43f9a02645b211ec23d19ed0ee60398c6c85c70b8c1eb43b78df21a843598463028e119c28d439980921be437886f323290b8e2378cf715ca08f61ca8d788353017402f8cf0815b01cc05681a918ae0b3c68c41a9815a01cc171823d015a468437b839903520b3c166831d1bc645a41dd86f10de6)) (q (ReplayFast.packedGroup 6 0x1c4c38350e98bd6180a873c6930a1d437630286910db5436637e8c8ea1af085c6d950d5875a4202867c70503ee07d402780a4a19b17c430750c98bd2180a862c36d02560e2a861c6630bda192a860c65d013e0c7a85dc43b089a00ba26fc01d09bd42d62b08d2ea1673dbc7bc86491f0142b6084837aa14b0a7c18d50a3853e0e32850c44908d1426e03d82dca1333e5475a83071f51424e36685ed0d394246084850ea11f1c34846c559203d420638686e8a0ff095c208506d885a143282ac07b0ab611a2762cec91d8a0744741505182260de2827c11706f14116084901aa087157c28d50378d961b6a817c35d021e0de2816c35d06f140ae382831ea0531b4c29950258b3a152c685466d8cda1d543c250218bd6181280dc53b19e5405e237864a9ff714f46f44ff188de19427f6c4ed0a7a044c2874f218e0a07da78ac3b1203d3b2e1d7901e9d3b00cc649c4b3192538de1b28e2a877f0d941df4e2d9c6e38b476581d31d3938de71b8f209dff1b1438343bf834e0efa763c4fd0b213a661ea83fc9d1b14ec7fc4e398c7e1b62375c6d10aba1c343754e379d8e075474c4e2d839e07447424e2b85ce0ef213fc27f05021af2713c6bd05020f4223ec4b30832117c6fd847c9c4b017c13387169c4712dc20c862708bd1176313845c9c3f1224247859919c1386e1d181330719385e10e83c70385384e10c80d09c1b3ad401d8ee89c071b2436d4dff8c7e18226efc63d0db537666ec83b31bbe085c12c82610bb6154c10b83eb1bfe033c1f84dff9bf2085c6d983d1036e11c429a4df980ca14d26fbc5a10a96329e27a8ca69be717ac3034de989da143a6f1c34d07f5377e1b483ea9bb3085c6eac2610aab1b442aa4dcd98e2115a6e4ce8d02d639d26e2cf151e2e187c77f4dc38ae611da6dfc055028d361606082608aab15546c24dbb89da40126dbd1a50115261602189849b670cf40684daf8a1615126d2c50b1b4a01b26d5c0ef01ea39da6d2d1770239368e25580a50cae13a26cec71b0e59366e10b80d09b2f100c10b80c107e1364e02e90d89b1f081c3e487650355362e02c802e9b1309a418491a29b0b1c2c83242e3864e0d4417191a29b0712ec30e845e87df08741e383ee8937022424d4d7f8c9a0f4c16f83ca9afb169c04f81fa9aeb17a43024d71874e0e1a6b7c3ad0e45359e09783869acb0a7c1c24d61874a0e1a6afc13707460e1a6adc70d0e0d35662ce87069aaf167428d414b81f2070a0a2c14b003a05126a9c4450c1d353628d86b70c1d352e19e83f09a8f13dc28d4d4381ca13a26a0c7090e0d34fe03e80811a770a341884d398d32181a69ac0e5014934c61ae83769a5f165c27b851c9987020c03e8cc30a3d34b627b8520855b0ab41c54d298e221a3a692c4491a4713d428f4d1d8a761b7268dc4490a45346629f86dc9a2b1c3c3834d0d80f60682685c4f50a39341e0ab902a9a0b166c67f4d018be6183a67fc1bb0b1933f6224905899f301fc0418ca099ef1c4420843ef867a0fba67ac7110e0d33ce2878cf18d261b72677c2350ba133b634886028f7317d43dc4ceb89ee162a674c1bb19c313f42c64cdd8d3e1c1a66dc22923393356128824501a1333629c86dc999304f41c5430f869a0c3a663c11703b9330e2148498997f0a9c1c24cbd8756104265dc33f197309cc17d4cb7810601f424b4cb3810602046554cb180fe01f4657c23303b5139e26084e701a132ae2f58650994f04f428e4ca189da15ea206c33d078e103264ec05f0f5e38c485f9143001e1c7a64cc083096e1d7264bc5990b212d1e0758b4699271064645c45f190b0f8c0374c83843203ac1f64c7f80720f7606e806e82371e1408d83dc98f316840fd4c778072117c638c3e300d931b602380a298d3170427e858a98cb086c07f81c298c716147fd4c5f8186030433c476d81161db411d4c5b89fa16542db858a98af057429481a08f6b03e410981e103850bbe182826905dd1d0e2d287068663020419887b4829f0e540778743218e053a62ac4f50a352afe11083f0857b2afc15e4c5380ca08840684c4f8bb60982614d1a50119300602a80f707062ff60bd814097f7088c0ae4b8f830209621cbc065072d2d5e06a803300d92d1e2ed825e96670eec10481aa96630f9c0684b2b844a2b0a594c143029603ec1c24b278a9a13d42214ac7882a115a26dc22100ca136a3b6d1650ed925fe264897e95870d148164abfa28a117252ed0f30fa5287e0a88a07a0721c82254c3190e0d07c607281f10952028a501c365077d27fe3c187b108b527f630082909313049c14a802e930b142c08e497f868a19ea3e2c2250f890246048872092f31cac8f94977876a0fca4a1c2770565229601b806e909f1b1435f83b2901703748f947f981ee05723e9c20701ea0542177c32722e60bba3e8c02902020e1c15947cf87a60ff23e6c3b507ea0fa2035c1ff039e00d403547cb8e5643cc3bb47c9a21e05423e3c0eb04b5107e210841f0d791f161a283f08f7f43cc0a847bd8e12407a147c28f0ec21e223ddc0d9007a0c2c3d147b98be600ba3d5c77f207205523d3c2bf0f4b451422f400b8106002a3d1c07d22291e7e02f90908f3b017c8b343b780920eda3cdc08321851e6619491b48f1b0184875478b8656473a2dac4bd0b690d6619a83588f0f01f48d347818d7e) (q (ReplayFast.packedGroup 6 0x19445e389ad16771a648274a618cc21a3a26cd18b1699120624f8589241e12742408c6509b214dc355860e92fb045c1be489fa1862aca26cc48108d6068c16f8b3b03460b7c44f8a6103460b7c655897d022e13648c58b531c7314ec531d22d0a1d136616f81a30e1a489426c4a618346462c5af489f94c2298c1e1836514ad222e17a81c1005e0abc191448189021274431c2a30c2d120617a81c109060b7c235848110c64872370ccab17b513666558b848903135c17a83c9093a162424084830de20b7c23584d9242e018c03386e12406487c363888b1956224a445c88b1142227c29d8e38a43f019c37d86bd0c6217ea370c6fb243e17ec35e86e108d12cee90a8b3b1956462c59b522f85461842916c6970ca148ae151832292fb462c4be5229845e23ea913c1170a25218e4338cab10c5489611981d8a43f1c249018630a41f483c90f5223867e1a3a90fc5890b321bc466e921ea44301ec0cc521f98ca14da907c49f0b12166424186f103820bd4383920f243b00bc90dc2a10645483e34f920e92f7462c4bd5219953232ac54e521785e606fc0684b3ba3162cea90aca8119562a12909c50f24231a6c1bc520f80ca14da901c33f0cf1298632886990bd60f0c53051c38d96296a8d4cff914b5465e11985d08edb035c3b64c578446315a4c4c2a513110cc610483308fa303dc3e847a381b21e8a70fc4c71c3d464631d8e0288eb036c23a414f841a053a047c0f1232100f601e808ea32b017c8cb5101841644026d1c0e51b45117625d845c9b1f03d46c7406b82da01aa3c5c0df0f1516d610885b4a30f167482150a98b36480a42bc59710ad3b2e10f91c29a7f087c8d4474ba04a1d2a695c03b2329348611090a89a3f18e46ba4ce98b3633a2688c55d1d952d1e10c8b469a1f01fc0418d211a3e020468891a11a1e461c69586b10d5234fa0e4c6f10de6072401581c7019a123c10e8092a41b1bcc06380c5004e1bc4064848f07e6024a3b8c3690795041610f81048dd71c2c3b843af875e1baa631c21f18c507c602781f0a0070cec801520ba3ee48240524cff89161224016842319fe0bfa904c01f0042481e17d80cf09114816313878c8af71a5c2bd52038376163a900c02123ff12fc24451fd837647ee2c691f98d760f4262ac54d18a947de06080c305f600b424451f589920cfc06851f18bda194269fc6270c6e2272409c813105532ce084837c90af06ec8e54813996e204c32c885a9027225469f88130cba215a409ccb31025215e6598856a3db18fc36f51eb8bca116429751e98a9a146a881c55b0a6937368818003002237328f3c6b90c65191e0b38646a3cb03743c651e386d20f328f0c41508b5477e1828354a3bb131c19f86768f1b322c3c651db8992476611285c4a3ab01540a451d3885a37ca8e8c42d09352ec62ce851c8f0f35d430285eb176116160198786820b04142c24ac380c603845614c6d81c231b28e7c04901ee05e40a151cd928a25242168946a39713dc2c6414b843e052a8e4c6bd083e471e2fc802ea38b0f441f9505b84f2416a8e1c4c50b0e17128e0c0ff226545be2d0870f22dd46fe369862c8ceb09c416446738ce6033c33a51b9a37206c28dec35d0d390cde3138336a377169c0fd51b783c6028a8dac5390dbd46ce3bd871ea35b042481251a98b0e07128d3c6a50d3e14da3a5c0650a6a03240628d2f0b890a463a58290a34b08048cfc0ef02a146761078150a3330d34200519583aa46528cbc08104d61c6a8cac0d70119464e2d28d0aa32300ec0e9811ca31f124c046518d80ce462636986328eeb0e543ba408f8616023a6ecc4031bb1461632990cca3070b9c7f7518180ca45f635b86ab0a6d45de06e83290eba364c395800500d945ce135879ea29b0a341be432f865e45328b7c6570e0d45a603391688f971a541bc426f8f961cf2136c26f04da1a728b6c5f10c2145ae35b86ab0a6545a603182d6a2cf1b148034647866a191a8b1c86d0da644da31ac71121d918c631a86ab0c6145862d18d0aa2b3031405e9158a2bb004422f515b9f220c1c7d25159832a098223bc41908ed455e276850ca2ab1aec29b5125818a02f40af82612249454632a84889917005c0038c8aa297194c307514988661c9439651478b323bfa892c06500c644928a0c72b227f434422b50d58cb61c1a739c6d121a931de20a8c769ce3018c73986271ce144f68f78352a26b44d436885592263032406280652262171289dc06700ca018c7328f0102ce3cba89bc06509ea14ca89ac0650ab214d2898c4fd0a6544b673681691ca9449678491251c9a0194031912782c23952892c0651e12018c72d4f099e12059c0b68ec09e133b240b18ef68f571eac16047f58036009432c865d05651f563fa87d49cd701940318f091cd6059c79c512380ce44862f88632a23f115c004806c8f1b1e3438f51198d6e1aec14151178b3607ea88ac267066f0cdc38f5113828e05042d2851aa21b107424345858b0a072a880c573036143fe27f84250d7943f60f2814a82ab08340aa50fb84520ff287cc5531bf23ff287bc22d07f943d6263842509111ff63fe90f5116e044c4cc50f5821e045c48547fd91ae25640888a808fab1f543f081170fb11fd687a87f502261ff287ac111021e2062475c8eb0c7623a2878c08903bd43b63798706a1d7) (ReplayFast.packedGroup 6 0x4a0e08b9279a42214425d0cbb90a762e8291dd23b24d149d62168512a4d332ac934842d0a26045c4e75269977249344c8525389fa06fc17982df078633d423592530a7214b429a86af0d3e1b443698abf079a160c876870f24d230bc29d8c0ca4d343e48f881171856406c6055253a476494c617924d1375494e32886970a1e045c27090f8a49b045c67950f9a49626b20dfc6f3037e297c2c0923a837f0bcc9298595249a49a40df90f8a4a711ac16f91fb242a2cd49298a9ca4d3163435d83cca49b0f1c67051fb955632ac55a4cf58de6166c0dd858d23f61a94282842305ea33d487684890e1e030c0669033013207e40fb812d04c14926151831ca4530f2c10e81c487870f0c914523d87e20f2a914c49f063d485e22c8534958b0ba41bc835d1589483e119822d123141061198e989787237c8058a5a968748a44c349a9819a0fc244fc0f902811366066815c87870f0c4d485a7013e136444f897b039607e40fb8b4302ee063429a4b439b7e0c8a4bdc02900560c04067848e913f032c066923c906f042417446e1805600840a344d993520f0c16f846b09ae492426c86e1241e2fb226cc97b09b2492444f82f3249a0b7c235883724d24a4c5a18bc32186410493189309787410449d4b438ca2245c3488d18906f027c926846b168632ac820883712564a4490b497b89b2492444f82f3013e0b7c235897b24562f0a939c1a303ed2f0e16f86e092f7027c9269273250a11ac5a18cab182614ec8209275049624aa26cd24905be11ac26c897b0dc22f0c5f7497b8de6169c6ad8bee89b3492444f82f3249a0b7c235897b24f249a45e19293127a044c26c5279a492227c04f85a705be11ac5a186510d3215ec0d1927892f7492404f82df245625ea93ac4ed212235f24bdc6f30b4e356c235897aa4df0d741bd5249913e0bcc926928324ea49bc924928f17a949269248be4a4df227c941927505e61bcc04f924d24de1b049459268a4df227c94182f3013e49342358c052512307c94a8c310c7e1b7c29f926f049a24da94ad041252624ca93ac2f317d2027c9159274a50b027c9155275813e49349398c05250a410493a528fa51e49a2949c09f25230934937528f8d821bcc04f928ba03249be2d3926ea4d30bd404f92689787169c37982f5013e49349468bc2a49b009c9265275813e169c235891d049649d40fb52858a76311c8f68c30a5074a145f486f30b4e11ac945928318924a3635f870b0e0d4a0e276809f0b4e11ac60e8ca1034607e408486d10a1e14e4941852ca517027c944c5a709da32840d181f903ee04247fd850f126e14e40bb8534a50f13fc0175285980648ec941c4ff1ba14a060d1822903ed49fe60585390da649f6296927b8d6e46fa820c113208149e60fc927782120de293ac1a3194138e67fc8b1e97872f0c71c52738b4e094c937c4dd03ee06cc8854b5f8482034244fc2f508d62d7c9378ab724c6227c55d5271836607da937c5a70de61b04383809f19ea1c3c934ce39087e2f0c926c0c9091d38e625f860f084a123a5e1c5a7087e1144247802f018603340db81f903ee04841304b5f85be11ac92649a9878638e416f846b13522d7c9348bc2a4db1b4c29652618da618da5e1ccab24a215ec0d38b5496bf0b7c2359269168732ac5fc49a99c7249844d489cf05be2d0c5af49a9878638e44d492609687069c8c549a9968626a45e1926b822e0ba22bdc57b0ca149a692c8301019e123c92bc42524ad496614082730c2148f6180802d091d38e626b8e3905be11ac91e8bed17d2483e931920ea49f140401752458aae14b291ed26105e6135c91e8e39249e0b7c235924524b249a432786510cc61a64931904f139149a69349267187949a63648ddea4b3274c08b902d1645491616f846b248a19444ea85e70d2e1a6408b9258a48b49144e652678be246fa932c6b70d5614b2930ca8b08d60b7c26b923d1c722af455b84d524c1498e22290cca4c32aec44f8651154617c434b853b0a1a10a4307525f843603fc0e2525d936614ec92dcff912e549661bd8511050a10a430a5245822e491292bc41d0c1d495654292538a76295e7fc8a569c7348f41e182df08d6135471c524f898e19e271cd24d249e1b8490b8e3924a332ac4e04e39822e38e44bd524f97d2307c4e78117189214ec6f48c04a49b2cd455b524b995619444df86911a39492631f86db0d962bb2923c7cb0db549168168b1ca47b12fc91e5243888a218a920c23303bd48fe2f486390c0548f61e1848f084648ee36885590a5948e611985cea46f19a416a52358d9e18b2919c117022622fa918c15d0a6d48b60178371243f140435e4d418a7214b252fc6bf1a810f0e52f83c2a43b14ec2894a5f8906166404f8ce9243a07e42c68505064609cc02a8a5ea43b33a424181b9013e0c8c13982a114bd356e35f8d5a878716641e18ce0a41f193c59dc66317c52cd66558aac94bf0c04063802e92f732ac61b488b822e40b242fc1170a1d20de7468b10878713541e147ff822e1366328869906f1120610980d08787068c16f846b093e12043ff83c309b225ec8c5865116762cd21e1c46b05be297c54e86510d320f0a3ffc483241e222c40d87ff10be045c8168836a41f0b7c235920f242e2f2c4d8811706464866142837ca42f32ac609520f85be11ac90c4b4d9956)))) (q (q (ReplayFast.packedGroup 6 0x46c67480870caa2652043c087037e046c32a86530b011a6e34d837a8b03045c2c041bf837e25142359252928b046c32b865519d2021c4a28117205a27aa0dfc11b0cae33a404386531292045c0df40878236021c2358b830ffe27625c1c65514f527663298aac810f33a408d865708d60ed43298655127e278404389d8969b14ec54d4b359a6225aa56fc28d1a622bb256dc2330801298e35c877894c30a1430847818aba1e02505c6d120e51446065825885c30214189411b89ae046a0efc6cd05c106fe81689f28237046c28881df037e268a4e1c089051f11ac24b41bf83be06fc235828e92a716245ca828d06ee0d7456c428f973a162450e41df823614440df81df12a6282c4c8894b0dce0a3c4dd46e7851a10b453089cd0c0e1a5c2f4850d138614e43734a618c1218ec30389c30d2e4a2c2864a0b851e06fc08d851103be29842358a0b132929862358945239a1252517c28d1a61282e3ff89c0933b142c6f94953927e0a3c235895d12a625643ffc42d1956126418491d28a23166c8fe41df851e06fc0ef851108d61ffa433c70907311ffe08b864f0ffe02248168499085a2c2a3ffd14d1751193e08b902d13e91446235828f13c5077e14781df037e045c235902d0a2245342c48ada8b0702249488cc68b0345345d7451193e6494c4f541df83be0a3e92b91fe810f021c65541df837e11ac28883b503be29ec043c42d21720ccc24c91d30112021c134828f1b11077e23581de8a2332ac0efca710b12278208dc1bf166a33d408d81df0a2233a44ce451185be11ac28887110b0232ac4cc451185be11ac655920b13322da42cd8cff037607dc067822907fa0f4c83141df823606fc59a8cf505be160c288905b05be11ac0ef458388d606fc16f8b3519ea046c90a4511942e2e5c60a8bd483bf32ac8f8864f17a61984318411b83be1c442c0811b037e2cd467a905b08d614444c89253137516062cd81bb21da1a942c6451185be11ac288859b24a1144687686a50d3e1a8c2c681bb195647c432790af1371046e0ef81bf166a33d490482df039a052408d85110b06045c379846b145e219c6ad85810ffe10b453085128fff282c56f828d24dd160e16f846b0ffd144623589e308d6193c3288cab0cc2179c91d92351555046e388905b05be11ac2888583022e482c82d846b10ce046c2ca8a63085a40b490e8b0094c71b545d08cf282370fd41da90ed0d4a33646628cdf190e163403084b900fa068c1e381d919a640b410280d7066a046a433ca311752162604484968b07045c16f8cab0ca2193c34b85ed0cc2143c29d84e124fd14464f1864f0ca232ac33085e724c248ea0efc1bf166a33d4905905b05be11ac53181df0b12160c4e68bb9185e166c0dd81f9085a163408484eb0a21160e65586510c9e26fc2f385ed0cc2166c0dd8583185516260ef81bf14c62cd467a905b05be11ac5a68ce90b1226ec93491912516270a2c4c46b05be32ac53190f92496219c2ca8588969b11ac5a68ce912b92d363278651195619842f389592476166c0dd85838c6e1ab42c641df837e298c59a8cf505be11ac2c181df171632ac5c141df837e160c5318b3519ea0b7c2358cdd03be28ba531c709097e1224016922305f528be5208bb9182a30ba0efc1cd05be11ac0ef8a2f0b2a2d32517c11705be1bcc2358a5f195630445d6870f19b6298a0efc46b05be32ac08b8233175a33848f88a630a721b9c0ef8089145d3386655902d15b52eb651a90f1175933768fd89e31956193c328923b0cc2179c91a4c15851a29d604483108b0711ac0df82df166a33d453a86d5241207340a4920b19ba045c67985390b1216542c08583169a28a45d0852d181a0a3404486af0ef239ea2c4c53905be1bcc2358ce10b12481c296869f0da61c1c3878c0d23223052903cb4d0e1e1c1c34f852c99bb11ac16f8a7520b61bcc4f18cab15321654655864f0ca22a6491d86610bce1c3c66e8636966b00a4015920694eb350459a89e393c62a9c53a842d0112126267ad20924ae122492c9032966b350459a4b0580a2028a4e7c35d245d0f0e8168b04837f0f0c67a81bf063a0c7c15089b181ca028a433c6dd0d261b7c7fa850d0c022702432c53b235106fe0df82f5078648941e182f5037e273c16f86ff13624a3c43288672531219623591f110ca4a624e7c3c3037e273c17a9225a5264a2280dc3d307f5350608b901a939f0f0c0df8d41156e33d491289cea53342ec3078617084a0abc017522f850a0dda912c6ff0e221b049178ce103462e3408b9225183d4a5e16e929598da0c8a949d28f005647fa948c1a319c14a3e2f886110c1e0abc20e9033091148be387859521d935060df82df08d619442f3922e936314140e0858c837f06fc4d88be905be11ac65541bf936206fc16f83c319ea11ac65592531322045c8168ade936306fc1e18cf513622f544dd8117205a2c2a530c6d11a8126c64d882df14c14a2e29c928a94c31c442358a60a51713f493652898d1e4a1625f834ea4a710b424a4a6194c2193a91dcaa723e22a924d8c2df08d613f44d8923b19562fa291dcbd523e22f4c328864f0da6179c34886610a5a48d429c86dd17b126c627e81bf05e60b7c1e18cf508d6494c655923b0a7214b429a86af0d3e1b4455f83cd0b0643b43878ba1085a4a0c4e6853b1361) (q (ReplayFast.packedGroup 6 0x2a5460f8c2303764adc32c81a316fe22145168bf5069a4af465086870c9229847f54adf99b64332279c28f157a13cc949809103760a3c2cd8ce90b562a2c57b8ade99bf1bf42084adf951614ec2e64a8da4822a32279caa3051f354c0488ce90b5613cc61281bb0b362efc2e7822903ee13f4042828f0b2113ce0488ce90b5613cc0dd859b25262b7c29d85cd15ef08a482281f495bf173c579822919bd13ce04881bb1aa64ac4583888506ba13cc1bb836f06e20a1485d8612952b4a4c5e84a8da19e03044aa4883898a1222438c0c1019e13a22c1c2df0c9902460488583152a2a349498a7d0a764aa22c1c0910b062af2432c5ab0b95160e6a980912526160c4328a8a8b074a4c53f84ed153a29bc23790050b564a740d192b1110629442c18ff9153614e443849eb8ca61c5e9628a6306de0dc485d40919aa6024438b8c0892a70b1431947178e2e27ac624853909da4b2c0d18bbf200a2b7c2d58953164927ae38b84ed0a1e044c08491570852312496581a30c2a0d6c5df90050b562c9449e855b12a7424c4388c428e2f4a4c5f7409181221c5a472c15921b51c5e5fa87170a7633c47fc850d0a1e10a408988e50dba1b1c3648af70be2156c3098633105f0b34234482d9ff22bea38bd293178909b629f89528123354c048826d0a7613b47fc91570852143c084810d02321c5c41681a3256218541ad9252905b14ec2768fff0dba3fd490492148e2f10a429d85fd13d61c5c0d192b1243a3fd238bc82d105e14ec650841708661e8438b82871fe9220e34886cb0d92192c57f8661237d160e2f691f10d3a0b7c2c14871a5621b4c319852d20b647e2136cc1f174a13b47ff807f039a0ed492b853f1b1e220c583835d0d960e7c1bb837904da0104969485d8ca645b2279cb35003e0de408492d125890a2e3298616812321742799293039a0ed45f4846f143a21d44388af306ba1b2c7fc83790a820ddc145828725a613c4048849690c30eac0d0485da5262e7234bc2c5251d194611a840089e74a4c0e685fd076a218442e8a1317962e4c2378ae706ba1b2c1bc837705160a1c969869709e213cc328871706121e8421a8498a5a7401434e8fff041617bc07892d281230de41bb8287061215ec0788091011d4b4e0d58a210e4118569588779166a185400f92d18e0a4b32967cca114f611bc55b52cd83ea07e407180a4a59732845df846f18914b262768ffea58f1b74349850ca58b4ac43bc8610a58711bc24a52c18552185a95fd2a10c1d4af62fa85f3251d4a8695092b099b710fc66d5123a56219643078611087e415c9474cdba246336c94752bb89da424a95cc6cb0d922baa6a9c65925724ac46a952b98cb206ec95b92a11aa54ade2d386590042026c2288dd0a56b2f442a08912a5670d74365839aa54306dc0d981bb0bea17cc81992a1251d4ac635c85f516694abe1e683cf06de4a7a956c0c707e1496692c929ea5574a241e542f7804a0a0c17b80d0a53f4a7c947481b90364a3a954cff9149d4a9e2f686630c994a9636586d8a54718cc31682c70cf14a862e29180a53f031c17d529d951a29bc7ff8a9ca53749fc1e69299842e07d2949c44923d14a4694483cca51f4a24017928b836e2cd2944c36f06e200ba26cc48b09b214da93fc1f503f2038c1304dd19ba212ba855c11d215608ea934c6c10de60dbc2fa86bca3d313d42d291e8a4c7169409885650a45498629c8522a4af3fe45835253a45e184a531c60f14c6185a928c5a520a713d4829521982124862925c63d0d054906065822520c548ee32c9262a46b1b0432c89d8a44b0b343184d3986ba0de42008109045207d255fc3cd07a20cf455f4a299a7228a2911c089248148761428612a42b1b243658b12a4130a14903c5f10c2547f61a68686a3f72fa429d8e3899bf337c0fa51c98de600bc1b791c8a39b107424650f98d962c7a857c6590c1d414e2b1851a9b13290c6adc28d1a622c7a69cc28d1a622c0267fc65514bd33d64e68b8b183a2ea45204cf3851a37ca1bdc28d06f52b7e1ae8b24810f021c56f81be99c308d42e64b3587a2414c1e647cb82121f2a1bdc37b166a181a66fc109205933762fa8cdb852e18423e5c7cb0db9334e3648ccc995f1b245db4c158bea0a6c3084bad8a4210a46f94ba9811232ba5cbc6d30d79021e26b808709ee165c2a68b9697431b1c36e4b978a362e0e20e91fe966b10a4084852093c329c404489e095bf2c9c0434aa78aca1472536d02d1ff2042429c851c9463165c27b805900aa148250bcadf142d1ebe21691568eab1d543d749e39a720dda4c8cab7148631244c88c1e93b31bcc80349c38d921b2c58c4995851a34c459249918a7625761468ff492ab0fc48314953822633ca4a5c53b15f9252617d83ca928b0a348104751a05a2c92373c11111bd193e34f86a30c59021e04384d7037d160e1ad83d0837f12fc245411b8d5e1ae43164087837e046c67480870b06194c4cc8657128e0a3459a4583837e021c08d86550ca6160c23589528b07195c50e41bf8236195c32a8ce9010e276c5368955011219541478a6c810f046c32a86530cae11ac6748087037e26ec4ae894b0dce26420dfc6550ca6195c38281bf13c6045c8a6864e837f2ea455385831461021e23581bf010e1ffc08d865319d2270404389c3037d16063a887ae810f) (ReplayFast.packedGroup 6 0x26a1fcc1a303e908de2a78d0a832b169c67f409b8122026c11b83f9170a2fe45d78c31032a219c61a419588de28dc3688195069a125c2ae906b010a2f6c832840125921bfc940473f9b122ada333c6d120f916b623787fe89e7144c8e98109050a0e2a1fcc237180a0fe42798a11148611bc24a8429085a494450e44f389e6356c55b44f389e60a346988df308522b948e9925117e913ce53d846f092a1ffc214925115150fe604d8c05144a0ea654b828d1a622bea11bc0910de6169c67f83a9186a0ea404885a70922026c60284f3170a2fe483583b5186228dc5568bdb069a08dc2bc81a31a722c4211bc4ed069a225444885af0b5a47f43338401046e17248d7850f21c245941fc8d2b1942192418744f3875202445c28195946e065449543a98de6169c67f809b09e6301c52383a915760a346988b2287530da41d4873f127624745f64c998ab21bb2611c11306f930163688559074e1bb2279c6d1179613ca5dec55d0da22ef25faca8b16eb0a346988af289e72dd404d8bf509e6301446889e9164e3fb450e4c0589e62dd40ca88df13d70a3469888f289e7026c2d38b7517ea0da439f89eb09e6234439f8a1d0a7a08d42ac83a7070e078479e49eb86d246641148235122613b44f5857903460f440fb82df17ff021418749eb8b9227aa5faca25032a245a5bac6d116ea2f2e2ae8bbd87621bb25bac09b16ea24045de8a6b164e3fb45b84bbd92020da439f8b71123b24747fd4b1f8852181a56fc1f524fe032c10b906281371afc0dd859b01361b4467484fd0b8617042c88a6109120da41b88021083a255496690530182051c052855d03ee298e0bb85328137166c0dd86bf0da233a427e85c3192e44d42418a612512026c4aa812d1b0a07da530c6f31c4e2cd2096c12d013607e252fc5eb0c9916ce26585b293d7143c48ec1091ae1236e1468376914741ac46d4859822640b2414c28d23a51a5e21690e889e70da43bc83a70d4110fe214914a880b07d40fb828f809e051a11cc4612295024604881bb047213cc52f8239012213cc0dd859b252633a4920828f1a961aec35783710b2213142448021259a051c2ae853302f61bb2147d29319d213cc0dd92b10b361b0437986d1075e13f42e086bd0b220dc41474239880a02441b481bb0ef2478c1e8833d0d421b0411c8ce924820fc2202c09103760da459a8025087d08e62cd81bb0de60f9c202840321da433c06191f7047242a2328cff910651856805890e832b0d343284091905218540ca86d501221a5c442891c8d2f4a4c30a81950daa02441b48bd118461a5c8418b7e8d2f28b460f834d14c2068c80d91e28c2b185426b8615246a065436a809106d2420c38a4615832a4a4c8fd9293032a1b5404883690c2a194c48e92c5034621e442c92c910e5185694981950c2a2f1429d882c8c2b4a4c0ca86d501220da41588615173a21cc23792bd1146125230ac369210614ec1b486150d2e3fe4572469788de2b7c34b83690e2f0e946b346978a76430c34b871719de234238bd1fd19de19848df89308d2f0da415886c10de6214c5c486d30d7a18cc27f86968c2b13b45de915708524b2430a850e832b1c5c604819514c62a5a38bc71713d602441b4908295ef0e8c6b349eb9ce61c5e38b8829888a4adc32c92be8e2f4a4c38b8091172222bc5248bef2596068c8f189eb07a6378c6254717832a4a4c38b8a6315151c5e0ca8a6310524b3c1cc81a30dfa1c5a56fc36905624a8254ac53d19c1298e1b48a62923b0da415892bd0ca627ac8a5891d0c212a36262848a94c70e9c65f491d836e46aa451c4290dd30a9c309443f86d2196496281b705624af43078611087e0a72343d0950f51185608481a30c29190e017929f018e0fc43b842b182720ac41c5428f891200840a392cc832b0dd41478e7303291146966822b80a607e20cac4f3252608ac2cd81bb19d24ac4920913508a2352c35d86af06e21644262871709121bf45468021083a1ba4832819517964b32115c4f3252608ac32185f10d9e2b7c3438afb178a0d746988379050a044c30889170dfa0ec437446878be21a1c237849508522a54866468795ca34c41428a950c21190e57b822b2526190c6c7868709da228c6208bb7147a2e2458c92c9069a068c9588bf4914724741ae88a2923b424c451cb231aa62b92343cc0717fe28945ba866323f9190e32c92b714c606cc2228d010c1e496435c92bd255a0f2a30dc2cb0c6508ae48e84f30daa4a4c2fe88670c3618642f88be9171a290c4518c47180a2c7c1a686890d0e2fd420083fb0c86068c11b822b07b21f0464c8ca095bf13cc36785f10cb24adc56f461b90ce4a4c5f48b8d1486311c61e8c05163e0d3436684ed0d121a1c30d91bc94c719645314d8f973a2f145f18bed1aa711bc8614d4b87a2352c1e64d118cc61a161a6868499b711343094bcb9b7e184a48ec4f31ce624749588b7f145a2f2c611834d160e2fd61ae8d3108020de414282290212184438281f497974ac432992c50c220d6c9174af790ce13ca531ca6308a210fc06280c707e24aba52fd13508a3196453184512245247627992930376297c3869235123a2f440d18a60923b1c345e58b0106ba3444828891c94bf06ec0d1929314be307c5308bd0952b1bf41cc4a61974a4b245fa4a5f89e61bcc32c85a714be))) (q (ReplayFast.packedGroup 6 0x169418885391a16146c89b813b08724a2217bc5ed0c99026e17b8091069a169404d812d09ea41ac188854111d229b446b4311812204b40c6809a85ef0bdc188834c85ef026c096809106f61aec1b482f70b4a41ac2d7437b813604b4048834d0b4a13d4835837b0b5f2ab40c68a6d0a8223a21bdc34d027a0e2c27a85a50a4241ac56f81b31a1614e43618a4701361bcc3218ba1083d0d3604d812d01220bde0c6853b17b50b862a0890a831b3fe4588409b812204b404d8c36825b04b417b8369031a28a454e418d825a0bdc1b8836f0d7606342d282e10a72147428d813b08520dec679880f06990dee0c682f70d76169417085390a3a04ec28d812d06d20dbc21c881a85c30b840c685a505ee0d6c46342e185ee0da40968c0511950636170818d025a0dec0968a2c86f7228c44842e1825a0bdc1b48aa2831b063492b812d85ee0dc41b786bb013604b417085a506f614e428e851b026204ec2d7854108721fa494445af91420d321bdc2f7025a0dec2d7835b06ee0a3441645af86f604b404d8a4105c2169417b86bb163d0dee09682f706d2026c52b8ab485c304b417b8369031a0b8429d8a1715090b860968e39031904b617b835b0d76232c09682e106f62472170c12d11960b8429d8b7514390b8609688cb05ee0d6c46d88ac825b0bdc1b8836f0d5e1aec2d78857025a232c17b836912a6092c17087fe92a7232c17b83691785136654684d8923b41ac4a9412d91960bdc35d812d0b4a41ac48e8b1f12a722b42a088d0923b0da41b8836f0d5e1aec8d488578b4a14e489b851d0a3604ec1a6c439005d04b617b812d119616bc42b8a25069a287242bc5af05ee0d6c46d45af85ee0da446585af0a762a2a2d7c5af151504b61b488570259245612582e09197232c0c682f706b61aec04d8a4906f716942f5837a91a714e42e848cb85ee0da404d8abc90af41ac2d2837106de1aec42b81bb0b22170c56f89550276031c060802f04c2120c05281f6918f153493b8d0a8f971b4c35e830d8bee471a17bc30d05ee1f2a451c28d12391f2e5168a2f160d17e62fc89528e7f06ec1e6430d8e7e0bdc1868aa30b4a14e4653430d8e7e0c3417b8bd1154614fc38b89228e7f0c3417b9256862304f4188430d85ee026c55082f70136063460e813d07160a142d2873e85ef231c5fa87cb0a820bdc18688a3145e41ac47648c797ea1f2c2a082f7061a1694463906b11a1231e29c828d06fa37cc0848af6914741ac465482d9ff227d23e5c30d0b4a0bdc5fa87cb0b590bde5fa8995105a150417b88a324a90bde5fa882d0a8214e417b8995061a169483584f50a362c9c21492c311a520b65fa899523510bde5fa895d05ee0c342d2906b09ea27bc41685390a82146c4638915085233ca416c95d05ee20b45fa49ef932a257417b830d20d623545fa900b149d2776388840a92bb2fd4186895d20d6277453189ef2016231a531c4f50b4a2c7a4aec30d17ea2654835895d13bb215c0dd8a6292bb277446a854112b92c7e1468b1e97eb06342d2809b132a2af427a8b1f051a29225d6c5ab0b992c7e1be837702121a6458f852095ef10a42914a638b86352a4cac9910619190e14a82a50c85264609e89458b4a16b239fc4f5175916b62a68d0a89e70a54152802e87ff17dc319430d831a0ffc18684f30e7e14ec45685ad128a4a9452d45ad915a18fc4c8828d145e474c2d64991952e2aec3d784d714f522b67fc89fa861b0ffc186818d09e614ec45684ed074242441c348ad95ee245c8058afa89e70bdc18643ff861a063450e8bf515ee244c57985410d960ffc36c4473850a41321ffc63f17da41341d08779070e078467b430d831a026c18684730a7613cc4c883ff069a1ebc53d84d70fff47b455d43ff944a0ffc54b45afa3523fe41ff89fa89e711cc29d8e390a761b7c31f84f31ff216b657284d7164515ee1f88579868a0d043184473943a2fd4579900b0e2e244a0c6c09b0122063461b42f783760f443bc8b3520b606ec1e88281005a0f341f3859b19d213f42e0859105ee417424442e1875633da0c6c09b1492026c1708995157904b62cd81bb0d761abc1b88d050b2217042e18955018e03043ff812d0912008496680a503ee063453142e181360b84612430d8376352c9208ce885c32ffc170830d013630241b48d5b06230e841c3430d86d234e2170c09b1492026c5ff8b25189233bc6a991e30ee2068c16f8369039a22b44588b91181216b42bd84730af216bc17083d91ab60e2c1428311061a37cc06c803f225d356e084812f1ff624f26a9ccef07a60b865c88c090b5a2efc17084d7189533be1b481bb0b36478c1e88d4b07a60b7c920858f08d632ac6774d3983761de48264bff81362fba4ced05b05ad0ffe146914d133a3fd21a6c53b1fea455c30086de85c30d3417083fe92bb257495442e18b4e0d34276822905c11a2603d84688aef320c0d042e18aee0b843444577845213b42e485790aee47f40d1864917fe07da170c50f0a1a042430082e1237534ae36e86910c0913ce21684f29a03198452f4cff859618c2677cb8b07fa08d438b8934980b3fe4528491d9be6142c1be409b923a026c0488c12923b026c5168c05013624745838d311545291e014928a923b0a345514891945e2b9a096c59b0376120c09692888fff0984202409b9ce6) (q (ReplayFast.packedGroup 6 0x4abe1119010a4ff49fc10a81f4a093012482451158092051a615cc0b17a614ec6154c9d8c3e44543c1875b0c81004664e845f00221e7e00b879ea55b4ab45bf8901045e2632956d2ad136e08b449152ad846a08cc45f4755883a220a335c7550cd54aa63298d28a367017402f839ea32b46548d952a58dfa0c72950c6570639281e1cf927700ba281a94fc13707194a7606e913d00dd0e3e02c838f05654a6e29c8ff8a0ef14b4299822320ed4a3e02c82b299331b4464c528b97ea00bc09183869a5718fc6955281826e159428f527787360e7c106815094271aec35785309193284c464853b118928ae50d8a2b0a7a233a509c5410a7e284a92cc0e700f6096a92bcff70a35495623382dca4a71c4442e868f0c2e130c33e834324a3118c16b52418a0214ca91ac711081d451e3789146a06340c42964d43893e350a31ac6570c693f06313861f1f81479619491e4a45f320c296521f85e6024290ec1ef0e0d1c8620b80450e41411601a80f1039e036c0d6904500d94856107919ea41312e4563411f8eb2425408f51fd8966106422b51fb8b92081423a51f981fe34fa8fbc0a3004212228e5c2150302096a6d2c0351b49101e2038706a26b10542858430999b039425f849f014600842434aa78b2e472a439cf7b072a3eda39fc0670c61098e368873f10e6098c4428aa7115e150429d853901920314011801b0da637e42e28ccd02821d2c3f04ccd80ca018c011801b033205246a3889b08922e868c8889290e7221455388af0a8221cc83587f2954f2e8489a88ae908f12ec13387a4902b16940988aa6900330fc03647d98892452a39fc6d10e7e1f6441286d1107e0d742a692770e951f6639f86d30d5a032406287d9100220f42a68df90b8a165c53648018e7e1b4c3ec80c9018a15346fc85c51a8e112440085970d5a29b2400d19110751f6644280c9018a207c3ec85511bf217146a38449232220723ecc81520161f6239fc6d10d8e221439f88251a3a206239fcccd110a1cfc40086c700ca018c8fc8847033e47da8fcc6c700ca018c011801b23ee092c0a48847033947de68e87e0908f1b1c68e83ab0fc12006442873f0d8e402239fc0c9018a33346fc85c50da21abc44280bd00ca018c43691f710021fb4089853d1b12211c7738dd90e7e096a400c6d1107e0d7403280630332092c8278800a3ef01940318023003605240a3824b0756067a666c6d1199a209441f886d0ab621643f6484785d2211a666c6c7199936766ce806ea3db0d741cf51c786ca0f541cd51bb8cae34a28d7c0a3064546ae32990cd889243328d4c2250f8a18d41f951a582c24692451c59b1145466632d886295870894561403d81b200f24f7c59b13dd305632d8c149a8f165c6a347c982ca1f228bbcc8508ad1e9631387a5066d001e3bf873100da001c38f4ef99df20242897c29f05b9449e151916ca247183c66e90baa1ff0db41c350cf81d6457a861c2f3079d42a62b08bb0a12304442874e6d9dce39b40b18f0aa107032c0668678a0fb0d0c34750638d5a1abc083505da51200bc09081b70a023d52070c0e1014911062f984410c1d27d62cd89f4a0a7155c8b55045a1c21cb2819c62b0d79406e1298c78955f194c36086110d622aba4fac9f50b2231a410f80d099d34a24674500581d20b6a674c5a51fee33a40174ffba33618bc7f5c67106013e9e10981ca9f2707ec0fb80f91b7d3e2e02b81469ec333bc0174d159a2a2e427aec4ff084d3d560ab8106972715045c94f099e12396c8938e4c9df31bcc5574ecd860a0fea759c6d3243d3aa67c98fa7060e3aca752c22507993a7e74f8f8b1d520c247ac4e9f9d3e0c141858ea49d3f3a7c1838f549d8704bc13049ef837227ba72bcead06163d72727c369070d38e610d80ff02b9389e10e81ca9b9b0b9c8c54d8f883a00ba6c4cd891d9a393c0b38ec29b13361472b816d1df136160b081631cb9299653289e69ae3108c24348918d761ae44484c3da00a30f26add1311bf1354e35c86ab22d6359c1c3852d0446049c0ae4d39868a19f2602cc05149134565b283d5164933be2cd8cee9a0b14040834cef8a0a06e46778cf391061642677c59b13ea163424481b9206506d60da858c99d32b7c09481b7020e07d40c1929a983b3e9c7b083051f25299653282e71569301662482e716c92ffe30886b90be617d41c58bfb824e00ba5fac36b06da00ba5e1c9c30db92dd629585250d792d7e27e89f49663017c8bb4b1f86860b2250bca1724fd2bde862838b06d600ba439c873115e14ec4424adf8b4a3fdc01781290a392abe2d08d14953b2d046b58a8a950b04bc1c64a639f6e3e9c1fb8f3c94af0f5447c4a4f9cd23b8c0b68f34948f01846e64a2981f603f435e40c381860334130424984922d7a50bc21903e927d62cd858a93df14142c64995844a0fc24aec3e5166125562d090ea92a7006c013806308aa11a248ec3ad0dd5236e65c8770919714cc5fd852c918f1b2c59148ad8c7618fc55748a383761642450c0c1017e0fc2448c4272511215e4e186d8905b0e8467b481b8852203e2a984688fff13cc1c247e989fe43fc213464389c202422d7ca45051a2ae226ec4d5012113360d9924086f70a14303434d89ba133406843118b4a1472096c2b5029a0e7a04dc4f514d9024609680911826026c35786bb069a) (ReplayFast.packedGroup 6 0x1254046414f80f6053c0af853902121a7c3528bcf20ee14cc0c092391bba31ac01a80710e561cb4868909523fa37849858ca3011e345c98191f8a61713146a1523980f615dc91c8035190148e629c86a50d3e14cc0c0807b247231aa981c703260548e629c8577029e2f3c285815f00e21cac8689238a6130b24169422b8e061b04361841d221a11542c3822aa6073b2c0fc52399c1e274470e80eb09d247f424e8e28a37b08348cf50778a7215dc34f86a50a6206046f54bcf8bb62a02550c9c30db52a0629c8a698d3e1a94296414f8aee13940af807b190200d4038872b21e62a040a78aa10a7229a2550c1fd042a467c681414f82be1bec380868f067e0d0c1a28dad1b1a0b6c700814f0302340a540c15f0aee01ec640803500e21ccc883853909a2139433f81090df61c040cc8d4900ca2a040688dcf0d1e1e2c1a28e00950314e40848159033115de29c86c10d7e1b142bb86cd05c22a845e78a8126052f3e36086bf0d862bc2550c5390d9a0b842709077179e1afc362853d02262a8283bc6bf12792f3e35f86c317dd2f2634f86a5043208542984a69979e134406842e18d820b8429f8bc909c229a44928be18c7a249a5e4c53f0a76246c31d891885c31b04361923909c22c5c31d82e1178d2c5e5e4854112190e7e0b2839e95032a0455586391571246e29d853f123526864d0811312c129a691c863f0c7629a248fc53b0a7e247a578cbd917d618e45f04a818d821afc9818113127218e44944a698a7e24b2366cbcf0d821a8c34f86c30d4a18b431985330a5a0d0c11184c902ba007401580d100f211a42d984548aef1a8c34f85770d9a0b1c31946cd8aee1afc3668c4314d21b045408c2d156b18fc6204a8180f61bec36187010d8a1384347834305ae0a145408d3115052a0629d8d31153529a636086bf0d862bac58b8b090a7618fc57f84e116291b3608485770a7201ec83b86fb0d7e1b0c3808a81261218e453486cd16422bc426b868f15c60d0c16b930f163929a6060807b02121a9c37d8701039a29a427084d70d1e0cfc1a2834307960b6c16b83ab04be06646328b0519191b3636693090bd21afc36186c5156a26848de8960956b01ec2bb8109261218e429c86fb0d7e1b0c38086c5261a4c2c5448ab909ae1a3c53c834325d22ad4987c28523a54c2e084853900f64c343668577261218e42f4930b0df61afc361870106861a3c5f591bd8a1246f2986c24b10c14c2e35f86c5139e4ba2984c6c10d7e30da540c07b0d8218ec31e8a810a764c242708c34a6131b046094a818d821a9c37d86c30e021b1491c8a810d1e0cfc1a2834307960b5c59b8b6f850a35aa2bbc53913a22dbc2bb52398d821b0c91c93078c7a18fc5e952398d821b0c8b8cbd70c762f7a83bc69f0d4a0564298821903312dbe29c89d1179e042434f86c30d4a14cc0ac917120ee3ff45b7863f24724c164d9853b133d48e636292390a76045c54f52398d862fb25b7c6c10d862dbc5ed86c10d8a14ec08b8a9896df1b0436189990a7626b24e8c69f0d4a1304296457780f614e45e781090d821afc36186c50aee2f645558117137e09240cc815922e115de29c8577179e0424351869f0d7e1a94299852d02b213048b891bf20ee2dba2bbc539179e15dc4e84bcf8d3e1a94032853293a314e44e84b6f938e29a635f86c30d8a29a431c8beb022e2ae2534c6bf0d861b145f081171561274634f86a50a5a1304352869f20ee19ea4e3c9c70c7227422bbc07b0a720424351869f0d7e1b14352918d0a6614b426181590b5645c42bb8bcf12c23ff491c8aa08aef042435f86c516de4c1408b857714d145c61249170a60b262c2bbc3ab0aed2dbe37d86bf0d862dbc6418cbc979f14e4352869f0a66056403d84c30d4646340af81090d7e1b0c8679171260a26842a381150e8e03447fe873101a62f3c036823318b14c1608486a3231a130c8679171022e1afc4ea51718e0645c40fd53038d7e1b14497811315614c0633890cea5ff19c43475135808644d297ec3a113b94bee07c8d3ea5f317ac8de47438d861d0a97bca29005d4bd614690dca5e70bd41e840a9809e02a2978c2b5140d4bbe15192ed8cb61842975c0e704b54ba616a82d700f60eca752c21f1d4935c627e8d70a5cf016c06e83270f2d1eee1fb832b0f7547be8f7873ca5cb18fc4dc52e38d861bc42cb8706a15703bc10090aaa4af169492b40e1808e0382970c0511a694b7e27a8d0b0a36015c5fe52dda04a16742a592db80ae146a893c65b224d481602a8727028207041e64f1f89924b3a74bd2051e3e3a5a96cc6590c2d4b5e07c80fd0b194b562d28520a5a70cfc867520583aa3a5a8a4cfb30c423dca8a2c335057d3f9e8a291e09fbf037c25c80108f4f188419a87a69f131b4c2fc83ff005d3e1e25d92049f0b00e420b84932292342606a806e992332447c38fdf0c4e3f9a648cc911f0a18747c44c918c42187c7f04c8d992234240ea8c8c9923074c0e78c909d2f3a6c0e78e968f4b09ac25d87a49e3f074c78f52d187061042967c3450cf144b6896817302ce3c2a965c0290281022e019808aa58b0fcc1a082d6a57f03d40d642f984fe0be295ec307064e0d428f7d1ef06a12ff607b8bfca56f1064259845e8387087c0e142e384d20c14171475782c23a0a3a0c7570e814ac6073821504c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10642b9845f22e61ea473f90e11fcf44041da830093ff008c15f80d1266e008c15f80d101a6040c0808029059203fc73b8181190e32243148e930976186403f845d0e5d1e9e07580e91cf238f40b391f283030604749832d1d010606192802903020c0473f83271d0106061928023030200ac00e80291912321c9448501059218a6314903283034cb473e40b5816a0602323c0db02e601b219ac18321c50afe7408e91066a38f43d58e791fce39f40fe832901be118c7448e870c42105400889ff057d0cd67488fe71cfa191c19a80db1cf2085473a82171d0a3a2415ec3950c421e9c00b82bc866b191c7f38e7d03fa3a243108011066a3a1499d9341216e47ca99dc217044239e40b38e74a60709fc18046478166191c9818e8e8c8f3f9c73e81fd0446089410c8e750c8e3a1215fc0b91fce39f431084b9057e3a3c11182251cea0e5474246478c8e39e27f3c1fd1fce39e43d582130432085c71e8e771d1e3a1403f8e8305963a0473d80dd06564cea981c4b91d113f9e7f3930303fa059c06d8e751d06088410d822305963a1473b8e8f1cf63a04195807f267700dc74484b91bdd4c0e9818e80a673037c06e8e790f5638f2981c0cb1d060b3c1658e3d1cf64cf4399910726863a1499c8e75042a39e48ef83551cfe0c0c98153399d060b3c9a1933b1d1e4cfc87993391cf2084c6d5919ca6874cfc879934183fa088410e8e751b56054299fc72b267a3f9a8d1c32d23454cf64058e80a677089410c93391cf11d263a487ac9fcf3f9c71e533981963a048f7ce3d1d0a0fdc19580db030a39ec8f78303060a39fc981c27905f5468e3408356a2ef02e405883250832468c30c86751cf600dc8bb51a38162324c01b93328b033a1c20a85808f571eac7f3c2cf1d051eae3d58e7d1d22039c03184631d0e130c74484151fce39fc86b833f1d0a320c1cb8e8f1cea12e41ca87a69fcf39f47488e890c42118c7438fe7065d1eae2318e911cfa3a4c8d184710f55468e74886811d011eae73d930319390b06106805d072a1eac8a18393214e004c16047ab801a003c3d5423fa34608fa99bc0e91c79468e0af816702ba39d23e6c327060a47bc3e691a2a66b03ac73c53339d060b2c73d533188e239ea997c20306561d72996c3291d01362e20f8d8aa65718847484d83860a0d4a2c0c61d2606360c2c08640a2e71874324847ca23f02048b94dd99cfe0fbc73b4c7188be2e0e00b83368f4b3a1c3c4c49d170511c61688e8288bb0604741418585963a0a0c0c1851cf211c40c080ff1cee08247428403114237620c2c1fd03fe08141018e771d1e3a1471c815f030a38f4744845d1c622d6488f445d881a39fc71c87890f26117473e834105960eac73d8e8107d209a418283b5234511762068e7f1d1238e40c28e3d02be019422e8e9316561f141fa8e8106ae19fc62f445d8f4a11740048c70a653189c20a84bb08bd4c9e02a81429d8b14fc2a08bc6979f195c5e74b6996ee14ec5b44e979d2e3b125c4cb5516b6464468a4b5b97122d6c1ea8b1896ab2c445c283d516a9295e4798a5712014c9633a82dc9cb73cf472d816b1ded4c8e5b88b7f0a762e4275fca49145a14ec50e41df927a24c449581df11e537960b5817102e63afa38ec0db0e3908ae667822b1bc928ae4fc89dba05a279a464c8c9145524fe3738912918b05640ce48b3916623144a38113127d2316087811113b522ce46288b3022e23020dac59b03694c8620a8d829b1b38ec70e86271b19016602c84549a2f014c36086c31a2d364602b81489a2f107468b4d819b02187c3108e209b03364430e8d80a63f053c628531d9d4a021a919c01508ad266e1e8821d0795256e45c899b0226256a0e3c21f0afe071a373d2330dce258a4f8ca5113e20a3457e4b4195e62d041ea8b70a63713cc1c450178bda405a98cc4f5172d1a6634c81090c0e4c5e2148d22a62b169c0fb531387aa38aa988c22d03b14c3e153885c9a3716742af8d1aa457196c915530b8abe2ec28adc44918a93b4e18483071da5401e32e9006a11b1c248464e619e6a059c7834e4582c63b8a721d15b1d5d38fe7218e611c7e0c147224e61860e0c2473051e78d5e479a981ce7b0c023a1a733c4f50a9614ca72fc1d10475390e7218e5f0616399a376c6d10dd948e614f8a84992f04940ab85510339070e0158503192e070c2c541c183820bd495541c1805e07049484bcf853e0c721b1c36302160de2497c55b1a19235e31d892c8d9b22b4552863d155115de86887b6829f48e42bb814f0a16235c089892f0a721b0449586cd232224c2038c07107c647f2497c6bf0a721b0449486cd219224ba46bc5390d821afc36288d715561b348648ab091af1b1429c86c10a7e2f3c46b52398a72053c2bb86bf0d861b345f18e0317dd41de12985e4979f1b1435f88dd0d9a464446c422b8aee37aa0a7c14f04562f3a693c3e300e108ae03d8539045607346464d1789421152646c46913a3039425382f08457057c2bb807b190200d403887310e8a1cac8688539021232344e88e1d08d203948fe84a71c5208ac1784bcf80f6057c2bb8c81006a01c45e7872b21a238a48fe8e1c991b38d48fd8d48979f11ac0a781090e0607ec03d853903321a7c3528bcf23f214b25e7c15f006a01c4396909522ca053c2bb8c8d1a4e03c44c28cb501aa) (ReplayFast.packedGroup 6 0x1ba0c8c27b059106060c3815c800f39e471e80071d0206040b380b3016e017415f80671cfa3a243ba84b31d0a3a2c8f987c50e620fd40c883f30e8a36ac73b83b5047e171c15d40079cf238f474080071cfa06c471e8181091d06c673c8e3d000e39f40c0823105823b2c0d842c1857e06046d58e7712ee0aea118c14d09620afc2ea834d09ce25fc3158e8909663a2c6b88532800f06040b380b3016e02e402e82bf0eea3a143e283f307ea0ed41188dab1cee0aec2e384e7047e25fc3a28619000d0aee05b91db0ade46e43bb423180ba06440d8ce8b09663a220c8cecb203634fa0c0c343068a39f43ba8e8480bb00ac74481b11cee017425884b909663a3c7458587090e1354765405d8662017473e8e89046239d40c08191066e0aec749862705823a1419e8e7f065e1e0c3d88e2326523a2c8078e868577017473e82311cea06040768345067e3a1473f820d072a353a0c8c05d1cfa0aec74781b11cee08c473a818101da161c7458083066e0d6474983451d0a08340c84359866e06c473b82bb1d1e161c745856f00ba39f474482311cea060431382c108fa3a14324833d1cfd0176198833b1cfe02040c08e81267208c473a805d06823a141069143221e03b41ac8e791b261ddc3ab82cf1c790d663d58e3d06623a0499c82311cea0d04742820d067639fc04080c105763a3c0d88e77030203b46c9815f1b9208f40dc901286630aec7478331046239d401182bf1906130473c80d1040203a471e81671d120604523433180460afc06983ec85770aec73e82311cea083c74481811d023a0c99c82cf059638f473d803700de1cd41988def0f6218648ae42bb85763a02008c62700210aee99c82311cea083c744818104d74cac00841b184d63a1474081b100460afc11881a3005600741f992891a0909ae74081b126720aec73e82311cea0d641188e7500460afc25880d101d203ac71e87751cf106c699c83df1d260aec73e82310346418c73a82071d12060407682bf068a0cfc7428e7f072a0eec1358393036212e42b78e8f21b6140488243df866e3a2425d82bb1cfa189c1188e75040e01fc02e81810f0a1d3485f87b118e10aee15d8337a6723a0215dc2bb066e08c473a820700fe3a240c083df1d263a0c1678e911c7a187439743df857600a458f43379d1200a425d8b1f1d250aee0d18231066e068c1ef83410afa08c473a820701da008c15f84c3219e034473c87a701d21cac15d8e3c8afb08c46448336872708c473a807f040e03b40c0839287bf068c1188e7500460afc19b834307be12c406880eb01d239e47408e3d091f059c8f743df8462068c19b8343191218641188e75040e01fc74481811d060b3c3978e3c866f418c08d862d0d6e041a198c1810cd239fc0408dee85c731fc743426b8eca429c13582b9872a0ae2118ce8904620b8c74983431cfa0cfc73f826b03020cc4995871e866308c41718e93068639f402f80ff1cee0d14742833f1cfe0eec7409339066e033c03f818101da00ac3bd90a721c24cdc8a142e39d023a241ef8e7d05c638f402d80ff1cee08c41a08e85067639fc99c8337018201fc0c080ed057e12ec3c28331220e073424783f507ee39e45c78e82891f4ce48d18e9085c703fc73b823107be39f41a08e85067639fc1dd8e850f5639e41fb933905c60b3473d43dfa0664ce419b805f01fe39dc03f81810f3d0cde11880c101fe39dc0c08023015e082c0ff82091d1e39e47428b2b0f560d047498e3d1cfa3e1c744423180460afc11880d1266a0f7c749903301fe39dc0ff89ff1cfa017c07f8e7700fe060401182bf04620344069879714420cdc74585b51d0a03b401583f3076a06c422ec56f091d0cde74483df1d2627fc73e8627066d0f7e11885b51d0a040c07f802b190e34e433c86191d120cdc74590b7091e45442be91a8866f008c15f823101a2034c4ff8e7d01fe39dc0c084b3002207fc73c87ab0f1a38f2118ce8913fe39f4118845d1cfe12c402f80ff1cee01fc0c083371d2613242638e8f1d16082c1ef433784d612c407f8e7703020cdc3138783223e1ec410587951d1e10642628e8a846327fc07f81031912130425f8593046238f406e8e80846339dc25f8e8b09823a3c2b98e930f5607cc31887ab1cf239f47448627134e08c42678bf288bb12c40c0845d096227fc73e805f01fe39dc03f81810f2e1e148a18a21217e38c43a48e931d12189c5c187958962117a3a4c0ed005213242638e8f1fce3a2a2dac0ff1cee0404076802907a616d43ca8a210e92132426391011d1d1d263ca8a210b6a322407f8e7707a627fc73e8101005245cc30c8e890e9208240c080ed00560eec88f9337836212cc2b7848f1d1545ce33e85b4a2033a2c88083bb0e9142de24784890b3216323cac1010b6a03fc73b820900fe06044ff8e7d00be32243cb8023057e12c406887950efe0f4c01480eb1cf23a041fb83570cfe19ec30c832f0e91322601182bf01a6457a2dac0ff1cee27fc73e8023057e3a4c85b80d301a2130425f8e891d1e3a2c2b985b48e93322473f45b59c461d242da50b79d2603fc73b820913fe39f402f807f030240cc3cfd1431c623a24313879f08bd40ce25d8e8899130f3418049ff9d12321c6448103020200a416486291d26186407f8e7713fe12ec0768029097e13047458e8f1d22)) (q (ReplayFast.packedGroup 6 0x4352542c4c3002d29f61a182da948f1b4c95184c3237d11f6361847c93a725e433483ca834f301c0d389d2856f310c62586631891083e7308e6882a70354019806d0e5643cc868807d00b6083c25c919d21de00540a982b708bd06d62e181b4944307c477f49ff8986277467b80eb002d26c62d1851a934f14cc07b88ca932f3cb477e81671cc525e61a082c892ef08741f8495b825e24ba3a0c12f034118a601f84310e8202322bec0610af909f6315862904fa0dca4abc4c90cf1227644e81f7044a0d144ab90db03760fca4abc3450992138433c491b899234e2486c201047522762cd85a123b51f360b690448f8b111496c47bb803e00a40a14511818214423d5c139024e0c323d3c3831b7d1e964ad87a50222045c46c47a5921a043c54147638a8a1edc3b190d10ede115c05b80b3047515de25c85c908ae15dc2a2479f8f521cb422b80b300d91e6e8fd8c3f0c8d1e660788da48f2f12d46e1479583ee013c0fa478d80aa01440fc4783990a47f23bfc2e7254d1dee07e92868eef0e942ce81370a3a1aec27c84fb26351dd61a78d3907951d5e30785f31ba11d2632b92e28e5f03e40e24729809e26c238ec0f904260712387c0e30bab013c05145b5a55a097479e45818ab614ca2bfc02d05fd15f699084bb0e51139e3848f14891f0e9454244878f72184a23ec70f1ab111c632b921a87db04e400743dfa24633743dc90bb25810f1e30986b907150ed62f88cda87271b2c57d43598bee18b219bc65d06450cc62a9853485df0bbc088811312bd0bbe4cf810f150d0afe15f8997021e29f215fc1110226255a15dc4bf21950ae648d8b16855b1314709400980123aac75083051d4d09be37e840a82d739b40b58ec102e239520b5c16b02ca3932135d12d1cb509962a88d0a84630db409382ac841b112428f86b7229506c61d2912e830b1aac3568cfc81a7169428e846125a902e6155813f071502d637f86fd08f612ba02ec2631ab5005e1a28d9a802712848e6401181be0aea006c1d50f7500260048f8d06123d6a004c30b060e3d5a003c49f240234d2001c00d1cfa005c73a82651c7a001c73c8167000602e400480d31d020c9c73f8e890cd245dc30c8e8b18ee1e92006d32d0005001e07580088007000c74480171cea002413284bb097203ac74980071d1d000e00180171cea00241328e3d001a059c7418d971cf1003e1b4838a801b005c73a800f0022002400780130e56444400b8e75040e39dc001800d1cfa3a0406980c104ca38f402e82bf030a39fc05a9332830b385c12783ee816b09a43e6400f8006003473e800f1d02002406982651c7a016c8778031007200dc05a8e86801f020403f8e7f1cee0f1c8cd400d802e39d400482651c7a00340b39334801b000c00b8e750012034c1328e3d00b600341fa80130e561cc400787451cf2080438e875d02ab01fc0ee400f88063a0a006c003002e39d4004800d001e080499a40138012034c13291f31c79003e74080171cea09945988e3c801b020403f8dd880073a0400480d304ca38f402d80171cea3a1410680032286429c887800d1cfa0e5415c801302a9003600b8e751d0a08341328e3d00b6002406980030eba1cac0068e87001e00c401b80b59cf609c400480c1017a099471e805d059218646c78e8b0f363a22007c0171cea3a1410682651c7a016c00480d300061d7439580b4801b099471e80390169000e74280171cea000c007800d1cf602d439590e50572061473e400d80124cd41328e3d001a005c73a800901a6059c13740b584ca38f40d88008802f3a2474080b51cfa0ca4118872b21a24394995871f002e116a118c2651c7a0024069805d057e05740af91f2816b017415f815d1d12057c00480d304ca38f44bc815f1d02002406982651c7a434474182cb23fa39ec745873d046218648f087a48023080473c40099d12004405b80088023099471e8e81267202d473e832905dd0026008806504d612cc0048e8a84d73a0405a8e7d06524ce41354009857e442c74080b51cfa0ca41328e3d26723e1c7498e91067e188473f832f0f0643943d8872b08b600241ee40119d0202d473e832904ca38f499c8e751d060cc430c80111d261e3425c8e8f000e176c19b8e851656100c8ac916b23190cde1ca91450efe439481c872b02aa00141ee40119d0202d473e832926720042198ce81016a39f4194933906623a4c008c4bb00210cc673a8e81016a39f419482651c7a4ce415f8e910c4222748f2879b0f323a2c7478007066239fc19790e50e5647cc63f8dc908c23a1a198d2d323ba009c26b888285df4cac3c642e38afe0712160c05b1c0902d605a833b1cfe0d0c7498e812672099471e8e910d02061473d82ef058219243c98e8b16b21e2417140b580ce0afc8858e8b1d12019c15f80b507da3a3a05ac0671d2212cc740933904ca38f415f80d109863a4c30e832d0f3602d474142c1864e360a05ac0b5041e39d215dc32d2285099674080e90f5639e403182bf1d12099415d8e93098603441a1833f068a39f473f8e85065e429c3c991df26610aee7448e910d0211c4231858084cb03a47488063057e188430e8e7d1d260d0c8af423f867e18c2118c72b222208c474282cb1cf61ccc88386691cfe03ac8ef8e78846303041658e7b01a60afc164866904ca1f3473f41b181a6) (q (ReplayFast.packedGroup 6 0x3b347f7416b80ce018c7388e64829345a414281491086054c1d282bd02d6210c0a4916904b2054c1d883a5050a018c2b284690852182c69888248c1734c44108dff10390fa644b8dff11110e5668f889884b3054c1d2828504b20af6698881884b3018c2b290a082d713840a983a5057905268b4884302d61b2c0a484e11e9d05260b5884302920a141ca86cb0a0e019403186db1ff214e429d8469110a093426a819912a604bc3058821231a09621cacd3110850cde04f8336857b098c032855b2262440a12cc63d103d05ae0b588ae8293054c1d2855b0a0e006c011814900c6019412c8198833f02bc036416b8762054e0b587f3057a067c0a980c5017a156c1ca8d5f04be04240978819205a20ca0cfc0c5017a019403185651abe067c098825e857b018c032856b033e09340328259968e440a0a9cc99115e05ac3f982bd110a141c2b58d5f04b204bc0318065033e054c881885307a616dc38e91e31009054e0b5806700ca018c1f48f071f663dcc7348c8d1d5a2d1c0a98fb887d31b1406380c507d21a849068063004e006c23484d52032183422a42bd8fb60af429d8065175a440a15ec53b02d60af23edc53b02d608a415e839580ca018c2ad819e857b3fe43ed425980ca018c544819e82d7019403180230036057c15e82590a0e051c0b585532249096664c88af057a0194031839504b23e1a424c8731e1509660628843017a057c12c806500c609842af816b03c208a44298e670d5e352c424439582be019403180230036051c0b585390ca10af67c68e99072a0af4419806500c64a6c13542bd9d32018c03282bd10a609ac2a98a9511090af60318e9910a601941358553110a08d429c83951dee39ac25c8067132e031c06283f1041e0af436f43959d3201940318067132e326442980c7018a3f0444282351dee20fc1f88395041d3f0603280631d32154c1354e99818a02f40af82610aa6313c6fc48499d3221227c6c15f018a02f403280631f1a098412c855f027a05aa7c6c06500c63e1e2a6826a9eb704f496a8f578d760e1a7a7cd1d11092a261268a889e8f14ec27088849e63194c80a4f198a762a8a78ac6bd07920be26a6c5511a993a2e1d5907a9a9b04dc1d18d4d1abf018c032819c9a9b357c35d83a31a9a3a2a1dec33d07793a2e3c0928b08723a2a6a6c36b1abd158e224856320ca1bf437f8d4c9e2716942914cfd8d561ab42b18cfc9e1f1b043799269245914563618a290a2a341277fd19b06353b4e38086fb0d1d3b068cd831c9d57157c2ce85229d4f3a9c78784b51e253a9e25c84b31e313a4e28585769d23388c28f44358a16010c21a4e8b9fee4a02282c5051d153a3e2c084ff249d3a2e281802e9d1300ec3b646279e9e3d1c3138f30895b12b41784e459c8a39a2684c06f1a1200d40014e87898e1222742c505020d000619480dd00024a724c1c0dd227a31fa46ac8d513053a0e031804925ed3a067e68fc11efd39fe76980029cfb310c6258639186d39ee6209191186939e65f7853d184939de1f592891a9528ee51d8a450c7228d2736ce6d03e539d601a80db02da01b2736d117043537ee56380391a4d11de23b8dfb23f9397e32d8e5f182a42ea0e3c6bb09f213ec2798cc8820b04140a581c70a3937a627d81409347044c6f4475fa24e29521cdc9b70a76268a1a9c3d506ca1b2c1cd839d07fa0fec36d8165234a037c194875f220e0d4c31e832e90f30a8c14589d1064520164248843100a21e41ea83be9c9305a47244e5f9cbe183a49fc6e7127e268c0878a8a9cc300ac01081489513006c01180631511397e3dc82af0c2d241e483876e9aaf25d408b8af2951305240ce498d85260a840174907a21e1f4a46ace5f13190afe15f8907022e23524d0c4f51aad237646e89a10222043c54448dd922222f408b88dc9cb714fc72d4b4b969e18f45a54b39967a18f459c4e5f87aa25d272dc10f2422424272ac35f20a13936174902d15912e4e29f8b929843308429e8bea9c7b19a418d4a0384c644da317c2f106350ef635786a70d6a1aec981432f94060ef43e990c7065d09fe35c86af0d6a1aec13f919b217a18ba711c125026a00ba66dc1ff19b52cc62cb8b30950b03ac54245818da616023e6c1ff0f991e6e01c879a9c3f109470f4e178d864c620e1c4830385384e06c92bc9c0b02049734c4f8432313a6ecc65324a533be0148cee88ef12cc23b47818aca1e02377c7130ddd374632e92428e931c443a44dc98cba451a1acc6d306b10cd610a83349b870e9491c4dab82f24122684c0331a11366e0bf92b087ff1b4c1ff4d43897e350a6cbc4c72405364e0b292149a4b15346924ceb8b2e33aa387c1eb0e1d1c760f0871c9b1f13d496e421b8436427a6c2c6a90d6218cc33947c981de1f224fac4fd13e933be00e8cee9b07037464947d1803a1f426b8c1651b09356e32d92489ab303046a7d32505b534fe07191b69a0b01548384cdb81ae397a644c141028a015c6a3408b860e022a171c21d1b65079e10f80f903ce0b8a336c2110cd9321e09d8129061931de32b874293b3024432e89d898e3093c20849ff93fe46ea3c0c1350896147a384c7090f012fce2f891210c5a0d0c4ab4b8f8872146a1fcc10907f12e0e36984f50a591bbe2d090768adb15b41d886ee9663351c3c48cea963f19748764b178d82) (ReplayFast.packedGroup 6 0x144e0848512974f2e9c61349198aca34bc6698d469217246429d890a8fd710e43f54e8f8baa0c8a240c71109861394240840e9d0b1c4473bc87308211e963d2863b0ff939c60898aac836b13f40da45218a3a11842904e6b8e2209bc3474e67956e29fc54c91d314dd39963888e5f8486103a72ec66f0c5939663fe828d1165394e38892ff01a1388e3378d049bff270451b8089175d37e682f86309bab014c0fd4dc58a9a147a6d9c6c30d7a1be428e40758aca01d422584689b1710e421348858d6e22140694d5f89a213940684cd5827e3352696d2db0a39347e38286ff0d1d224e44985209a0b19c40684ced844a0342674c11121cd338621c802e873b1b74349839d1fe93356095802e99a710e444741b983723a12664c07b026215949864a318d861bc45188942994f26f45eb8d4115510d1e1638346991f0e847278369209a0a541528bad0d8a1bcc3bd8b970f961eac095812319052e5e3bd8b9699131c1428d4c8789fe1f2a641c369209a0e841528bff8ef2393c5fdc0f902852fd61d5821a975b0da41d08d64974305848554b2ba5fa20b457bc217210e096a2a5c54b13412b7e2ce84f5204a152c8f54a958b4a329a544c09f26292a163898c8e84371c4c83f419b8b4209340fa821b0335282e7ea8fcf1f063d9c0118fd294070eac436477798ee02422b0c5610eed27fe1b888ca93eb10a40849260936313d43e542bd8ba61472155d2d719110a6629082bd09f613e41558299005d26362ea831a9313030480e495d8b4a34bc28e84fb00cb01940fc4953858a4462469c0bf1b5122be71c927e9157087494c45158f760e2a00dc01b0a2922a600d91f48903006c24045058036141244dc01b1d21226600d8e8e912f006c7874893803634120e3c01b038d224600d898c911f006c711488d8036397a444c01b1ced221600d8c8690e7006c54242e380360b8a436c01b13fd1dde00d8776890f006c24342ad80360ab23bdc01b0ef50c3600d830c8f97006c3e547ab80361eaa434c01b2215214e00d8d8a802f006c00b41c1803607023dcc01b0f71211e00d922c9087006c92b483f80363e2241ec01b260120ee00d92d29067006c95548258036433a410c01b245d207e00d928a87bf006c1ef481d80363d8240cc01b20b9092600d8248900b006c44847ff803627d23fac01b17fd1fce00d8ce88fdb006c4ae47eb80362b7a3f3c01b17e90d3600d834c8fc7006c57b45b3803616ca279c01b09e51f8600d92888fbf006c94847db803647223eac01b21751ebe00d90d68e97006c6d9473f8036335233dc01b1905194600d89888c1b006c595429d80360a72068c01b01a1182e00d8ffc805f006c01745d380363fda2d4c10f248d143e1b483a51ac914366988285066d10f629f86de87d3068c16f918a873b180428643958a7e4242190c65d013e0c82197cced0db5098e1b283d50d96471c7fc839d0a7e0cba064c3650d961a72063c3a50d4103162a88d2e817b048c033c01b0ffd01967d381fa80c710f44d8405d8e1e07ac013c141028a03f42214025803604e45fd401b818a006c1d6801b211e0312011c415108d006e00d80c500ce018c1d582da803716a4033806305ae0a1400d87ed107e008c012886d1406018c03382d7050a008c23487ed004a21b4224888f0192031c27088a9072a19e439f40258b52216441240238fda16a4412854d10da044c937401b80c6019c16b85a9004e154c230854d0a72032405e888504c6017427486510fea006c011814700ca00942e585d10b5608a48c085370c1e13ac1598d7d0faa143a02ec263110a153429c806700ca135c2e585ab230214dc11c863309fa194402e87df0fce1ebc3f1405da01620ec8c8883c804f0174031846900ce0b5c013801b09aa0fa422a86c10c1a182c2e98df88c170314389920d0e0d0fa627080c50e26018c234842900ce0b5c142920d0046006c01286c308921674947860b095219ec062806704a61bbc86c889d0c622e841f4467b82821d2a305c0c5241a43ac02e45a9818a019c03183a105b50dee389914e857b0af41c541538b521c1a0a4c5971a5903161bd81530292031429c8ff910790dee0a48cd301890526062855906f603140a488530fda08d4305437b818a0dec305c55311090dee46980c4857b1aec290416b853e33220a9c853018a14e40a4918d230216ac3f9855319c22212062c0c502a6019c31880c9018e19e20a9c16b113503160b5814902a6018c15e889b0fe611a42708789018a052405e8261110a05ac429823506f6150429e916286f7018c89d8e5d1e8a3d2c79984b323c90af627087da82d70af4505860b112605ac15e80c70c32032433d837b0292031405e80671baa189a1bdc639115505ae0638619019219ec033806500c60dec0b587e11b8a05cc72c86211ca50dee0a487f282d705a40b3816a857b182c15e888f0bd2018c03382d7111e018c234842906f5182e15e860b115d1f8603380651e023c443108f1a8c17182c0318469088a02f4064855509d1182e031846908920af40a984e10fb603140a480bd04c2221442980670fda21b411a853d0c151f6e83983a704c50af636491910fb6377c15e47dba3221b240a480630dba11a47a384e1110a15043f384490fc1182e7978f450c423d3215ec14900c61fac446846908923464434425987aa)))) (q (q (ReplayFast.packedGroup 6 0xe3409c87e686971b4c2fc834b0c620b2c1ac811b004a0e2a1a4c6dd1ff21a4c1a48b10872300943f3838686970d6408d8025070d093e34a834a8473042c04884d7122a097c1d0824f0f820e4412787110be2194c11c85ef0cd91f0638885390bde388c34cc3d90c6119b6729866f1a5117be121840f085f08941108534872333c436e86cb158a0d26572906d15e5097e38889dd0822085c12f83f2849f030405f824f07e648d20ecc6d30721042e085930f09c207640858975136e1b2c36e839b0a821c6c45f41d989c210bc08583490bde19b41d28369255a0ff41e983cb079a416c0d181d90212003c65c86710c6119b6085842f069217bc1d2836915ae1b2c36e85390a2b1b4c2fc8b351c7240a46318534869310bc08585150cda0d2438d92ad07fa0f5452b900b16a10d263368515085e042c30c867f06921c6c34c8a570a822c1a34cc3fd20d208b4473434986921a62336c515085e186433f866d1ff2186434a906917a2098c5a8469587aa2d0429d8b508cdb1a641a4834b20d22c1a1a5cb410a762c1a1a4c6dd0d2a43e44228b11108227ec5668b0706920d2c1738e2b0466173452f84bd0cd91a6656d8b068a2b10bc08585ff0e362b5c34c85148e370e94215469994ae402c5bf45ff8daa2b5c36593230db917be278825f8ce20b1c318419d80f604dc2b281a1033a085412f4515965a2b5c5048e37171913c61b486a109e225dc3bc44f186d21a8465c83ca885f042c41683a125fa085c21784e109ca096a217c07b05b60f661638d5e85cb0dac28a410b85ca258c08582e5235648ec8c2842907b2138454586cb0dba14ec4b843d9949a254424d89d685cb042c32983df10ba0a148c2843b089a0b9469885f11ad625943698501112d0b96085885d050a4614214923b235634c4142897d13da126c56c410b85ca042c1ec8a5b09c227a455b8aa30d961b7429c86c3201629ac46f91830da613d42998a670f0241540ab84390fb510ae03d86d309ea325c3c090550bf233821ecc10b12c6042c17284d714b60f6436584e113be1b7429c854111821b4c27a8b830a6625a451892ae87b3296c27080a715461b0c8058a7b011210ac46f41159a3e39dc05d410b821610bc4e08a2f129d042e21782e509ae1a641ae86190cfe0f6432087c30f823fe41bc90f30a720424087810b022a0ddc69784f1050e28da278c35d06ee1b2c8d98c31112a2ebc5fc871b08de49dc2f78c9d0c950f665178a11051328bc1ae86cb1ff20de429c8109021e042c08a83771a5e0a242ff869d09d62ec46618a09145a290c512906908de13c450383d9232a32aa34cc2e5085e0d7426b841b06f2043c1bb828512d224aa20dc35d0d963fe41bc8a2f0a720424087810b022a28441bb8285051218042ff869d09d6147c6618463092a0b5c20d92f0885f2c444fd82e5051a3fd41be83770a721a62215c3ab21361b4c27a8ca50f02250a172c82905ca2a2a189c3e707ca357a172c82905ca25ac4cc8a2f128d0b964148bdb1052135c30c894105ca28bc50e42e586c627b456c8acf15da20d4418828d011234ec1898349069637cc1be82df05ca10bc215810f014e36748ca88e300f6390472382cb1c7d250641484d7128234c44f68ad915da29d416f82e715820df41bb810f06b6238c53083ca92830a1414689ed06ba0de44b48e58905320a44a0896292d30eac84d494192d2135c41489410a761384733494189ae20a47fc894092d320a44b4853b13e2138454c49f189ae1804270897193be126c5374969955a18049634941949a294c8e889d6905327c426b88291a6227c44a7828d138120a64b4896d12e220a44a049f1911625f4926853b09c227c27d9c6d322413e9e1ae909309d629b243cc65710f13e36669831c9f133fe458a4f8786ba4c4a644cff916112d8e5ef8c89182d26c686289b081c7038c18f41a7834e2d8a7c1c8c70db926c636189b084cb223c1324e8b9d161fb27b3ca3709362eba513c9ad144e126c5cf4f61a1060fca7a7c24d225231e272ecff5050a39727a6c429240d3d2e0a2800290bf27dc4b98f4b15c11a6e08b869b10bd397672e92069e97022408b80029e8f1dc43bc821d0af53d167fa8a5a9cbb10a496348db81960f9c46d4ac594a623a457481131589048e1d286c50de60da43508e4f052a0a94091830d172d31a67fc8b0c94c3245436983ab07ca1c442088e8b0fda19bc72e83591a52347c35b86b90d4619548ff867b0a6e2984634925e8747094c048425587461fb412a8cf69e674a5416b482f905e4482548ca29028529ce55b8a930c7a29cc2378a909e5f0ae431e890e9e1711247854f1b854e0f1a14bc613052e146a788c2850c253c3e2a68d252432184a785c55f230e184c14bc4f909f60a5a0dcc121037109b65ef826d1259247e49d853f17d9243e48f8bcd0a82243a549ca77156e11bc5494c899a82271214bc2a9052e00ba5f9c5d3184d185e903846122da1c1437e8bf30bc9184e30986170d6e32221e3c613078e17cc2fa8cd49e03419c2744c27911e42a2449c01d08a6309c22086c10c1e1adc35886ab11253b3609492d49d3315342994e918892498a44dc4490aca226a4c4cff515150e5e272846308c206840ce8989072d334e582831e9137110430786b70bea226a613c6170c22114c3dc49e1a0c228a24acc9e112b1) (q (ReplayFast.packedGroup 6 0x118c3b88669069e0fac505884796aa201631d8b5a8ee3119c3b8842f0e951f0e014883e8f8306dc0174771a3c61dc40d9921f01a11b9e0ac810b0dce09fe32b829f06462f3c362919b04fe18c41c591530d1a2882373c10b02a6056414f8bcf08e21b143798369001e0bd42f7c7ab172d0566085820d09ca0562106c657224e0a8c4318d5b0cd249420acc10b09c2056450189af0216195c0ac866d02a6090c91a8225044213443f681fd10da1f0430c8471041a17bc16586d3107e140429b45ef8cae4a844b2919b08ce3d4c7ac8f2b1ed63db41948fde841b042c0ac84d1050a2364950415989c208340ac8a06841b056410643738d961b245844227a5d207a6334831c82b31344085815308e2138432b86d5044e14e436987c30bde17e434c868d091610bc049815913be164c0f492af113214cc280894683d310bc93686a503d1056636981b302b21b9a113c10b100a1b5432b89df050a211a0f4c707243a07a4113815b005e0dcc64348478dba1b2c7a2480589a2042c0a984710de61a640d981590da606d42fc848b0dce088411285370d4a1adc27f88468dcf0f340de86bb100a1184465469981a219c434c4471813211c20a9c4e509a2042c43c81528363195c4c48bce82a7042c0a981b109ae1b9a4efcec125d11b9e27086e7135f25c45e149898cd20a7c79946e78216195c37385390da6258c7c689770d4a1acc35b84ff1ff6211c03b8c8d08e125de369926d0a66088c4548698928f251c44846e78216195c4c486e70d8a2f3c14f827f12ed262608586570dce0da414f89779d1e0e2a373c10b09c2097436a86570766051494b828513124ab43738ec8849f281c12749659d820b5a2c9c65706460c7c1498fea8363042c27081530362281c0858bc30363156c03d81b109c2195c26b9055191a137c6c8847106460e5c165883e82a7138432b91bb10da280c38884d7074208e433686710d2a258c85e86f30fda48d42408219079a021c35d86a70b26054a4b1c01f052646ba46cd1bb0ce2195c33686d30bf242f43f692350902086410a915507991a5632b8cd3254106f6015801d10661f7c17981bd01a108e611c91ba8ca70dc4280815b037a041a0acc55b03b21aec0ac8ea522050fee09082490ab6055c910420d8dba1a4c36586c92572083456e424f8dba1b2c36492b913be25bc6a08a54841b41b4584410b89c2083446c88930d82194c77c810b13861b5426b896309ca0f7c00e80a50fea1b7475f8831049e0a146ec83eb07664c8c34a8e5707f5258e10688d91126135c36086531df2042c36a84e507be245400e8121014a2f0c29c883126461a541fe8229244203fc0f948938ca616943ec844911261adc76687b88feb0a9c3fa494191ce14fc57348eb8faa452a46cc4e1021613944b2820d11d6169404889630a72135c4a088d90c7630c47d38aac91b3236451e4941827a2502475c10b12c61384503428991d60a2429f863b15d125c615c863b121525ae3c48468841b138410648d9985a28bc559489b97b614fc495441b97c614fc498428995d614fc475420d8216270c4bb8b270512194c224889b0836405412e92ad0daa112414582850fb21aac35b865308820ecc79b86dd0a72029c1068d4720623a6c0848f3b09260df453d441b92ee0a240858653113625c2144c10b12ee139420d8bc305120674200c8d905db30642a089308513042c4b2841b12ee2c9c4e182890c7637fc6188a37170a304c4e08aad0bda3e9c119835d0b2e10040ed8d3117f20c1417691f08513042c4b2841b12ee2c9c6168bb713920a245594965962218ec58c441b821625ac5e1841b11b318ec60985411255106e085896b12ee2f0c4f8841b185906761d2819c9173302c2a089248837259459388b90a822a6c20d89ae917325ac59388d9083622e24f8c8eb0a82277e57f863b15f925de08586d513be25dc4b184d7073620c475f9323140e194c1ef8cdd06e227c45048a8b173a2f44817902d17521404489810903463d52504c53b11162a8a4f8c37113e1281e503863b17b614ec6094a0797c614ec60c49f1854e2cd407c800e93db2d3454149e995fe14ec57549df8daa25dc4b1839b10623afc991869520d2307c8c18b5092ef042c4b1896b057218ec485897189ca4aa426182399a7219f4065823892173b14485496b80f60eac4ae4965905a0e8497e821724b225724b1c10b1785257616e82db0cea0d0c1a08e6a84731c4412d840e821708e4085895b8b4a41ac3ed49419e2636a44ae485d827a3d6c1c38829889610e43f347db8da6153427a85ff934e16b22f7c4d109ca06d468287c2872317bc152829507210d260da84fd13de48c211cc4e102160d2411c885d050a0a9c36b80910fb6093e54e8d311e3108e608584d7069220a44a08229047202442ff824f07f9250629c89408e8301ec1d2874092831b4c2fc848f112e25044a7c02b128f13fc4654941854a0e4422a88c185a211a244bc3a512b5123e2478835071604e4420c77b134d20d635d836d119520c6583853b15e520a60858091069208e426884e509ae1b5c29c85ff0fb61a5441482b50da61f0c319867124ca45ac11180d09053471c9598a668fb72c1c68e8af28f871b4c1ac927d0c5a18c4244916b058e1ffc95743498692461442e8429050a0a9c96389888693135c1a445ef870a) (ReplayFast.packedGroup 6 0x2e642a28287093602243a38721092d06f605389f714b22bbc4b98ae11636217c0448e61092e47fc2378c5b15f1052e0a581bd150e3a3454f41bd9ff24c144458bec82972964581814b15dd04b60968b27037a18fc556812d010e06f431f89c10c7e1534588902d0212348c2148f66825b06f409684d50c7e18f436a824f0cda3fe2096c087037a18fc0968289156e29c44ac849708d611bc62d8a8e851304b404381bd0c7e2c447fc8d31205a396403d855312d6316c144888b0a16263c4dd92c313490a2640d828884af095c430412d837a18fc556807510e205ac0de863f0c7a1b5412786cb1ff20d7429c8c2b0da618b4318812d22d506f61508b2703790a8603a8abb00ea021c0de8b231ff240b429c81091a5e4c5c1498a2f147e28349618a2285272eac14989bc837b01d404381bd09aa15ec30d41bd854210044f28a77155206f4543440186ba34c4200828d0c0225349418a1885432c344fb815312e647445704293893628ca136c1091d5506f68e8895e810f0a841498553010e1c4c0de863d0c7e09b427a859d15be176c20892df205230b2136c075052606f431f863d010e2fd434a892517a62a9472d89b8837b0a4c2a984cf010e1c4c271826d09ea167456f85db0822103c96f87ed205206f2200cbd7209e26f2136c0750526021c5fa8695080216fc31d826c8d2b154c267871309c61b4c13f926d0a66176c20787ed259e348431845bf97ae31a429f8926837b4c2c08480750b3a06f4200c8ad15510a4e14982a1a3322744915429380ea0a4c59388710d2a021c0b582a10b7e353c1d584008d2b0a4c34a863f0c7a021c593807510e205ac64482a189ea153415046958526021c03a8b2710e213d42a6816b18d218ec7c482a1970640a434a92af0b2e1f6a149c6d505260a842bd863d0c7e19b64858447185515ee03a857b121e18ec2238b6311590a86150861a888f1b4c2234293810e01d436a8871052618f431f866d0a72242c615816b0d2b0d648df916b02ae22444b4466d85260a8631f8ff9049d0a4e03a8871010e186c48783ab00f60b7416d82a1052619d444c815702d60d64448461b80ea3e0a223d0550bf210dc223802f02ae2262144cbd5172a4b0c5e0424f95fa2ba45298d4112d9089e54f853b150d06c60a9853b1605052e6a08972810f021c0a584d5164e3744127414b844e052c22491988297089c043854d029606c44d0896b0852316c144414b844e01d40a585bf8a9a01e423184e91a4613046d58534829701d4438822709ea15344b585bf0b2e33ac6978d471d8e34b42e1814b08720fc40e045bf810e089c2a682890b2710a4234428980ea1b54823849500ea186c55a8ba6844f021c36a82890546196c113428993861b5403a90470dba14e4144807b12d6186c2df859318b6281a2dfcbe30a1610b4552902d1611164e03a86d5208e164c24a85bf0c3718ec31e8c348b7f01d45398be3174e045c31f89c4851301d44e186dd05121e942dad02d0d99164e03a86d5208e1254539837924f20d740a9457b994e303a043c075010e0a662a684f50da62e0c29985f909824a8c2fb8299255e167461387da8533165c48c87da84ff1ab435b92a284730bd44a941bd85d229b456441b180f601dc23191871bd23aaa043c07506061b5404385c7099e1b4c2a992a30d621ae435185f724ca45ac5a385d90b7e16dc92f860b0af6352c16392e9063222440ab80f707663a5c46a8f251f6e3ab47718f3503fe05bc744415395de18fc5744087a24e01d436a871502a6132c32e86d325461ac43518707094a4154043890f0c7e242a0a9c07510e205ac8df8631056a021c29c916b029a054a0b5c4c30cf1054e36b839b106228248f68a8a810f1b74365897515e6493452d40758216054c04380750b4a04f414c844b08720a7c3f14075821601d404384d7036105262a68d2281a7112414540b988723152043c10b09c201d40a9865709ae139426880870e9246ec38881bf01721d0c69c80928173280c11c4087821601d40a98657060619fc36a8087112611c411382930ba6034c40a81290766224421c884308ce0b6c334867512f20c7c19281e5079e211c7d18fb1130639a2043c10b0cae01d426b808709ca13441a78f8c810f042c26b807509ca054c32b86d51a3e089c4b18f8d0542174c334808707660b6c2318c5480eb054c5938074810f15940a4851c80eb042c0a9865709ca01d413f8087237621b450187110cda02e42d288850e86399435488ab02520edc0acc61b12c902e632b869512c63faa043c15312b601d408584e50daa021c58280b8829315945c7888e8173139432b85931f1a466c31840878cae277a03ac4d109ca042c0a986570de601d4388874311b21a5203ac10b09ca054c32b8075053e0da405c832302d6028a03ac10b0de6134427284e102a601d423888850eee1a64346808705ea0a4c162836f0505021e3f985d30872109c08d931c80eb054c085865709ca258c03a82a109a23e340a487af05e6314c6af8225010e05642e981bd0a7225da0dec6d5076613842a685b482b3174c2b29221024a223c1868d8a82930a842e981bd11220c3421c8427037e2464902814880eb195c36a929706460ecc03a80a282a7135c26884e509c21b9c0ac810b02a6195c14f8dc308e22f3c3fa866912e20b5416b83a108ce))) (q (ReplayFast.packedGroup 6 0x32436585b505263cbc36e40c980ea0a2406480410c7a041c2b58087049a2acc81681092442055c1ef865b1e9e4152083cf0b0239032608380c9054e13ac1c581270562121c3ea85b50dae0476020863d08363fe2083c0c909d60a9c2da86c11ff2041c2f882a922da1bdc0d34107808218f420d40c98892346c8c383c7025613e414e404180ea03242c08041020e04740438a5920d62c3457781b10739047603a8041020e2c340968b1b0b02032408e87171b861abc35c87771a0218b208ec0750082041c06483a5025a160421581bc820f160403a8041019216d40438e91092e3a4457785b514b21b7472e86e680831a64064906b00ea160402081070d963fe4113902d023a14ec5f6411d9836303c5e6850925f1041e02086990b02032403a812f074a1c5c35d86af020e046c8f383431ff201ec29c88210341041e1d2885d0f49010634c80c900823ecc93382c5058e415426180f387f61f52020c0c90d323fe429c8041088a19642d390af07be1adc35c812102ae48840dc810703c61d5a020c0750b02186c06486991d223fe4113835d0bfa0734365815f205a34c4020871b17ca21ac5cc8bdf0bda424c079811d0e9e43cc93b8e25193a11b4325471b8a76142460d9093182d1a662c080c9010e1a643f1871b03791f8e0438581019201ec1d287e31a9a35640ce47e38d3201d42c087a588023a348b84771903e00a40334699819216d4043458180ea2c8c26a80c900f61f8c3b88087049a41ac03a87f30f4a1b4c34c880f099e137c13f92a30b020c340bd805318f11e9603a87a522e11fce2b5896b18b51f8e0648771010e41ac2b58075051201ec4b58c5b17da1e9655d8c471882301c1ae92ba8ee303242b080c90ee2093444b4771819219b430d80751cf5186e06485b5854e13ac1d28384819301d4064861b0f4a1f8c3d285b50192186c2d280750fb61dc420047a581924a4c30d45b58c36032403a87a50b6a1f8e4ad812c8b6b01d430d87a5019237dc2d290250fb604242da47a58192186c2af85a508920a5a3bbcb1b012227dc1738ac88e8717dc7ae461b80ea2fb403a861b12751b9e3648b148daf0b147d944eb8d720dac1b687d50dd10326064808700ea0a4c46384eb0dad186e29f861a8daf01d437386dc89d701d406480870526247c7fc429388923c6a0d3c2e5172e0e2a064c0c900ea069c1b185cd00ea1b5a0d3c29309d61d0c03a87490f4a03242af8087204a04243bb90f726220f4c0d191e3034d1e965c0863b170d1dde2db8b308e87032414985cd8b3a1f6a149c0c900ea0a4c58188ef025a08bc2a085cc852701d43658293080240243a442938192021c03a84f50a9a2c9c3ed86d30df220d44d38e171a460e2c2f38429050a0a7c30382928b7f13d42a6874289d7032404385bf00ea13ac36bc8bb1366150436b44eb810e032427585bf8abe0e848128d8f134204ac21c85be89d701d42758401025a1dc6805874991ae249a275c08707420324275853909ea1d0e36989a7106a0e1a275c075019213ac7fc8b03045e17362e685ab0c2b15345c144eb80ea3fe447740c98c2a021c03a83a10c3614e437387430a7e2f945eb863b0bd62f7c64786d3167a20d4064838709d6269a3a1c07512751b5e03a925a8c2b186c30a8075118e1b5c03a86e70a72021c3a4853f14322f945eb91830c762cf43a18bde8e93021c03a88cd1266249c8c1863b11ea24b43a1c3690a29185603a8615118e1b5c043829f05ca186c3738bed0a7214fc493863b125a098c36988f5001e269c3bd80490e43015c40746e795de14fc47746d780ea23f468c8b6c8c2b01d4487861524b601d47fc88ef19d21b5a30ac1530c2a2f3236bd009160519b6043866d010e0ed434dc075074a1a6603d856b101e1b4c22384df099e4a8c186905324ca015c2ed8c56817b0e9405e8e4e876b021c1da866d8be20e9415486e9197e10ec3f343b5837a18fc1da89ad13323a344b643b5810e06f431f861900ea111c091905509be19b41da8b690d2a2f1c0a99041166d1a5629d8afd04c62d22336c44710e21624186816b237d0ed67fc8afd232e2b4a0dec075037a021c1d28075076a2f5c5f29055085237cc142909a876b01d40438619088e048c82a8871076a162422a816b06b10ed603a83b5036214ec5bd8263169d0ed67fc83b48b7f1f9c0334589854a386a1dacb03232e2b521b1c3630c7a4b92154c2a9076915ee4a0853b0a82238a24bcb030a762bba200cc0f0c76305a1b1c9c50c7626f2150c63d1911052e2149054825b2c3431d8b14810f021c593812d010e1f14142807509aa48ec0a5863d156634c44b78aeb13d21a6a0a5c2851576052c0ded25d133d052e6988b0315de14ec34d4087825a052c043863d089201d41b181bd05410d8e31e807505122c62043c075025a052c200808706c6279453b895f15261622200c59722b50d8e2248f0e837b3fe41ae85391e220dda0a5c14b0c7a01d409681bd05430a2455941bd829618f40438075025a0a2415089c91a620a1444581bc854301d40968289029618f458c4289a4ce3ecc143c34302d506f650e8b9d17c63d3424d414b80ea021c0a581bd050e279453b895f0112125c2358c5b15250a1e2e388c71ff20d748168d3123660bbc143899f1326272c285849508d611bc62d89aa850f222c1b18a1910d6) (q (ReplayFast.packedGroup 6 0x93c1e28137077a348a223c0c913d110ae4a58ae8849f0a4c1e280410856111c127814b829643a2223c2930082296c1da84f5248e10a40848dc488570a4c020842b088b20c436f442ba0d60f12063c2a7018d04c6098888f07f70dbc17a83ed87a2266c39743d989ee33cc55343c583620f1414988ed0a7e15045768b010b3a17348ad8b1323222c2a1e2c29311e60a4c0d8853f15e606c42a082930a7201041e28f0b0892069c36d86c915fd0f160d88541052614e402083c50b9a2a821e2cafd21d21b6c21486c9034e2bfa1dec429076b43a4588439f85ea20ca1cec13b02521ee21cbd1270546196c91b831c872b19cc7e543898d5e20d2118c231111908e611c920f16862dda05ec3690179022e06a808a838716640e1435381d6313a1a5c02b19dd0d1e1e283bc861b016c6ce42d98d6e354a154c0390f05098e0b8879884ab037c997424982e2369211cc987116e08d44d641c792ce08bc568413f80ae2ca2096c65708f90326064812d02670e9414f909a825b032414f8133001e0da4362812d07da049c3d586f3172e08e43e5412d81920a7c09f82e50266003c37986c5008204b40e341d9933648f209fc0c9053e04cc007813f0de60da44d841338192010409990a31aca1aec35791b5134d04ce064829f0da617e413188350716269c35b863323360b3c852848f1919048602b8454823b1b4c27a854d1195032608e812101920e940998589105a277414e802d03720da4727825507ca2cd4337871d1a3e1414242867b0b1506e61d2825e82670324091812109c20aa409080c907d61b4c82a85f909ae137c17f84d120aa156c03d83a5026606e44628397049220f41a341338da617e42ad81330ef620fc0ec83d88553032409b83a50da6154427a80c5253e0e1c15287e706b214b44729028851306f48c340c982421384064828882430484463818c833b0a9402b838c82d73354279838c824304840b587170d72291a0b5c19d00820a242a984d5055104860b581210b120a74158c5f7148d04860ce812102d50a5e2f386b908e61812090c0410242089e36c86930d9623cc579839512e9048629c86d30bf204820b5c16b052e0da41d282270d410a5e1b48041236a14520b5c16b09aa0104158816b074a0674362807b0ad21b4c40784df052d0ac60b584d505610ad602090f90db50ac60b5819d00821b7c29c82a98da620d4154880f099e1a0c13f8661134e18c491282cf07110aa636984df099e09fc465429d874a1f9c3b842978d0617e4330909b0236214a0b5c19d0512156c369816b20aa132c24e84a5254645ac9328c651d8e4aba0b5c3a500f6156c234887102d60d6422a82a521350a4e0209036851301040e3c1b1206e15ea0cec19d0b4a04f40e3851d04c714e40d8423f88fe4a8a0cec19d074235342df406787421aec27d84f900cd089e2788f47058e08fa0cec0c90ac204dc2b281b901d606720dec44b087233542e9930a8193010406486de8363010436f40c98a72032421481a78da613d44d38d22819301040c686910d96180c064418d80821b6a0a9c5530dde16f427187ed150904b62a986d30259041e2d2854d0b5a3154696812908721f84448802f05ea0f440f2831a81e701a416c409b975a0242043c2c700eb420c4ab92308083010431e809b1632021c03a8288810f026c020863d0c7e01d4584810701e6021c0d8866c810f021c08340f38136010431f81070c7a2c2403a8afd031a03cc0a9866d00f6156c82a896b0b9610a42d5915716be2bd2079c18d0082026c31f863d01e62c220c6c1070136010431f853b010e2ba2083c0410c7e026c31e8b0901920632079c4f50a9a219493640c991d214fc2a08ae90b9a2bf204dc09b01e6021e83584f5010e1e04940813708721f9c6b0409b81e6041c04385a5019201d44ad809a820f041c07980c9008218f431f8991164e13d42a68ff911722e0c36985bf0b5620d44d3838b1a4610a41d0829f144e15042e788b7046623ea083c0f3020e158483580868137026c3664107808203cc064859d0c7a18fc3ed8c2c81e73fe406480f3008218fc485863d0daa30ac82a8429088e01ec29c896b020e021c5ed890b0a7214ec54c8c0d173e40b424a810908de4c345f88b6909fa228c34a40f3834e041c04380c9008201d407981b180f609342d086d3088e203c26784df25460c3402b8dd4820f0324020863f00ea041c0d88ff90a72242c1da812f074a01ec1a58447125e2314438882483730e9468641b1820e032434d81a79ff20324020863f113504b64d386b709fe1dec7418720824320d41d0904d070e0a94420410780820324079c63d0c7e30b2064c0c9020e433438284490241032603a80c9020e04b404381a724763ecc933887109860b140799054834f3fe40648107025a1b2c7d982b50342069c8058912834f29fc484835d073e40b20d0c53b0a7e248a096c107023b13ac153916d07161bdc15485f10d823ecc1628b96820f041c043811d08921694090d29b052d047608e807b00ea010431e80c9020e021c7fc853913da0d74698902d050a0424986812116d606840968bdc83430c0c60a92ef23320d4c2f9844d10322ce2096c63d00ea024450a8f871671048602080750c7a032408380870d9614ec2848b790d3a098c2f38b4b25da024208ec07501923cbc7fc410780ea) (ReplayFast.packedGroup 6 0xae4152829f00c6031c1b48bfe82232fec3bc40c785720a7c03380c704be0ae403383eb054e018c12e8111041e0b341448fbb02ce052c4b88e788513083c233839a841f083c1e28381149d097e15c829f00ce031c031825f02cf119c15c829f00ce0fac0b3806304ba0dac7848e3909ae03246cf8d151c5a27520b3c2b9054a0a7c031806702ce0a7406584f0845f08bc1168b7c838f18e449c416780ce0ae414f80c70572019c1f582a700c609740b382cd0512119c1cd81111f76052c7978e788297212453181c71e81044668a8b410a7e235468a82a1168204440a5428980c6119c12fc39b0779059e03383eb05720a9c14f825d06da097c14481670542083a1cdc38907890db615c806704ba018c369836b070e01d635d836d00ea479a1b5c3eb07020f140e2820e8573018c265807705b90a865aa88051a29018e2a682a1054a0a5415c838719aa174c21c8d4700c6269c35581bf084d0ae61c0882909d50ac6490823311fd0a861c2854d07110a761b48e4f17f6352a144c7d102b9097e0658d4e844f2f9c7158b3e8437085428241c5819234520decd1503730adc7de413d878a0e0416e40c7819223dc47883650173032452b88cf11ee38ac49a40b5838a352a04dce3923620f32033c0670742086c03380b9018e0e8403d83af191e25742b48067075e0e8403d80b9191e2574063850f0b12026c05e86a111b600ac1b48779038a02d4142813d056e1a0c6229021186502d624184370b6602d41f2840a827b0e840338d4d0172026c28780c7191e270c36c83690d421de40d18e4f02120a1409e839b1bfe077209ed0210c121e1c6ba842d17b902e603380b90b120a74158807b0742415421b88711a9d02e603d83a103722572033c0b909c20e8405c806702360e1a033c3a101720dec05c813d052a019c14f8c8301721c4c1d0813d0816104410b83f322fe0a7c15386c509aa197c26740678b3a06f40339042827b02e41d086c5209a1aec35a86af0d720dac144837b152201dc28f411b8aa60e2205cc3a102360a7c15280b9070e393c3f3836d027a33dc4ee8b2b04860f640ae825f12ba118c29d413d8742046c15380b9070e0db41c486af0d721aec09e90810a7215a4339852c827b18cc04391be821731245df8bef23a630da05cc3a10172277467b82170452046c14f82a5054e0a543bd88670f8e049c09e809104be257423388cb02160a5c44d91910835042e2e886c7184a042c36c40b9817204f415083a1057235bc11382970729089e05c813d02360a9c150822717850ae608d82a1054e0ae42ac8285186e39f48108c4885730a8429c8bc28543046c05c8651024e0a54152816b8ef620fc369808706b102fe0b58a488173046c14f80bf0172320a14bce79127908f66108938844f242c8c882b882d7275422390f1177d04ae2168bea8173046c14a83a1025605ac21c854d0172351c37f92d1207a40d490b40bf82360a9414a8381054e0e8436284730dea1bfc38680b902860f1401580bf077a17ec51486c70ad21b6c15b8683189502fe1d084730e1a046c15382950dfe02e41c083c5054a050c37a82850d8a14e411e92d70b56149c54880bf044e39f41b184011a560a82113c2a7052e089a05fc3a108e6046c14a86ff01720a940a186c507020f1411e80f90ef6164428480bf0056122423382db058e16ca11ec77b0a1211cc05f86f50b8a119c23e917d09f102fe06580bf0aea19d43698537047a0894204457588ce0b6a05cc3a1025602e40b54485836a12143ff41679cde3cfc0b38f0c8ad3010473e45658c72158631f8c42844f089c61b44018e9241e4200411b87420e1428f8467071101d616380750235154635791548a77008435c86af0d763d7429b8ecb0b8a166c24192cc877f0efc58e452d90ae0adc7e645158a2a14da28fc3a105b914560be852c8a1340f41ec84088a0b116487f815c890f1bcc5428487015513ee0ff82010ae242c42ba44d989b200ac24644f99d66321c017411f81de047c8cf41158e22045227bc41110e6102a279d1cd0126437c8458b04892f1bf4704826e88fb0b6c23e8d4f12f21c4c24b4485890a034224bc497081113ae7ab851e89c71ab421344df89be187c3108fc289bf3ddc30e8f80899f40643e343bf939a2d741df8c0289972ca41c644a586d2003c59a805717f5125e06080cb04b5123e05180c12605121e1a28f6088ff00d4019800288fb0b6c4bc840a88e7104457b840a88db1ae42134447927a309411789d488570b9c50d43d9819e38421e2c385070e015481143bd8da620d42998385070e14049934395856e0e5209fc13f07190ad627b83d9083a16420a5d0e70db1032615a82930296032402083bd0db6231c4e18ad713f6499c3308684877b0324020912715410ed60208aa0829713840a540c9876a010436d80c913850ed614983bd00820ed436f8a5b15e6142c92343bd82960f142b082930082052c52d91ad248d093e14290dc8297052c1de824f0526010436f86db0d9248ec4f4414b877a0a4c1e280410362052c21543bd964e093e1498041088a093c1e283bd026e34921dec041078a0a4c127906b08da111c1de924714a229344a8922313ad11b60208293049e349408486db248e1b243af44479496491c1dec1091a49093e127829300821b6c36f86c9088e010414986df0a72))))) (q (q (q (ReplayFast.packedGroup 6 0x941b4812f023608c409382b71886312452485ed1afe378a093c025054e08c40ca411b804a0a9c0b580670192018c1d38c490236310c2f68025054e0adc0078369074a0b944e9864d02ce0b7c093416b88920f1a09ec2f5024d04be03380c900c60e9c5c8411b80ce018c012912706d204cc1539207001e0e942248166804b019c03183a70192312c01280670192018c1d382b702360fac68a8673044e070c31c8fd68237019c03183a7004a046c09382df01920adc6248a5f186d049e14f800f06d2019c0ec83d101820f5c18d81e50ba9046e0648c4b019215a46248c43149234445c8409b9c722afa03acea503ce352a012c127053e1b4c2fc80750716009404d40758da6018c1d280748137049c14f809b0236154c097919b1dfe0f5c394412f80c60e9c03387150da617e414f83a50c6618c435b908318be42f43fc853721b637244c6411b8da617e403183a5025e253c1c4838b033633548e7409b8da617e4093829f00ce032403183a7074a1b141b4800f0212026c012812f0a7215342a98715044e046c8be8ea51a961cbc5f78dc924ea2efa08dc6f30da646fc759811b0d79049e0338063074e031c031813d06fe0b2c152829500ce049a09cccb903b1049e37986c509f237e47a3402580c60e9409c812702d6009209ec06700c60e9c09e80c683371b4c4d3846900ae1dea09ec13d032b019c1b48133001e049c09c883e827b019c1b4813300c60e9400781670a9a04f20b3c7bb027f2cd45fd807705ad02d667580b4827b018c1d28369001e026c0974133858e416c0ec412fa05214d48b591bf099209fa05ec0cf017a252208dc4fd210602d2088c2b1117903a62b387bc818f032452480c918922d945c891831649021e07e902880c7021c27080c70d420a9c04386eb00ce018c0648673056e15a47e640c7810e1bac031867300ce03241f581bc80c7018c36280c70de60da43508e4f07220a940938c86818f018c06383851ace0e1c14a82a5024e05ac1c840c78da6021c03186bb01d2031c08d808681d316dc9228348818f04bc2ab819a810f021c1b480631aca024205ec0cf1351021e0318391017a021c14f8bcf23360b52043c0bd018e326404340c788763cc2043c06707d6021c05e802d05fe04cc1ac80c909ca30dc0638429083a10dc6d480e9188617a430186070c3a3f447cc8eb70c920c2452040e987d604fa063c06300ce02f4064885d026600b417f84d707d630dc5b28bef018e10b411f8f96818f2d9c5718a0f23062ee205ec067010e02f403180e90266031c06483eb19320442099c0670192326468a4111856e15fc09f410b97ce10ac59f40e9853e0cda063c08706b102f603180c701d23264015802d0faa217403380c9017a359414f8dc305ba11941c440e9818e108404391be818f031c043810b193203a2085c5f709c618b2074c06701920adc68a802d07d603a46b282ff027d03a635d846c818f326420e842500ce032404383eb1a2a1ba406382b70ad23f5a063c425237d02f668a81df022102e607484e8810f019c1f58063010e02e404980bd0caa1a348b340bd817219cc05e8063010e10dc1c840bd80c61d0c1c840b9810e018c05c80bd032a1aa483a40bd80c6019c0438391019200b485e80b9179e34541f58c051f1d02e603180670722120c01584c70cf219cc62f9083068602e405e86cf02cd02f603387151b0a459a05cc1cb0b4e128c7908ec300c9021e64c8063010e02e403d8741048229f441240b98ab6021e05c846300c6021c05e82d91eba0e4205cc06700c6021c1f580bd01262a543628469033a0b6c16e8343054e353c22a862b106a107a043c0bd00c60e440438d65053e1aec35c842708ca0b72043c067017a018c043885d09fe02e423284271e621ae408583848173021c05c84d114fa19f205cc021005614e403383eb017a024c03186c50bee032468a885d09fe3d743e5842908ca0d6c05c80c702660e047228f07043605744698e6c8267144c1c640878ce600ac1ff84ff0da6021a05ec063017a0e4420e86890ab602f605e8063072200b485e8bcf027a359205ec6c521ea018c1c88133070a0a9c20e8f5b00ce02f4085c2850192042a05ec423083a02f436886f109b104ce357883500c60e44010806702663b2c2338d3506a60b741c081f2827b131c87a86730d5e4a8a099c6af00c60e4421180211a6a14dc10d8e6d07024952091cbed16762fa205ec6d10fd1018e0998063017a00b41b4812313a601ec16d412380c6048c099c13d0266018a11fc0c91809089e0648c36841f40dc58841df819231245f785690d2e2efa0a5d17117d504f609e814b0dd9059e2fb823e829704f42ae8062827b019c031814b050a0a5415382a500f604f40648d150222059c1df8df30ab6164a09ec14b054e019c031813d01923454088807b050a11a42148df31482273424d8bb883870324621411196a62c3c6178365022106e6957926c82cf070c40f414ba136018a09fcc051f3504f62ad806282232d4c7158a34818f089c50d406380c6031c1b486a11c9e35941528110818f031c37580c709c2018c09e82a700ce0fac063855307360ef45c480c90ce606e209ec14b00c60e1435c813f0dd2132c03b838d018e154c09e83bd03bd052e03180c7099601dc172838d00ce154c09e83bd04d6144498440c79932) (ReplayFast.packedGroup 6 0x209426f4133826605b479681fd03c607ac76c81ef02be401423180e108ce3c4c7bd8f7f02ca3bf410a927f1ee221b4274816f09861a047c0413382da3cb40fe81eb03de078c6bb8d790bc60f8409982d483fb05b4796815f200a0f1c73181fd04b617847bd81711db2135438741fd878e398c02d89d11eea05b479681fd0426086410b82151e463df47b98efd00fe058c76c870f1ee2124424f80dd06563de420b84b522721e5a1e3c16d1e5a057c0238c6d08ce003c26a8f7b052a05148138ed902ca3bf21c5c20b0a523df211ec5731ef105be130890f0e4608f20b6c16d1cc605bc77e8169078d05be0b68e6307163b640b783c788ce3dea1c5c16d1cc6118c07b815f02da398c024800f028247a488a4173801e05120b6c069045205cc7bd83c7057e3ddc0b68ed9132e03dc06d815f001e0e2c7ba8039190a2b1a1ffc491014d0fe6007814687d317247be43c78a52265a1e2c20504023df41dfc5291df90ef66728ce30e0d0ebe1f481f8874f13ec2d843a588d612521d0c2f509b909fe13f83fc873b20dc87d8d7c84ff08a413f439b85e60c7a1c9c7fd052623721c8cd1505262d521c5c5171f150ae6161827b03b10ad615a8aaa804b0ae40124389803e4b2a1c2c6d5034a0eca1c0cac311390abe59081a516190a6e7f986da852f0abc14d802e8343068414b437f88fe01b21b6c061010612cc8a141fb83f607dc07c911486d71384048844e86cf1ac497742ed8e261b0417643658abe45821acc6d3134d0c6697083190bb10d2601a8c92865f43cc86884b924664672099c4a902650bfe6c48de505fe35c40b78e5085ff37947248e4a85db196480042e5889e0b52151c2a3066d0b6637f8410857f3ddc25c8f7c81c7038c7c642b9800639fc1858edc8277153414f813b08964b5215acab90c722ac2158cbbf085a2fba155c429050a02f2153c05505650a96242881c8543032c066867c853f1fac421429d863a466c1694295888637a48b04293834a0322145c1b707a10a2613b802e8343068495a41a5808206920efce390a6106960ef82890dbe1b6c36581a4851313540ef41c38756070a13fc2e907f245d20efc1df0dbe09fc0cd85a519921f6c8c882ec84ff40dc41841df8336054c0cd8a8504fe16ac11283f3068a0d042db863103bd09fe127819a84fb1c648e081f4849f154c37741a5964e20c20cdc041001e0694127827d033506960d2819a84fb168c13e424f8082093c053416782ce0c8a13ec6df065e27d492340a7814e0322135c5e90525029e02080a70332083a053c041036209f40538ba50a8225a448240a784fe06c429c826b04fa029c4b481a70fb6185422587050b2e40fc8d7427f85160eac144827f206e2c646ba828d13f509fe13f800f15762acc007924b0cc62ada149c28d0c090a2e13e81b1001e0a2c2a08e0312610a2e4db8aa30b52248a144c2dd05aa31b471e427f836209f413f828910da0eac1458541206e23ca145c9b7160e40bc491428984fa06c4053827f174a1504482828b2135029e13e81b104fe0a242a0828b2136234445f828d0112029c750428b87564bd44684289a5ea28b213fc00f154615044b488de84d725a4020826a84fb01045fa8aa10b9a2fd4135c26b001e24fc923426b801e237c21e8a8a84bf165c15a40e9876203a2120ccfd0ac5041e27a8106847f13d474c4231801e09f2117c00f1285089e1b38f1480bb013c02e421b8b2e0aac69741f383f603e471341e7868a103a0efc6db0d261b246578c3d0725072e15f88b48387092c20841bd8d6e0e7496a419983324a4c0de8293008211120dec1990192094c0de80410db61b1c30b89c2837b2abc0ccc19d033201040d2d0371aae491a0cec00f0082066e8e186da833306c429c811a832b087c068416b86163aba0b3c31d0baa0304180413f965e11bc5a2413d98da34fc0cc413996ce2e2c2378b7282671e34966412f97462e6c29e890282571ee447540b988d212fc05c412785e616ca08dc4490c25033e0958bba818f10a40a440bd8c0e37cc2f48c3a80cf2f6429e8c1080c700bc3bd80f70a61009673f8ed0801f019c03183a7001e0324012812f017a0b7c5e78c04817f03245c840bd96ca3fbc59240b5845e049c11a89b4801f019c05a811b004a2f3c334829f0cae0c8c0078063074a0da404d80bd03ca352c75282d708ce14d205ec0b5053e003c0128657026502d601286430236018c1d28067017e0da43ba80cf019a02f426384c9027200a405a82e4817f009403183a5017e0a9c14580d305ca129205fc02500c60e941d38067018e2c9c27080bf0212003c14a82a50ba6347c29040bf819202fa063c06700c60e9c0648369004a031c00782850ef2068c26b84e1177e30dc5f791d319e9031e08d836900c60e941c187bb13a6031a093c8ff045e262a08dc3690de60094362812702360a7c238813d0bde003a08dc127004a1b1477c868b0235049e0128127053e195c00781338646139426b85d4824f00941b486f300c60e940338133023619c40ec8cb920be385c063411b80ce0da40998630818f003c1b482e5027d009603183a700ce032462580670192009403183a7023634540938673056e069406382a70f8a1b1432d823123324bbc22686b70d560c8c247831c824f00940338063074e046c89380c68237019c0648063074e)) (q (ReplayFast.packedGroup 6 0x2d5c39590d124123df48fc816e828703cc07a8f7b05de3dd400285c700162b1c3d690390e8e1f4c2a48f23014e03e40a1417d843a3dca0b9c00b022903d6002855f01e615ac0b940f3800a3ddc26a80f51eea03cc75181eb1e5a079479181ff009e07340029005014a0c0c2e3800b1aee35e47b880df04761dbc718876124123df418c85d91ea20c5c0228f6f1efe09a44fe40f581e63a8c0f58f2d03ca3c8c0ff81cd000a03d40a8c4631cc503d62e3800b01b608ec3b7874516b203d439e8f5081eb44a42538d771af20c5418c8f711ede0afc70240f382fa3c8c07a8f2d02a2398c0798f75000a06240e3c4611ef5062606a81cd0b8e002c8028b570e5a1cc48b28745047647ec1018f7d1ee61304171808b9ede022c7b8417d81ea021400285a124e503d60a881e11e4608f407a820700161efc731800b0e562d5a0a8c0f30267118c7ba40f381e603647b840f3800a03cc7bd81331dfa119c0e685c70016398c2f08f2d02a22432099c0f31ef600140e685c7001614a47be81331cc617847968205047605460fe876e8267157c0bc40f3885200140798efd026605bc0a88e6282df3c8c00285c700162d5c398874519b6071a099c0f31dfa10a40e6800503c23cb47bb8415026612442498f7902a2398c3cd8f7d0b0e06fa0a8c54b02f104ce01f800b02fa18a4731850702f103ce00281cd02661eb40798f768267073400285c7001640e43a287d3121a3c8c0f08f2c81e7105401f85c70016482422d845723fa3df430c80b709763de42ed8f811e5a1db47b88307250a3dba002c00b02de0bbc7ba800501e607340a88491093e3a8c01f817d1cc605e47bb8efd0266023439d8737221e0cbc3e98f7d1d963c8a099c00b01e607340a88491000a127c75182ef1eea00fc0be8e631eee05bc0bc8efd0166035c5638f2d0f5a078481c813282fb2d5c06a8c2882a3001425f816f02a23cb416d8189001e1b842444151800a12fc80284e902a23a8c07981cd001605f47bd84671cc616141818f7106160c1c7a8836b1edd05f6177816f000a03cc0e6800b0a7211a40bc8efd040214d47658f230fa61d6487092bf0ade2a320a8c0f3000a12fc1778f751aee35e402781f103d607946d18f2d0e0e3c8c0ff8f7f0d1a3dc403f8f8101be0cb42be8f7681e7001480280f3093e1752079c16f01e6398c03d817281e73a8c0058b570e5643cc07980f701f2084a079c16f01e6050e00791d4800b0bbc7ba816f1ef2001407b81791cc605447bd817d1efe0c340a1804f00aa0e2c751430d85de3dd40b7800502f2398c01c8f79001607341868ea316ae03542498c28861b00140a88f7b01ee05f40b7800f051d05460b7800502f20c32002cf7905de3dd47bf81511ef60014027804900aa3a8c731838b9ea218047c2415185de3dd400584671cc63ddc2598dfa800b3bf47bc82ef1eea002c1868f7723fa1ea43d6916520721f4c7918005039a07840f28f2d1d4600fc06b918e800b002c7bb91fd0f5a40e43e98f2305de3dd40b78bfb03123cb41008151000a0e2c248849318da3a8a1c5d1fd0f5a1d1c3d4872505de3dd420b800b08ee10cc2b7819b0e5e152410f83e8861b14e423482ef8016118c7318f7705de3bf43c48f79022a47f475187ad13a240e40f2813285df1e247bc84631cc605bc1778f2d01b63ddc731800b23fa1ec439a91f285df03dc02b817707f1005686890f308ae00540a8423d88b23bf20bcc0f7009205e41fc421382663bf20fecb5923ad07b615f8ac6838f1164796417182e22f8449441718c76071a0b7c16d02de3de47ba84170a0e31540f88ea3007e124c21887a121a247f47bb416f82de15347bd416f964e05b429c8d47037d05b63c484631cc63ddc7bc800b23fa1ec439a880b1ee1058e0208c4282671f4c7914115883212cc8a08b5680170b6c233815f08c605b4796800b0bbe04540b185230092003c0994163822a05b4796800b0bb63df47bd84631eea13843758f7f1eee105490487a90e4a003c0af81451db20bbc21a863f11b904567bd84631eea045476c850b001605b479685db1efa171c7bf8f7724121eb43a380410a8504560e6816d1e5a002c2ed8f7d0bbe057c2318f7503c213540078f231eee082c90491e90f52445437090e101da4b5c806823d0359002e0af84631eea002c751816d1e5a35dc6bc81151db201240078f7f1eee10540978133039a078479191e9222a03b407b8efd040e058c2b789ef035a0d4c33d87650ed20fd471891071ee2116c70984df067e3dba0b1c16d1e5a14d42609034826705140a080fd0a3504be00787050dfe07b4267825d207a051410b829513ba3c0208acf7b08c63dd40b68f2d200a04240b28efd042a409c6cd8f1302661bfc2d3812f1ef221a408a8870825f3dec0058ea302be124c5c9901f025d04ce0af810902da3cb47bd81651dfa409c0058e3903f1002e0b68f2d03fa07ac76c81330922127c2538f791eea105c0058e6308ce3dec7bb84b3226a44fc3d0400b8266127c7bc84ab092205b479681fd03c63c8c0f58ed901e207bc0e68d771af2058c0b88efd1ef60cd41c58529080e3df47b98f71096a15cc19580dd001504ce0b68f2d03fa07ac76c81331cc605c47bd8f7708c23dd420a8f7f02c63bf429482bf03c63c8c1c58215006a01fc0788f7101ba0c346f78c8b064a) (q (ReplayFast.packedGroup 6 0xfc2e385e10bb6177c7bd8f7d008605fc73181151d4647f44e887ad1eea1d1c6d7404380263cb410a80111ef2001476c800b02ba38e46858c5b02023c8c1c38573039500fe0098f2d002a08540088f791eee10640028ed900164014813825b1cc6060c01a8f7b022a3a8c8fe879f13a21eb43928f750e8e44d428584910a8e2c140534015802a3bf40088f791eee47f40028ed901de00447bc84190966002c80287a90f5a2fdc81c8479233a1f4c8de8f7d1e463dcc306840d216500560028ed91dfa00447bc8f770966002c248803f1eea124c75180151cc6010c56387ad0f6240e439a819f233d00560028ed901de00447bc84b300263cb4005804718da34fc23381cd1e463dec1038985002a1d3a01fcf77007e3a8c0a8801102e63de201fcefd00223de47bb84b300263cb40028ed9001627440f18f23040e3dc42318e63006a037403680150e55004e009820500223de40028ed9001600fc7ba804300a6022c2338e631eee036c0368b5906d9022e7bd80111ef200fc7ba8013000a3b642858417001615dc7bb40538162014c73180051db200fc7ba804300223de400984b5001601b439590d1158e3dda029c0111ef200fc7ba84170026001476c800b08ce3ddc7498f7a807f071c01f8013040a001476c85c902a200d43238c3f08e900fe0028ed9039a07544e88ea2802700447bc801309663dda009c03f1ee6080c0098f7b00223de404180051db2014c731803501b602840514053807e3dcc045808f00a602861958f7080a700fc7b9820300223de404190050f0a1d74883876b015a3a8c0238053039a028418183551ee1014e10180111ef2020c3ae876b0016014a056c203000a3b6400581d500a5028e02d90970c8d023e0308f768117037c7b8405381e63dc201fcf7d200a00fc3068f80807f05b47be8225200a13043a58f711ede0ccc0088f790c923dd47bf86811eee4c8430e866a80771e2c12a878e80273df47bb80111ef2001476c852923fa3bf481d91a48023004c796816f0021004e0028ed900263dd40218011200a35dc6bc803b1d4612fc24f85e109d23ddc2338f7f00a63e0401f932080a7127c25f868d0d1648748fb403f9cc6002c693403b8022119c0428e6301aa398c0098f750022001476c800b1eee0dfc39590d121e62b1c05b82bf233e0efa009c461002300ec751808b008e4014008849f014500460088f7d1ef63ddc0028ed900a63c8c078803b1d46002c0e6803f00263dd2045c0111efa11ac731817d01ba3dc2008c03b1d46127c0088021110500460458f75098a001476c80531e4603c401d8ea31ef6002c80280a3039a26143a780ad00223cb4245834b0ade06b4057820704923bf41ed8e628023001476c8f7b00a63c8c078800b130a1d4c008822301e9022e01d80131d45014e01d8ea3200a12fc24f8053039a47da029d00500763a8c24f84bf23ee00ec75180531efa127c25f8f7b03c63cb424485c9000a3b640058413083a3dd47bb850b0ec5014e2c382ba80773dec0028ed9010a00ec0458f2d01ae07540298f7d011e3c8c2c3900f1eea142c08f8efd1742171c765411fa3f231e4765408f81163cb40298f7d000a3b640ea8f7b01ea088c0088753026500463b7801081173dec0028ed90016023c73180d516ae047c79181d304c6022c0a18f74823f023c731800b1ef63ddc5ab87310e8e1cb4392872b21a211ac0c48f7d000a3b642c3900f1eea142c20a91e10a8e464421a408f9eee3dec0028ed90016118c7ba8f7f0a16047c77e817f039e3df490487a9212a023c71c8f22839f05fc2ed8353204e1c8c78980411221047e7bb8415000a3b642858061045200ec03e800b200a03bc0e78f7d0432078456391e1016e137c08f8a1f11520d847b7826906ed078628587ad0e8e173c2a241cf9b2640ec904405388d606240028ed91ef6002c06b820503aa172411d84630ede3dd471880528313398c06a817d9ef2001476c8e63006a002c036872b21a21e247ba8053a4123dda009c4610942401417880052326401402984a1083a11541788da902fa004c32d89ef052e1ee4308417d89421d52045c0051db2074c078872b0e5a02b48b281ad000a3b640e99005041608247be8f73098a1ebc045416f82de119c731416f82de3ddc0028ed9039e1cac39890d10e8a05f40e681d51d4633344e8858703da3dd20bec00b200a11847ba8f7f26423e041e281891ee221a4079817c839f001473a8ed882df001476c800b08ce398c01a80db10023ddc2338e6301b6001476c80351e46073c005846100da3dd43958b5921a243cc00887d3158e3bf411182be8267001476c81cf01e2002c7bd816f130a04cc73140119ee207fc802886903123e047bb81ff00fe018425d80108313002c1a28f7101e63dca0b7c0051db2036c1318f75201e15bc3e640f583fe001476c80f11dfa03d473180db0f92098c3b28f75035a050e2b7900e81eb001477e8ed901e2002c2318f75130a29743a740f381be1eca01fd2090d0e2612002cf77000a00fc177854a807f00fc26a8004807f050c7bc84b3200a03cc2ea8ea305de3dd4249803f082a03d47bd80050b8e002c56387a90f5a1c943a38433033615220a1d00501e6175475180050b8e002c0b78efd02860afc2ed8f2d03124bec7914189920e336a0b7c2ef1eea03cc00591cf1cc6) (ReplayFast.packedGroup 6 0x43240be902c816b48fc55d40a780ea00bc0088449001e153427a80a7155624a4587835d06f204240878311137d029e0538373181e377c60540a786e61b742a081710db501d6017854d09ea1b441cc86ff0bfd0046007814909ea00bc2a680a700aa444c07b91e9016a315437f83990a961c9c09d919903e240ac334816d04ba14d403a83eb0022066c11c8b551e6902d60a4802f0a9a029c02a854b18aa01c436188c1025e0b62053cc550e0a05240f8832280ef393455d402f805e4152027cc49056e297a017c077087213d43c0804f073e41ac2a6802f00f632340c1404f887209940178077087241ac3828519063a013c053870506460c0406084ac814f055c27a878120d62c9c2a687df027a0c8a017c077087213d43c0906b0a9a00bc3ef88330382497c1398131014e2fcc32990110a5d00be038843909ea1e042a686c3016a09dc01781570a6502d6835854d016a055c0929063020a440a05ac4391121021e01787e125e501de835854d164e10bc04380b507b201da05ac4390a9a10bc04380b5026e153421c84f50f0241ac593888f0fc20bd41fd831d0dfa02ec8258cbd114218ba05dd16b0a6a0a0c2e08e8b057102d627a87810b5a1c1418e840d068e0cf41f982f51eaa00ba053c1cb005d021e21c8087014e440c0ab8890814f0314812854d085e4042043c439024a224203bd08905e21d2c18d4071964e1bcc37886f918aa473404983eb00e241ac09f896880e315343798b270de21be462a91cd01260f6435484f50d6a1ac46d983591a7202aa036c71118ed013e0a4844b005d01361bc8abc804f02d4088401f8be63d72009c6bb13fd002616780090e221044073840b0682085c43680d109a640f41d183d8801300241678013058e0b1400f87130822091c2d9401f803e102403b8079004e03342d9402781a2314c1128070803f007c0d3902700ee01c200fc2430b65004e00482cf058e0b1400f82cd0012021c8b680a7059e003c01382c7058a013c0708d6f01fa004c026839300da3b847738ed506162322009c0bb00260b6207ec2cd001245b41628027059e003c6b787130822177c057804d072502be6678cd10e0d021e16682cf001e009c00482c7058a013c32f8463240d013e027801f072e35bc94b8c6d0e0a09bc66f831b009a039c3d783931dc2130c7758681157640b4157404f872e35bc774801f252e0e4c382804c803f0dec00f80258da6253a00fc6d300ee01e4152802f0a0206e49204009804e0b3c1668669010e007c13d82c300120c741eb831b0e0a09bc66f8c6d1a7e22ac8e24009815e009c167800f059a35bc00481a5004a029c1bd804f01fa3b9c0a58fc881fb2514485402589ae45840d28d6f004a0e4c0a5837b12163f22012cee91dce05c44b8853f02e500260578669004e0b3c00782cd1ade002426b9161004a3ba47708edf1daa0c1451d402582fa035c7b18fa9060a3e52004c0af0cd2009c167800f059a35bc1fa80e1004a00240be804f809e2772004c0091d6a3ea47ca8e0d119e279c193810f0f45013e04382c3059e33dc10b8d5e804b00944ed804e815f021c1618027059e003c1668d6f19ba06641378cdf1886085c07380d1023603f446e80af09863ba430e8eea81fb085c1d183f2810f19a401382cf001e0b346b78979081602ec4ee804d0e264a9407e8199010d03f66b78087034a242c773817d1f91021e07e80d7010d03f60d08c1c809b148c02682bc810f23247734027859e03f420491b119be012400782cd033e0c8c18e802704f219a414f80872229067e0ea82cd033203f4167800f059a10443898409039e07540d2819f0682078488a890b00520bec60e41e1859a012414f8279164e0384020800883ab003c0848d6f0ea22af20e9c3c31545073e0848d6f145606640e9419f833e029a07ec049001e073c07e84f5028d073e167800f00ba116402482cd1ade073c594911506f600a4814866912f227740d0831b1ade3a7c0ea81990729075602781d31436233c42c89e683a7069451b41cf859e039c3be84630a35072e13a82732452415a0e3cc631a5a227c28e41ad8fda0f320d3c21925d5067e0a280490529062646f82e911f1060e18d919b05ad05fe020829a829705c400780150226052c087810902fd05f60b8800f002a044c0a5810f021205f40bfc94506c505f64a289c7137d05ce1b2814b82964c1c578417182e224b42b0892482df13d44d3404f93e606944fc402798da013c013416d801e0eca0a8c2370dfe1ce20a1c5a1162d04fe37884f280cf3b14033413b8a9a069a099c82f240d047e11b86ff0ccd04563e08b3481eb13d409d40f3939e0662077c0d51b6e342206bc8cf13ce044c50d40b78b3e2c7a058c0b1096a12f47f040b19fba12dc7f240af9dca0e3446e40ad827e2d72051c3e7081d028626f8e80813b1834347408f86464a9404e82f5005d022e369811d0a9a4902038c6d30a6e469c2a886b30d6e13e2036c8dd1e95014e17983e5079d010e02780f903ca050201fc5a7013e0ebc19040158d9a0ad2009c21725d500466218d1522923eea005cd151e6900160098f2d00223de40028ed900163ddc2598015007e073402184631eea119c7bd8ac70f5242544c280ed07b5010e73180051db200d40088f791eee002c038403f802a3ddc0098f2d00223de40028ed90016)))) (q (q (ReplayFast.packedGroup 6 0x1d4015800700fd007637d840f109d001e29584b90b5612d400e8303003e0084003802d030e01cc026834300da387c2928b75020206441189133079d013603984b9096a007400f83030042001c016804d0c662dd408082a10301013625c85ab096a007403e801e805b32b46d083071b81008682f833f05f6416c0168e8709ae46248ee401f86063e9400f8cbb000e05ac7af401f9f4a0c0c7c88e43060a01347af401d9f7e3eac00f801d01da040408180ff1e4e14ac70a807306061af482f8f9d060e3ae4072912908f6136c7ec81cd1fa22ccc3b28b5918fd007e7d5801f0a9a01cc7d58e150606149429580211f3a0c1c1828eb91ed2014414440218a5614940c3913300e6385482f833f009e0be411391e31e4e3d0c2ac816d081e01ac37f8ef1080a051200fc07306061494295801f1f3a417c2308f5c803f008470a8303060e0c1475c8f692252007c117404f842a20ea015c07500560c0c2d584bd097202c40038ebd1f420c1c7d7402b897a12e471085ab097a12e405883031f863f8c027802d00560bec0658180809f12f425c80071d7a00cc059806f0e5a45940398fc3030e013c25884890922135404681cd23963d240e88e391e5101d625c84bd1e2e16ac75384b900ee3c12038c071010212e425e8fe307ea12e425e80751f85020603884b9097a3c5a038c4b90b5601c47828ea700ef0c0c03b8f031976001c77d830b1d2901de1818307060a3a540268efa80e301a425a84b900ee02047d2830300e232ec82d82d280e3390c1fa833501ca136c0388f3881030c0c7e280811d523074026c051009901de03b807f897212d403f40819976267203fc3031fb63eb403f8ebb06160c1c7b58cbb1f3d01fe181800680fb01b470f407187ee01c47e8407787ea01d60c3855902d901c61fb830300e2001c75b407186060c2c1838f6519763e62036c1871c71013e06082fb05fa0dbc1408b74808713040ca403f813e406a017c109007d009e08480c6802b29e44b0808913cd00461c18c0100aa00440a283890ba64164355823e80230e0c2248144801300240c680090d962112004c011002a00243ee800f102e01f4038810f02a900260078011008601c4004807f00fa0ec40ee810902a100460138011005e003c404402f80e2009c008802f19622042017c01100e2009c03f807d005e1f5c116806c805f15b4004401180fa02041878011001e00240178709104500be00480110762013c038802f10fe20e407484e720ea28bc5e885390d56489c21f887c805f32c40384011809e01c40088cb10fc90046027800f005e01d40088aa280eb01c4116807f00fa01b608781d6809f15540044043805e005403f807d0ff6013c40b4027804e01fc041887b0016010a013c02700d9013e663884c804f01c400a88551962221c1ba8009005e009c409804e80e300bc403406d801e20aa027c59525190026027801510a200bc401807f00fa07740ed8cb1021208b444087ef216a0022027c02f10060054428807f00fa21dc658888103ba042467c902510dd00264378cc7001100be45880150aaa00ba025c11317a100be0178091109601fc040804b0781013624f8d348097215442583d5108900be01782a30106020444a8cab114d010e6508874805f32dc42d40278392343a00ace73116100260078826800b001418989dc800b001400a886d08c6461400482d500961f0c1594009802a057c0044015800a0b6c16384971a523a144ee400592ba057c00282d50013119c004400587ea4234436801509ae038400282cd09a2028469c89dc800b310c0208fa91d6a3e5484c83271c26280451c87930f220bac85391650e3e00141668f63007a0ce40e683fe802b416c172401199621fda005c00b005e1f6c37f8399023a022c08080110896056c71c854d09ea0d6469786150b9a256c21c85c5207a00540b680c9004e02ea00ac011164e002c4ad8615005e17342a684f506b234bc81f82f1023a022c0ad85c5207a436c3ed86ff0e0a0c8c67f8410801701b42d6800f005e0044225804d028203e407d80750016010c0d2844908522c9c361825f002a0fb431a82df009d00561c48109188602f414281670cae432491f801505d22d82036c06d0e0a0134593831d0cd23cca036c01100ea002c02181a505550136038800b00da002c008800f00ea010c0d28c4309ea153418881090852432431c810700ed010e03a8011089230dc008844906e60632005c071001604b403a802f02da00442a68b270a0e171c0648395056e19cc2a187b721a2010c8e68fc723fa3f0a021c78918b5002e008800f014e195c03a802f02da112c21c854d164e13d406480b500160c4407a81290212473402687e105ea021c0ec8043073501361f58d15009a2af47da835f0159002e03a80c9016a0044017816d089610e42a6825d004e3cf406285191d92002c013825d0fc205b404d8ef702ca24f2062c02f02da003c0648011089610e459385ad028203ec07c80bb019a443479d800b0fbe1f3c09c400b87d6002a05ac0c90022003c017816d089610e42a685971a5e02d410d825d0282009c0e385c301f602ee4448d4b001502d62a68d2f02120324008800f005e05b45938129036a057412f81bb0f6a0fac68a8f351e0e3edc0b48188814f03240538075001e00442248429005e310c05a923f1642) (q (ReplayFast.packedGroup 6 0x434f86a5101900260008467000201ec000869f0d861b14352822b222a03dc299400780f600060008007001a1bec38084e50139000600686a30d3e0024319867f0d7e00046378db91bea35ec06e832905b638043108c43052600c432040018d4e00041e6800d000e1c0c37d86c30e021b14352868f09c2135c272802b0b8616446af846b23fe25ac29c855b0dc200dc0f3825b03f202140d886c10d7e1b0c5df8c3705621262015c6fb0d4e00041e68007202600f2000c001000e003437d87010d1e139419f804280031a8c34f80090c661afc0008c7518c2022464040018d4e0034351869f001218cc0038701008a246c1e5821f0cfe1c0c36086fb0d861b1401584e509ae010c230832505ae0e3c181831f21fa00cc94e8035198a0ef40508000806702bc6e3402b800e087c353800d0d461a7c0048633008a246c1e580330d7e13940218325005637046e780891ae500ae0158468806700d401c803319ae43f4654402b81ba003427080070ab614a429c85ab0cfe0f74399910706ae0fd442780c921c600aa022ced3001900f6207803680130034272800709821a7c37d87010d4a0024299822320fa0342004c00d09ca001c26085ab0df61c042ad868f068600240688219081e007404540378d821afc1c84009868a33b2003c009006e003433f86fb0e02139453484610d1e001c6e58e0b01ba31fc3999107234e372c26d8dfd06561e2c1ab8d4507ea0cd2003c7010df61a3c230853909ae1384272867f234e053426d80071b7a37046dc8039082a12e410884570f521ec4870873500de036c0468d332396013c38781cd03c636546658d13077603c40d54007800e12e401e8df1158e0f8c63f403d89720374108832b00e1001e06e805b1c0e37d463f821106562d644c1800700a1002601b800d234e379c01e8d3709ca36d402d867f0df61c043478ddd0972136c0048dd6807b00348d3803d066a085407584e104c205dc115403d8df61c04059868e806f469c63e8c67001a1bec35f8701006e00f463d8c7500c212e427284d108c21a3c6408c73158e136c3d88c6f0656084403580df18b20cd410a88251ca60d0c02080ad18c100f6633800d0d7e1b0c38086c5029e314407b828f1b7e31341918c5d06161384464403798d6061c0bd931f18f500c63b3875b0f261cd41ab880b07ea057c0b6400d806e0a1c006401f803e327c64a83051935003601b80310d461a7c380862d03d200c400680370d3e1a8c31686c10d7e010482d8a3b014e374c6b683051b6100de01882d6801b00c4006803708c201147078c811b9e38741ee872b21a247845638619097212ec71a897f1c7500de7178c8100621c0c37d87011b9e35a42348e1d01ba00dc0a78783077a38a402b805880571afc362802b0b9604240e9400d9902003401e86190d461a7c03684610c6638743278e0f1b9e0d0c20a80dd114a1cac39990d1220e117c25c8e350cf601fc6a4406d806235a2006c0311ad2320470e8037007a1864351869f08d2373c70086330c9e0374195800d068601bc03680eb0e5638d486882ad256e38a2036c21100d901760c5805c80db12e403640af829e332a01ec03d0ce600c46408dcf1ad2380471a8e3b01ba00dc1958211097a01b2046c0dd01aa327a01ec4c1006202bc0228e0f1902373c6b480dd011a03ac2ed84e9092201bc3969165007a32d46a18e2905523872046cdcf190200c46b480dd015e01146a4806f0e66441c16b807f9b9e38041fb832b0d4e477c1aa807f1b5a0c0c65a833b2006039402183cc808b0234639804518b902be0188c811b9e35a47008e1d01ba00dc006867b0bb621c40378491094e1cb465a91650079003664080371b9e0cac38186c10df61b0c3808d49040602bc2598e291a2e107424e8cb5024200341de40af9902373c06e806c806300c416586bf0d3e1a8c31980af188619cc6c08d8c815f00c4165869f0d4618cc1da40ad8c42310a050ccd90c42331202cc6c10d86107424e8454806300c463582db1bd6377402c86190c3a37b426183430ced01666ed8ddd1b6a037438186c10df61b0c38086c50142016420e8de106924adc05787b10dc21cd40af880a814336d406e8ddb093a028474e8de0814f1afc15b4031806236d46358ded1bd631fc39590d126423772018c2db09860d0c01880ad014e19da056c429101e350a018c34304e210a438186c10df61b0c38086c5015a02c41598cbb054e00c46da8c6b19463664057830701de073482a88b281671bec27b40b18e02365c18f40ad8592029e30c8db518d637746f080391b0502866ed84a71945023601c80371ab9022e36086a70d7e375c6f38ea5072102263108162803309a400c408386be0de46e68d6b0212068c142877f188645b490387050cb21142040c71306ce050a03fc0d906160d4200cc291003101f60f981f680ef174455140759f1a258c85e40738d76352a00dc441111e17d4307801b0c2100ee36990550bf24a3a004c009007501c600482c080db00246f7406b80121d32028c009228500660048018809b0024884402d80124272015cf09032e24f2010c021001628940158c09004209045fc800f075100860158c0900422f140078a9710b22bea015c02b05262fe40798afa8057003c54b4021977a245a00fc01f06120c2c6ca401f9aa20c1c6aa400780e2) (ReplayFast.packedGroup 6 0x2c404340538012003403a80530de600dc01f80bd11063c7c112842501a2352c1a086af00ce18dc2b280790d05014e04480098012019403a803f00a6028c05780ab0016031c04283a481470024026806508de01d401f8065092a002c04240538166068c004804d006b002c051400989ae00d438a801d0b4e027c00480530b6502764ca83ce80eb02748cc820d0c3201e402685ed182a1f542c1807481bb45b404540c9816602bc06440898de61974059802b80562a2203fc089009e01fc173811316a2036e29e921280d701ac8a68aba81b302c40634071850a003c93c8429240e00fc216807081af40b4023405d80b60de2027c06d009e395402e402d923a003c0228047005a40b2046c045022e0142016c00f011a46b4084891d005a01f2046c2530e26103c38981c30212094c2d081f5001a406c8bd8e39123a024c04680e10aa60bfa046c91d0e26070c049800f001a46b404682ed09ba00fc022828d022603566b58058819f02ac01040cd8ade1712065c56f091900862c680208193163c01040c78b220082062c483004102f62dc8020817716ec01040b78b86008205ac5b7004102ce0dd80208163140c01040af8b360082056c597004102ae27e8020800b003c00240a7801e011202dc35f06ba016a038c06f051a01c2051c05f25920192050c377008901d61b8828a802f135c8dd80750e22195c2688d39246a005c1a780e2802f005c0118e5f03de20ec81540758e22195c43691bb09ca134433880d100ea397c1f384db0c1a1b4c29a853708ce1adc0ac40758e22195c27291bb0ce2134406884d709c221b403a87ed014612048e5867b0aa206b2047c65d1122023a04ed127011500fe01f8c36803f00fc00f4083807e020a00ac03f0029024e01f893c811b00fc06b408b807e310a044c03f14c9021601f82b0810300fc2d7407f807e042a03ec03f11b901e601f82b680e300fc507406f807e29e2036c03f143501ae01f8a4480d300fc5244067807e312a032c03f177d018e01f8b6480c300fc612405f807e2fba02ec03f1409016e01f8aca80b300fc59f4057807e2602028c03f13a9013e01f89e6809b00fc6244049a1860342023c03f1649011601f8abc808327bc010403f80820a4c01f404183320a140bf819c806301ec2ad930c805b01ec2b58256805340b4474401d8366049c8604017801a1bcc37b86f50de21be40108017066e0c7400e824b081e10441ec840d23b2122c0fa818f0ee5007600b86f7063a468419b801d05aa1bc435486b308061364049401d802e1bdc00e800f063a1be437a86f3081e44ac8bc8029076e22aa00ec0170dee0c748d0832301320cdc37a830307ea18941dc85d70c46017c1948267003a0e9c2078bb3015600b43ce81ae803b1bc41fa84031a7e024c2b8848b151a30e488d801c802f1bd40e186f500620b44208840b18e202ac261801680630ee401880930de206fc37c86f10de62c9c04f90c112f61e9c03240318df21bc4379830307ea100c03e82cb04fa0e9c04a809f062a18940d4911d01562ecc3068665006219fc0df804d096a1912018c1a907ea4b3c00ec4b100590036040800b008a094c38985a1001e1384006848700622a141278153044a4b12006c00d08ce1bba006c37b059e0b4427080450b42094c542827d075a003478f822504a6118c00785530c1615e400e86e1222a47fc1a58021008206945ed889b1256268c5564041927a30dc62182b7192201043138f1d02d23fa2020c565176a11bc622401d84a6010449e8c3718860adc00e856502fa033c777401d803a189c0b08f1c808301040d2801d17b639c449540458e26070a021c2591ad500fe020820e806300c47c9402f850a00ba000c00113c100f600084f8807300044aa4037800245ba01ac00113b100ce0008b1e80630004254402b80024062011c0010e0d007e55e835f16c900767768edb1de63b5c0118ef4801b00041298713007e401c54490d3081d00261219270800f000405b4003837a17cc2fa84530229000635287010d861afc37d869f0e06000400180090a7201ec3278533029e05e46738cd9077a0b840034009803a38bc0018e330d7e3864327861d02c5001e30e8c428007000400482d10002119c00680090002000c16780068007053c00680090002000c167801d000f361c71786a30d3e1afc70c86330159000e003802b0006000438186c50d8601e40049115005205140fd86e100921c0419185390d3e1afc0318bc90c1a22a400f884f150a2322001c70100560c8c003800d0012000438186c10d461bec35f86c3077a000c46482cf09c2462451d402b8d7e0034003893d0012000436086a30d860b3c0188033006a00ac660860100ce13848c4867280570004023853900121a7c36186c50dc2051402e9115005200ac0314035800214e400487030df61b0c38086c5077a01740bc8d4902d2340a019c0010a72002436186c519ae01740bc8d3d02d233ea018c4630001000e6608ccb0616000a006c00900020034114819300621b0c00080690d821b141c28a8117b624ac556811302e900c60048001001a064c36186c10d8a00c41c2889a80631c040048001001a0b44073821911520c740c986c10d8a00746e38d631b4e0c141c28a36803b119c000400d801a002400080790c1a01ec00e402b801200041c0801c801b))) (q (ReplayFast.packedGroup 6 0x4e01f85f9009a009400f86ff0dea1bf400d86b70d76140401e889101320c8a004c0051275001e002800f000e002c00488df022e05140148009022e4a0c008803912fa40b4300802b11ce08cc7674007917e0016007800b002600840898af302be24fc00283d300a634c400580110026044c579810902be013400f86fd0dfe015c01680b3036e0f7c5ed828d143a14345ce800717d211bc09190b8800b002c0108013022600ec008906f000900b61e6804f1425008600580130022008401b8a8a8043004401640138022004c0078aa3004214f4007802d80ee2a8c11a802c8043002c545401b809a0d6402b90288027002c816801115e6036c5834007809a0044020801300b2001c8148535243e255c93d400d8016007c37f80ab004202cc05b804f018e006c3708371011e0032010c0ab009a007c37f804103be0082004c00b001100de29e8004800300047c54017808a005a011c017006e008c00f4037807e012c023801500a2012402380390dfe00da024c0410a6614d402480aa806f116402b4007800e00da02cc0070135015e00388ae80ab001c52b4053800e2d02028c0070185013e0038a168007219c001404d8ab2000a025d0650005011e3858002808b1b8c00140418da2000a01fc6cf000500ee0038b708073001c12e4035800e23ea018c007120100b60038a6a8057001c4704027800e230a011c6e50005007e1cc80028037001c6a540179932000a00acbbd000500462aa80028013000c5de800f151624fc8168af2800f39cc001400580962a8a001c00b014e000c008806280070054001800700c62dbc001801f000e00141d5824b00f6337c14e40058126395402f4003803e00b40048375000619fc0028017050a1f14026801b0126013c03f80830046016408980708037005c1428969003d005e004801f002e009a002c02b000a006c013c0931846035200dc02b003e005e02d90ad0061001601f828d00d1000e00f8067002e006c0028009014e000c03680591ad60a141468dd9007d000e053800300ce001400f811300690016007801f000a009c001c00f008a019c00f801700060172013c3ab00f9006e016801e800b00e401380050036029a01cc067003e005c0014005803e019c0028034804f019c00f800512d2024a00fc01f00be0044053805124d6018a008c0110005007e00f80070005007e05f81c500c6029c00f827e802b0ba4007801480370a146b5803906f9004600780110016017a008c007008a014408b80d68007029c023800b00220244026802b0006196438286fd0036024c42c805e8037002c2ab824d00be01942f285ab1b7602d2008c011014e002c1ba8015811a017a008c0d7014d002e2a68011001634943ec80d3030a17d402a823f01ee04aa005c041007e002c0078045004e01a2008c00b008200442a58f0b085200fc14c808b001e015a008c54d00221b4c00a844902650056029854d09ea00441ac813712b640a46d5813517fa002c01d82dc8023014c2a6800b164e0104007806108924a4c8ad9085023602a438280ad030a0a1402680b900d601bc00a801b08de0044758406b9966014a030c00f0082002c01f8053021201ac045803f0aca01a4135804480a70104005854d1a4a348c01f8429001e014c04580578bd2181c91f808080a7153468580ad09ea409481486150446130406640418082047a024c219019901063688bcb0da2153c0b74027851a0df401389e28047008c045403980ae045c02c401f815e007c01c80411b760132020c5a500bd00e62d38064803f16ac2d080af0e0a000c2d285a700ca018405f805f09da003c00f803f20da17240e283fc803f168403085a500be02bc02287050006007c7f6809301420a142ad83df1a0e1842006c0cb110602bc0104003801a000c02f84ed00560134023800f008a34c41ae828521260372011c04d00f20bda001c02b00460a1400386110d72000a011c00f0046011201bc3cb0af2076201ac915012500ae004800f008a00fc01a828d0056278c1be842904da021201ac00700d100ae00384dc804734c4023400d8166002400680b501910036004800d0de600e40578023000e00ac01084cd0bba07dc3ca803507a202743f080c1018a029201ad20b012e03143a587de8057002400680070d7602c41e88b3507421222006c0af017a033a004c091000f01340038009001a00ac1f780b30346430401a402b801600ac1e582f30012001c0598037009a06cc0d18fff069a0192015c007016600ac01bc4ed00bd00ae1b48045000e0f241ad80b3034601341bb8fff050a0c84032400780121bcc03a803f0082001c1e782df009a17ac0158086800f00240248037000e177454440378de6002401b800d0092089478f80411a960fc435786b9068218dc026808b00f2405c032404980160122015c65d00550126004800d00e6093402980491a961abc1b89230810f3fc40324073801216840fa879500a601240068d4b0d5e0da41b88515028d014e11083310011012600485a10d760f4417a8049048a22ac3ca877a80931aec004800d1a95010600485a1019e002400685a1008207dc024824504a2014c03980c6809316841e783cd05e61aec39f80bd0041010600485a10132025402080bd010e02ec024408780121684006809900820254112805301b22222020c0410042) (q (ReplayFast.packedGroup 3 0x140078001000e002418187f11226237c2fe88f32332449c1ae8429126224dc93c92a72126046408684ef003234c2004c8df11e6002c46889130086222c47c8091117d001e00280308003001400788df001a00d40008027051a34c40154001800a00340048007001e237c015800111f240b40178d6a8003002c000400d802600240038005001e237c00688f900aa0e72006c00b0026000600380090b4e003c32e809f00221bcc0198017003a07dc0fc802300a21b84000800d08ba12ba009c005001e237c46889eb12550026008800f000a237c0038009125624140058913085a004c91f8930802723cc0098a2f11a1) (ReplayFast.packedGroup 0 0x3002a0044002893b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38108 : (runProg 6 (evenMask 217) (s38108,get4 s38108 0) p38108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h88 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4114,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z710 7),Z5230,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5832 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,(R Z6594 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6022 u116 116),Z1899,Z1899⟩,⟨Z2885,(R Z6890 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4837 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5490 u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6224,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z578,Z4977,Z578,Z578⟩,⟨Z1322,Z5640,Z1322,Z1322⟩,⟨Z2326,(R Z6422 u99 99),Z2326,Z2326⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R Z5288 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5850,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6650 u99 99),Z2623,Z2623⟩⟩,⟨⟨(R Z294 u69 69),(R Z4714 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z902 84),Z5401,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,(R Z6060 u88 88),Z1957,Z1957⟩,⟨(R u121 Z2950 121),(R Z6957 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z467,Z4887,Z467,Z467⟩,⟨(R Z1127 u94 94),(R Z5506 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6272,Z2187,Z2187⟩,⟨Z3323,Z7298,Z3323,Z3323⟩⟩,⟨⟨Z598,Z5019,Z598,Z598⟩,⟨(R u84 Z1431 84),(R Z5734 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2390 126),(R Z6466 u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,(R Z7672 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z785,(R Z5308 u117 117),Z785,Z785⟩,⟨Z1746,(R (R Z5867 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u36 36),Z6718,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4768,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z943,(R Z5421 u91 91),Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6114,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z487,(R Z4922 u91 91),Z487,Z487⟩,⟨(R u71 Z1172 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z6324 u99 99),Z2261,Z2261⟩,⟨Z3380,Z7457,Z3380,Z3380⟩⟩,⟨⟨Z644,(R (R Z5046 u63 63) u127 127),Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5762,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2438 107),(R (R Z6506 u88 88) u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3793,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4563,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z809,Z5334,Z809,Z809⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5978,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2825,(R Z6795 u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4800 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1025,(R Z5461 u91 91),Z1025,Z1025⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6160,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3103,(R (R Z7118 u28 28) u88 88),Z3103,Z3103⟩⟩,⟨⟨Z547,Z4950,Z547,Z547⟩,⟨(R u57 Z1244 57),Z5584,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2281,Z6380,Z2281,Z2281⟩,⟨Z3441,(R Z7527 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z679,Z5202,Z679,Z679⟩,⟨(R Z1578 u63 63),Z5781,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u104 Z2498 104),(R Z6546 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4010,(R Z7822 u99 99),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4191,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R (R Z5246 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5837 u63 63) u127 127),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6616,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,Z4674,Z267,Z267⟩,⟨Z873,Z5380,Z873,Z873⟩,⟨(R (R Z1920 u69 69) u117 117),Z6032,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6894 u99 99),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,Z4861,Z440,Z440⟩,⟨Z1082,(R Z5494 u91 91),Z1082,Z1082⟩,⟨Z2140,Z6234,Z2140,Z2140⟩,⟨(R u126 Z3301 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z583,(R Z4987 u117 117),Z583,Z583⟩,⟨Z1338,(R (R Z5646 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4310 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R Z5294 u117 117),Z758,Z758⟩,⟨Z1712,Z5854,Z1712,Z1712⟩,⟨Z2652,(R Z6666 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z298 u69 69),Z4722,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1965 104),Z6070,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2954 121),(R Z6988 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z473,Z4892,Z473,Z473⟩,⟨(R u7 Z1135 7),Z5513,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2222 107),(R Z6288 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3328,(R Z7382 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z5032 u117 117),Z615,Z615⟩,⟨Z1436,(R Z5739 u117 117),Z1436,Z1436⟩,⟨Z2396,Z6480,Z2396,Z2396⟩,⟨Z3644,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4418 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,(R (R Z5312 u63 63) u127 127),Z795,Z795⟩,⟨(R u100 Z1752 100),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2735,Z6731,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4777,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z969 u91 91),(R Z5428 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2023 71),Z6124,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7072 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z491,Z4931,Z491,Z491⟩,⟨Z1184,Z5566,Z1184,Z1184⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6342 u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3386,(R Z7473 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5050 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1490,Z5769,Z1490,Z1490⟩,⟨Z2461,(R Z6520 u88 88),Z2461,Z2461⟩,⟨Z3800,(R (R Z7764 u28 28) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,Z4578,Z141,Z141⟩,⟨(R u1 Z817 1),Z5350,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z5988 u88 88),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨Z2831,(R Z6839 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4807 u91 91),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1038,(R Z5467 u91 91),Z1038,Z1038⟩,⟨(R u104 Z2080 104),Z6168,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3119 u116 116),(R (R Z7135 u28 28) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z553,(R Z4955 u91 91),Z553,Z553⟩,⟨(R u121 Z1268 121),Z5611,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2285 100),(R Z6394 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3447,(R Z7546 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z687,(R (R Z5207 u63 63) u127 127),Z687,Z687⟩,⟨(R Z1600 u91 91),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4034 u117 117),(R Z7851 u116 116),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4227,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R (R Z5267 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u88 88) u94 94),Z5841,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2608 u116 116),(R Z6624 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z271,(R (R Z4689 u63 63) u127 127),Z271,Z271⟩,⟨(R Z887 u20 20),Z5392,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6899 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,Z4866,Z453,Z453⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5498 u63 63) u91 91) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6248,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3305 126),(R Z7274 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z588,(R Z5008 u117 117),Z588,Z588⟩,⟨Z1353,(R (R Z5652 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2346,Z6446,Z2346,Z2346⟩,⟨Z3546,(R (R Z7645 u28 28) u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,(R Z4329 u91 91),Z35,Z35⟩,⟨Z773,(R Z5299 u117 117),Z773,Z773⟩,⟨(R Z1734 u36 36),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6696 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4731 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z910,Z5410,Z910,Z910⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z479,(R (R Z4897 u63 63) u127 127),Z479,Z479⟩,⟨(R u7 Z1143 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2238 107),Z6304,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3355,(R Z7421 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z625,(R Z5038 u117 117),Z625,Z625⟩,⟨(R u84 Z1440 84),(R Z5743 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u43 43),Z6490,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3651,(R Z7733 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z799,(R Z5320 u91 91),Z799,Z799⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6749,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4783 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1010 84),(R Z5436 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6132 u28 28),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7083,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4937 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1203 u20 20),(R (R Z5571 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2272 107),Z6354,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3413,(R Z7491 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z654,Z5054,Z654,Z654⟩,⟨(R Z1498 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6528 u88 88) u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3866,(R Z7776 u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4585 u63 63) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z840 65),Z5367,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1883,Z5996,Z1883,Z1883⟩,⟨Z2858,(R Z6865 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z392 1),(R Z4811 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1049,(R Z5471 u91 91),Z1049,Z1049⟩,⟨(R u57 Z2100 57),Z6184,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7152 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z561,(R (R Z4962 u91 91) u117 117),Z561,Z561⟩,⟨(R u121 Z1280 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,Z6404,Z2308,Z2308⟩,⟨Z3472,(R (R Z7578 u28 28) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z696,(R Z5215 u91 91),Z696,Z696⟩,⟨(R (R Z1604 u91 91) u127 127),Z5817,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6570,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4045 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4274,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z5274,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6638 u99 99),Z2613,Z2613⟩⟩,⟨⟨Z290,Z4702,Z290,Z290⟩,⟨Z895,Z5397,Z895,Z895⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6052,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4883,Z460,Z460⟩,⟨Z1121,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1121,Z1121⟩,⟨Z2180,(R Z6256 u28 28),Z2180,Z2180⟩,⟨Z3318,Z7280,Z3318,Z3318⟩⟩,⟨⟨Z594,Z5015,Z594,Z594⟩,⟨Z1360,Z5714,Z1360,Z1360⟩,⟨(R u126 Z2382 126),(R Z6454 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,(R Z7653 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4343 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,(R Z5303 u117 117),Z779,Z779⟩,⟨(R u100 Z1740 100),(R Z5863 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2667,Z6708,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),Z4746,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7016 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4901,Z483,Z483⟩,⟨(R u7 Z1149 7),Z5546,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6312 u28 28),Z2242,Z2242⟩,⟨Z3373,(R (R Z7446 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨Z1459,(R Z5748 u117 117),Z1459,Z1459⟩,⟨Z2429,(R Z6498 u88 88),Z2429,Z2429⟩,⟨Z3727,(R Z7738 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4550 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,(R Z5324 u91 91),Z805,Z805⟩,⟨(R Z1788 u36 36),Z5970,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2815 126),(R Z6762 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4794,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5454 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6142 u99 99),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7097 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z526 107),Z4946,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1208 u20 20),Z5578,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6364 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3424,(R Z7518 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5197,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1558,Z5777,Z1558,Z1558⟩,⟨(R u104 Z2488 104),(R Z6536 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3986,(R Z7797 u99 99),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4646 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R (R Z2875 u117 117) u127 127),Z6886,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4825 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1070 u69 69),(R Z5485 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z7198,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z574,Z4971,Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5633,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6412 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7591 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z703 u94 94),(R Z5220 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z5827 u63 63) u127 127),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4115,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R Z5231 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1638,(R Z5833 u117 117),Z1638,Z1638⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6596 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4669 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,Z5377,Z859,Z859⟩,⟨Z1902,(R Z6024 u116 116),Z1902,Z1902⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6891 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),Z4857,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,(R Z5491 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6226 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R Z7231 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z579,(R (R Z4978 u63 63) u127 127),Z579,Z579⟩,⟨Z1328,Z5641,Z1328,Z1328⟩,⟨Z2330,(R Z6424 u99 99),Z2330,Z2330⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z5289,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z6652 u99 99),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z903 84),(R (R Z5402 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,(R Z6062 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2951 121),(R Z6961 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z469,(R (R Z4888 u63 63) u127 127),Z469,Z469⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z5507 u63 63) u91 91) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2188,Z6280,Z2188,Z2188⟩,⟨Z3324,(R Z7322 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z599,(R (R Z5020 u63 63) u127 127),Z599,Z599⟩,⟨Z1432,Z5736,Z1432,Z1432⟩,⟨(R u126 Z2391 126),(R Z6468 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,(R (R Z7688 u28 28) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4366 u63 63) u91 91) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z787,(R (R (R Z5309 u63 63) u117 117) u127 127),Z787,Z787⟩,⟨(R u100 Z1749 100),(R (R Z5868 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6719,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4771,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z944 84),(R Z5423 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6116,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7049,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z488,Z4923,Z488,Z488⟩,⟨(R u71 Z1174 71),(R Z5562 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6328,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3382,(R Z7468 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z646 u69 69),(R Z5047 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5764 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2440 107),(R (R Z6508 u88 88) u99 99),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3794,(R (R Z7753 u28 28) u99 99),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z810,(R Z5336 u117 117),Z810,Z810⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5980,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2826,(R Z6808 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),(R Z4803 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1027,(R Z5462 u91 91),Z1027,Z1027⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6162 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3104,(R Z7128 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z548,(R (R Z4951 u63 63) u127 127),Z548,Z548⟩,⟨(R u57 Z1245 57),(R (R Z5585 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z2282 100),Z6386,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3443,(R (R Z7529 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z680,(R Z5204 u117 117),Z680,Z680⟩,⟨(R Z1579 u63 63),(R (R Z5782 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2500 104),(R Z6548 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z4018,(R Z7829 u99 99),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4197,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z720 7),(R Z5264 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5838,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2596,Z6618,Z2596,Z2596⟩⟩,⟨⟨Z268,(R Z4678 u117 117),Z268,Z268⟩,⟨Z881,(R (R Z5381 u63 63) u127 127),Z881,Z881⟩,⟨(R (R Z1921 u69 69) u117 117),Z6036,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u104 Z2907 104),Z6895,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z446,Z4862,Z446,Z446⟩,⟨Z1088,(R (R Z5495 u91 91) u117 117),Z1088,Z1088⟩,⟨Z2151,Z6236,Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z7253 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z584,Z4989,Z584,Z584⟩,⟨(R Z1339 u94 94),(R Z5648 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨Z3522,(R Z7639 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,Z5296,Z768,Z768⟩,⟨Z1718,Z5855,Z1718,Z1718⟩,⟨Z2657,(R Z6668 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4726 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z907,Z5406,Z907,Z907⟩,⟨(R u104 Z1966 104),Z6072,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2955 121),(R (R Z6990 u88 88) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,(R (R Z4893 u63 63) u127 127),Z476,Z476⟩,⟨(R u7 Z1137 7),(R Z5517 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2225 107),Z6292,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3351,Z7407,Z3351,Z3351⟩⟩,⟨⟨Z620,Z5033,Z620,Z620⟩,⟨(R u84 Z1437 84),Z5740,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3645,(R (R Z7712 u88 88) u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4419 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z796,(R Z5314 u91 91),Z796,Z796⟩,⟨(R u100 Z1753 100),(R (R Z5872 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6733,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4780 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z998 84),(R Z5429 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6126 u88 88),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u57 Z3022 57),Z7073,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z492,(R Z4933 u117 117),Z492,Z492⟩,⟨Z1196,Z5567,Z1196,Z1196⟩,⟨(R u107 Z2269 107),(R Z6344 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3388,Z7475,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u69 69),(R Z5051 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1495 u94 94),(R Z5770 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6522 u88 88),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3823,(R Z7765 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4579,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),(R (R Z5351 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5990 u28 28),Z1871,Z1871⟩,⟨Z2848,(R (R Z6841 u28 28) u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4808 u91 91),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1041,(R Z5468 u91 91),Z1041,Z1041⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨Z3120,(R Z7136 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z555,(R Z4956 u91 91),Z555,Z555⟩,⟨(R u121 Z1270 121),Z5612,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2286 100),(R Z6396 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3469,(R Z7548 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z689,(R Z5211 u91 91),Z689,Z689⟩,⟨(R (R Z1601 u91 91) u127 127),Z5786,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4239 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),Z5270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5842 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2610 u116 116),Z6628,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z272,(R (R Z4690 u63 63) u127 127),Z272,Z272⟩,⟨(R u84 Z891 84),Z5394,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1931,Z6044,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,(R (R Z4867 u63 63) u127 127),Z456,Z456⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5499 u91 91) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6250 u88 88),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3306 126),(R Z7275 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z589,Z5009,Z589,Z589⟩,⟨Z1355,Z5710,Z1355,Z1355⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3547,(R Z7648 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4330 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,Z5300,Z774,Z774⟩,⟨(R Z1735 u36 36),Z5860,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6698,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4734,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,(R (R Z5411 u63 63) u127 127),Z915,Z915⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6997 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z480,(R Z4898 u117 117),Z480,Z480⟩,⟨(R u7 Z1145 7),Z5543,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6306 u88 88),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3357,(R Z7440 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z628,Z5039,Z628,Z628⟩,⟨(R Z1443 u91 91),Z5744,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6492,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3663,(R (R Z7734 u28 28) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4466 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,(R Z5321 u91 91),Z800,Z800⟩,⟨Z1758,Z5960,Z1758,Z1758⟩,⟨(R u126 Z2809 126),Z6751,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,Z4788,Z334,Z334⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5437 u91 91),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u104 Z2064 104),Z6134,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7084 u88 88),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4941,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1205 u20 20),Z5575,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6356,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3415,Z7497,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z5055 u63 63) u127 127),Z657,Z657⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨(R u104 Z2482 104),(R Z6530 u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3868,(R Z7778 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4586 u63 63) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z843 65),Z5368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R (R Z2872 u117 117) u127 127),Z6880,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1051,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1051,Z1051⟩,⟨(R u57 Z2102 57),Z6188,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7156 u99 99) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z564,(R Z4963 u91 91),Z564,Z564⟩,⟨(R Z1282 u91 91),Z5630,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2310,(R Z6406 u88 88),Z2310,Z2310⟩,⟨Z3488,(R Z7588 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z699 u94 94),(R Z5216 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5818,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),Z6572,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4286,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R Z5847 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2614,(R Z6644 u99 99),Z2614,Z2614⟩⟩,⟨⟨Z291,(R (R Z4706 u63 63) u127 127),Z291,Z291⟩,⟨Z897,Z5398,Z897,Z897⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6054,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z6936 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,Z4884,Z461,Z461⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5503 u91 91) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2183,Z6260,Z2183,Z2183⟩,⟨Z3319,(R Z7288 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z595,Z5016,Z595,Z595⟩,⟨(R (R Z1363 u28 28) u155 155),Z5715,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2384 126),(R Z6456 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,Z7659,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4346 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,Z5305,Z780,Z780⟩,⟨(R u100 Z1741 100),(R Z5864 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,(R Z6710 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),Z4748,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z940 u20 20),(R (R Z5416 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z7018 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,(R (R Z4902 u63 63) u127 127),Z484,Z484⟩,⟨(R u71 Z1167 71),(R Z5547 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z6316,Z2254,Z2254⟩,⟨Z3375,(R Z7447 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z635,(R Z5043 u117 117),Z635,Z635⟩,⟨Z1461,Z5750,Z1461,Z1461⟩,⟨Z2431,(R Z6500 u88 88),Z2431,Z2431⟩,⟨Z3729,(R (R Z7739 u28 28) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z806,(R (R (R Z5326 u63 63) u91 91) u127 127),Z806,Z806⟩,⟨(R (R Z1789 u36 36) u43 43),Z5972,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 Z2816 126),(R Z6783 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4795 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z5458 u91 91),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u104 Z2070 104),(R Z6144 u99 99),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7105 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z532 107),Z4947,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1235,(R (R Z5580 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6368,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3425,(R (R Z7520 u88 88) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5198,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1564,(R (R Z5778 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u104 Z2489 104),(R Z6538 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R Z3990 u91 91),(R Z7819 u99 99),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4647 u63 63) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z851 65),(R (R Z5372 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,Z6014,Z1895,Z1895⟩,⟨(R Z2876 u127 127),Z6887,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4832,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5487 u63 63) u91 91) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),Z6202,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),(R Z7208 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z575,Z4972,Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5635,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6414,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3500,(R Z7593 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5828 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2556 u117 117),Z6588,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4118 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z5233,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6600,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R (R Z4670 u63 63) u127 127),Z247,Z247⟩,⟨Z864,(R Z5378 u117 117),Z864,Z864⟩,⟨Z1908,Z6028,Z1908,Z1908⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6892,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4858 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1077,(R Z5492 u91 91),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6228 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R (R Z7241 u88 88) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z580,Z4983,Z580,Z580⟩,⟨(R Z1336 u94 94),(R (R Z5642 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3517,(R Z7612 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),(R (R Z5291 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2631,Z6660,Z2631,Z2631⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z904 84),Z5403,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1961 104),(R Z6064 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2952 121),Z6978,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z470,Z4889,Z470,Z470⟩,⟨Z1129,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1129,Z1129⟩,⟨(R u107 Z2219 107),Z6284,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3325,(R Z7353 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z605,Z5030,Z605,Z605⟩,⟨(R u84 Z1434 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,(R (R (R Z7690 u28 28) u88 88) u99 99),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z788,Z5310,Z788,Z788⟩,⟨(R u100 Z1750 100),(R Z5869 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2731,(R Z6720 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z327 71),Z4774,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z947 84),(R Z5425 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),Z6118,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z489,Z4926,Z489,Z489⟩,⟨(R u71 Z1175 71),Z5564,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6338,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3384,(R Z7470 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R Z647 u69 69),Z5048,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1484,(R (R Z5767 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2451 u127 127),(R Z6512 u88 88),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3795,(R Z7755 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,Z5338,Z811,Z811⟩,⟨(R u100 Z1859 100),Z5984,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2828,Z6814,Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4805 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1030,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1030,Z1030⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6164 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3116,(R (R Z7130 u28 28) u99 99),Z3116,Z3116⟩⟩,⟨⟨Z550,(R Z4952 u91 91),Z550,Z550⟩,⟨(R u57 Z1248 57),(R (R Z5586 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2283 100),Z6388,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3445,(R Z7532 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z683,Z5205,Z683,Z683⟩,⟨Z1581,(R Z5783 u117 117),Z1581,Z1581⟩,⟨Z2503,(R Z6554 u28 28),Z2503,Z2503⟩,⟨Z4023,(R Z7831 u99 99),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4221,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z5265,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u94 94),(R Z5839 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2605,Z6620,Z2605,Z2605⟩⟩,⟨⟨Z269,Z4682,Z269,Z269⟩,⟨Z882,Z5390,Z882,Z882⟩,⟨(R (R Z1922 u69 69) u117 117),Z6038,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u104 Z2912 104),Z6897,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z450,Z4863,Z450,Z450⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5496 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6240,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R (R Z7255 u28 28) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z585,(R (R Z4990 u63 63) u127 127),Z585,Z585⟩,⟨(R Z1340 u94 94),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2344,(R Z6442 u116 116),Z2344,Z2344⟩,⟨Z3524,(R (R Z7641 u88 88) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4325 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z770,(R (R Z5297 u63 63) u127 127),Z770,Z770⟩,⟨Z1729,(R (R Z5856 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R Z2660 u99 99) u116 116),Z6672,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4729 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z908,(R (R Z5407 u63 63) u127 127),Z908,Z908⟩,⟨Z1968,(R Z6074 u99 99),Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R Z6992 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z477,Z4895,Z477,Z477⟩,⟨(R u7 Z1139 7),(R (R Z5520 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6296,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R u84 Z1438 84),Z5741,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2403,(R Z6486 u116 116),Z2403,Z2403⟩,⟨Z3647,(R (R Z7714 u88 88) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z797,(R Z5316 u91 91),Z797,Z797⟩,⟨(R u100 Z1754 100),Z5954,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6738 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),Z4781,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2058 104),(R Z6128 u88 88),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3033 57),Z7078,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨Z1197,(R Z5568 u117 117),Z1197,Z1197⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6348,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3390,(R Z7484 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z5052 u117 117),Z652,Z652⟩,⟨(R Z1496 u94 94),Z5771,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6524 u88 88),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3824,(R (R Z7768 u28 28) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4582,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z825 1),Z5363,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1877,(R Z5992 u28 28),Z1877,Z1877⟩,⟨(R Z2850 u63 63),(R Z6844 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z387,(R (R Z4809 u91 91) u117 117),Z387,Z387⟩,⟨Z1044,(R (R Z5469 u91 91) u117 117),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u116 116),(R Z7150 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z557,(R Z4960 u91 91),Z557,Z557⟩,⟨(R u121 Z1271 121),Z5614,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,Z6398,Z2287,Z2287⟩,⟨Z3470,Z7561,Z3470,Z3470⟩⟩,⟨⟨Z691,(R Z5212 u91 91),Z691,Z691⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6566 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4254 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),Z5272,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6630 u99 99),Z2611,Z2611⟩⟩,⟨⟨Z287,(R (R Z4691 u63 63) u127 127),Z287,Z287⟩,⟨(R u84 Z892 84),Z5395,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6046,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),(R Z6910 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,(R Z4879 u117 117),Z457,Z457⟩,⟨Z1108,(R Z5500 u91 91),Z1108,Z1108⟩,⟨Z2171,(R Z6252 u88 88),Z2171,Z2171⟩,⟨(R Z3315 u127 127),(R (R Z7276 u99 99) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z591,(R (R Z5011 u63 63) u127 127),Z591,Z591⟩,⟨Z1358,Z5711,Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z6450 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,(R (R Z7650 u28 28) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4331 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5301,Z777,Z777⟩,⟨(R Z1736 u36 36),(R (R Z5861 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6702 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4743,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z917,(R Z5413 u117 117),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z6094 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z481,(R Z4899 u117 117),Z481,Z481⟩,⟨(R u7 Z1146 7),Z5544,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6308 u88 88),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3359,(R Z7444 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z629,Z5040,Z629,Z629⟩,⟨Z1447,Z5745,Z1447,Z1447⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6494 u28 28) u88 88),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3666,(R Z7735 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4467 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,(R Z5322 u91 91),Z801,Z801⟩,⟨Z1763,Z5964,Z1763,Z1763⟩,⟨(R u126 Z2812 126),(R Z6754 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4791,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5440 u91 91),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6136,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),Z4942,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1206,(R (R Z5576 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u107 Z2274 107),(R Z6358 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3417,Z7508,Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z5056 u63 63) u127 127),Z663,Z663⟩,⟨Z1554,(R Z5775 u117 117),Z1554,Z1554⟩,⟨(R u104 Z2485 104),(R Z6532 u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3974,Z7793,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4587 u63 63) u127 127),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z845 65),(R Z5369 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R Z6002 u99 99),Z1888,Z1888⟩,⟨(R (R Z2873 u117 117) u127 127),Z6884,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4823,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1054,(R Z5482 u91 91),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6192 u88 88),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7172 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1288,(R (R Z5631 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2313,(R Z6408 u88 88),Z2313,Z2313⟩,⟨Z3491,(R Z7589 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5218 u91 91) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1606,(R (R Z5822 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6574 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4290,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R (R Z5276 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5848 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R (R Z6646 u99 99) u116 116),Z2619,Z2619⟩⟩,⟨⟨Z292,(R (R Z4707 u63 63) u127 127),Z292,Z292⟩,⟨Z899,(R Z5399 u117 117),Z899,Z899⟩,⟨(R u104 Z1951 104),Z6056,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6937,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z462,(R Z4885 u117 117),Z462,Z462⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5504 u91 91) u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2185,Z6264,Z2185,Z2185⟩,⟨Z3320,(R Z7292 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z596,(R Z5017 u117 117),Z596,Z596⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5716 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7667 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4350 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z782,(R (R Z5306 u63 63) u127 127),Z782,Z782⟩,⟨Z1743,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨Z2671,Z6713,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4749,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z941 u20 20),(R (R Z5417 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),Z6108,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),(R Z7021 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z485,(R (R Z4903 u63 63) u127 127),Z485,Z485⟩,⟨(R u71 Z1169 71),Z5548,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z6318,Z2255,Z2255⟩,⟨Z3376,(R Z7449 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z637,Z5044,Z637,Z637⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5751 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R Z6502 u88 88),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3754,(R Z7740 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4561,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z807,Z5327,Z807,Z807⟩,⟨(R (R Z1790 u36 36) u43 43),Z5974,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u126 Z2818 126),Z6789,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4797,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5459 u91 91),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u104 Z2071 104),Z6148,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7107 u88 88),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4948 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1239 57),(R Z5582 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2278 107),Z6370,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5200,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R Z5779 u117 117),Z1574,Z1574⟩,⟨Z2490,(R (R Z6542 u28 28) u99 99),Z2490,Z2490⟩,⟨Z3999,(R Z7820 u99 99),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4651,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),Z5374,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z6018,Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),Z6888,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4835,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5488 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6208 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z576,Z4973,Z576,Z576⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2323,Z6416,Z2323,Z2323⟩,⟨Z3501,(R Z7594 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z705,Z5222,Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5829,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z6590,Z2560,Z2560⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4119 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R (R Z5234 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R (R Z5836 u63 63) u127 127),Z1642,Z1642⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6602 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,(R (R Z4671 u63 63) u127 127),Z265,Z265⟩,⟨Z869,Z5379,Z869,Z869⟩,⟨(R Z1919 u69 69),Z6030,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6893,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,Z4860,Z436,Z436⟩,⟨Z1079,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1079,Z1079⟩,⟨Z2136,Z6232,Z2136,Z2136⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7248 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z582,Z4985,Z582,Z582⟩,⟨(R Z1337 u94 94),Z5644,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z6434,Z2336,Z2336⟩,⟨Z3519,(R Z7621 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z754,Z5292,Z754,Z754⟩,⟨(R Z1706 u99 99),(R Z5853 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,Z6664,Z2632,Z2632⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z905 84),(R Z5404 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2953 121),(R Z6980 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z472,Z4891,Z472,Z472⟩,⟨(R u7 Z1132 7),Z5510,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2221 107),(R Z6286 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3326,(R Z7377 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z609,Z5031,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5738,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),Z6478,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,(R (R Z7693 u28 28) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4414,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z794,(R (R Z5311 u63 63) u127 127),Z794,Z794⟩,⟨(R u100 Z1751 100),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2732,(R Z6721 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z328 71),Z4776,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z950 84),(R (R Z5427 u91 91) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2019 71),Z6120,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7059,Z3018,Z3018⟩⟩,⟨⟨Z490,Z4927,Z490,Z490⟩,⟨(R Z1177 u88 88),(R (R Z5565 u63 63) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6340,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3385,(R (R Z7472 u99 99) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z649 u69 69),Z5049,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1487,Z5768,Z1487,Z1487⟩,⟨Z2454,(R Z6518 u88 88),Z2454,Z2454⟩,⟨Z3799,(R Z7758 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5339 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5986 u88 88),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2829,(R Z6818 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),(R Z4806 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1032,(R Z5466 u91 91),Z1032,Z1032⟩,⟨(R u104 Z2076 104),Z6166,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3118 u116 116),(R Z7133 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z551,(R Z4953 u91 91),Z551,Z551⟩,⟨(R u57 Z1254 57),Z5606,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2284,Z6392,Z2284,Z2284⟩,⟨Z3446,Z7535,Z3446,Z3446⟩⟩,⟨⟨Z685,Z5206,Z685,Z685⟩,⟨Z1582,(R Z5784 u117 117),Z1582,Z1582⟩,⟨Z2507,(R Z6558 u28 28),Z2507,Z2507⟩,⟨Z4026,(R Z7842 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4226,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),Z5266,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5840,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2607 u116 116),(R Z6622 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z270,Z4686,Z270,Z270⟩,⟨(R Z885 u20 20),Z5391,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6040,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2926 u88 88) u116 116),Z6898,(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z452,Z4865,Z452,Z452⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5497 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3304 126),(R Z7272 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z586,Z5006,Z586,Z586⟩,⟨Z1352,(R (R Z5651 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2345,(R Z6444 u116 116),Z2345,Z2345⟩,⟨Z3545,(R Z7643 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4327 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z771,Z5298,Z771,Z771⟩,⟨Z1731,(R Z5858 u117 117),Z1731,Z1731⟩,⟨(R Z2661 u116 116),(R Z6694 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4730 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z909,Z5409,Z909,Z909⟩,⟨Z1975,(R Z6076 u99 99),Z1975,Z1975⟩,⟨(R u121 Z2957 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z478,Z4896,Z478,Z478⟩,⟨(R u7 Z1141 7),Z5540,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6300,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3353,Z7419,Z3353,Z3353⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨Z1439,(R (R Z5742 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2405,(R Z6488 u116 116),Z2405,Z2405⟩,⟨Z3649,(R (R Z7717 u88 88) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4457,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,(R Z5319 u91 91),Z798,Z798⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6744,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),Z4782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1004 84),(R Z5433 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6130 u28 28),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u121 Z3046 121),(R Z7080 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,(R (R Z4936 u63 63) u127 127),Z514,Z514⟩,⟨Z1202,Z5569,Z1202,Z1202⟩,⟨(R u107 Z2271 107),Z6352,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3412,(R Z7488 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z653,(R (R (R Z5053 u63 63) u117 117) u127 127),Z653,Z653⟩,⟨(R Z1497 u94 94),Z5772,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z6526 u88 88) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3854,Z7772,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4583,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z827 1),Z5366,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z5994,Z1879,Z1879⟩,⟨Z2857,(R (R Z6846 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R Z4810 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1046,(R Z5470 u91 91),Z1046,Z1046⟩,⟨(R u57 Z2091 57),Z6180,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3123 u116 116),Z7151,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z559,(R Z4961 u91 91),Z559,Z559⟩,⟨(R u121 Z1279 121),Z5615,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z693,(R Z5214 u91 91),Z693,Z693⟩,⟨(R Z1603 u127 127),(R (R Z5788 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2524 57),(R Z6568 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4263,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R Z5273 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5844,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),(R Z6632 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z288,Z4698,Z288,Z288⟩,⟨(R u84 Z894 84),(R (R Z5396 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6048,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z6922 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,(R (R Z4882 u63 63) u127 127),Z459,Z459⟩,⟨Z1112,(R Z5501 u91 91),Z1112,Z1112⟩,⟨Z2177,(R Z6254 u28 28),Z2177,Z2177⟩,⟨Z3317,(R Z7277 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z593,Z5013,Z593,Z593⟩,⟨Z1359,(R Z5713 u117 117),Z1359,Z1359⟩,⟨(R u126 Z2380 126),(R Z6452 u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,Z7652,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4342 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,(R (R Z5302 u63 63) u127 127),Z778,Z778⟩,⟨(R u100 Z1739 100),(R (R Z5862 u63 63) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2665 u99 99),(R Z6704 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4745,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z935,(R (R (R Z5414 u63 63) u117 117) u127 127),Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z6096 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7002 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z482,(R (R (R Z4900 u63 63) u117 117) u127 127),Z482,Z482⟩,⟨(R u7 Z1148 7),Z5545,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6310 u28 28),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3372,(R Z7445 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z631,(R (R Z5041 u63 63) u127 127),Z631,Z631⟩,⟨Z1458,(R (R Z5746 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u107 Z2428 107),(R (R Z6496 u28 28) u88 88),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3725,(R Z7737 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4539 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z803,(R (R Z5323 u91 91) u117 117),Z803,Z803⟩,⟨(R (R Z1787 u36 36) u43 43),Z5968,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u126 Z2813 126),Z6760,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4793,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6138,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3079,(R Z7093 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u107 Z523 107),Z4944,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1207 u20 20),(R Z5577 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2275 107),(R Z6360 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3422,(R Z7510 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5193 u91 91),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1555,Z5776,Z1555,Z1555⟩,⟨Z2487,(R Z6534 u28 28),Z2487,Z2487⟩,⟨Z3983,(R Z7796 u116 116),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4643,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z6004 u99 99),Z1893,Z1893⟩,⟨(R Z2874 u117 117),Z6885,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1060,(R Z5483 u91 91),Z1060,Z1060⟩,⟨(R u121 Z2115 121),(R Z6196 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z7192 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,Z4968,Z573,Z573⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5632,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6410 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3495,(R (R Z7590 u28 28) u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z702 u94 94),(R Z5219 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1614,Z5823,Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z6576 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z5286,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R (R Z6648 u99 99) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z293,(R Z4710 u117 117),Z293,Z293⟩,⟨(R u84 Z901 84),Z5400,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1954 104),(R Z6058 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z464,Z4886,Z464,Z464⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2186,(R Z6268 u99 99),Z2186,Z2186⟩,⟨Z3322,(R Z7297 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z597,Z5018,Z597,Z597⟩,⟨(R (R Z1365 u28 28) u155 155),Z5732,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z7669 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4362 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z783,(R Z5307 u117 117),Z783,Z783⟩,⟨Z1744,Z5866,Z1744,Z1744⟩,⟨Z2677,Z6717,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4750 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z942 u20 20),(R Z5418 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6112,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7038,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z4921,Z486,Z486⟩,⟨(R u71 Z1171 71),Z5549,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z6320,Z2258,Z2258⟩,⟨Z3378,(R (R Z7451 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z641,Z5045,Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5752 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2434 107),(R Z6504 u88 88),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3756,(R (R Z7748 u28 28) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4562,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z808,Z5333,Z808,Z808⟩,⟨(R Z1791 u43 43),Z5976,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2821 u117 117),Z6794,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4798 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,(R (R Z5460 u91 91) u117 117),Z1023,Z1023⟩,⟨(R u104 Z2072 104),Z6158,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7108 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z546,Z4949,Z546,Z546⟩,⟨(R u57 Z1242 57),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),(R Z6376 u99 99),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3428,(R (R Z7524 u28 28) u99 99),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5201,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1577 u63 63),Z5780,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 Z2495 104),(R (R Z6544 u28 28) u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z4006,(R (R Z7821 u99 99) u116 116),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z6020,Z1898,Z1898⟩,⟨Z2878,Z6889,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4836,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5489 u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6212,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7220 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z577,(R Z4975 u117 117),Z577,Z577⟩,⟨Z1316,(R (R Z5637 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2325,Z6420,Z2325,Z2325⟩,⟨Z3503,(R (R Z7595 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z5227,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5831 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2564,Z6592,Z2564,Z2564⟩,Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38108 ok38108)
