import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 7453151213295266594824) (lf 57349)) (node (lf 56628540203047) (lf 126450951569419) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 8412679166894570913844) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108012517094375590) (lf 9150611993433217990732) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 1035922481624170540) (lf 7010501415318493364236) (lf 106507)) (node (lf 3288719399) (lf 8412580072309605793816) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 8412679167994082541622) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1035953267077333092) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 119856096297018) (lf 84672461881366) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 810742499382820908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531270608053633044) (lf 1117012562409111610) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 1130494776001740822) (lf 3260687) (lf 3260687))) (node (node (lf 1812111373) (lf 1035940071326973963) (lf 7010528451209908797478) (lf 1812111373)) (node (lf 4362592305) (lf 8486484153190006341676) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195727) (lf 1035933474525855808) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 1130534359763107882) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 819738704125280280) (lf 7453223270889304653832) (lf 1335431)) (node (lf 1368201) (lf 6641602569237720039448) (lf 1368201) (lf 1368201)) (node (lf 44535120437257) (lf 1026919679543509044) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 1008922873220038740) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046280383705464964) (lf 954862086377865268) (lf 104463000387596) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8412634115505134338072) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1026920779055136822) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 1130507969201946632) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 8456192011) (lf 111060741341206) (lf 117110136283269)) (node (lf 12282405017) (lf 981879282807029804) (lf 12282405017) (lf 12282405017)) (node (lf 12618104419007622332438) (lf 7527172407557188288576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244321) (lf 1130511268944838682) (lf 3244321) (lf 3244321))) (node (node (lf 532505) (lf 1008923973335646294) (lf 7305766430581369323562) (lf 532505)) (node (lf 13624729795) (lf 1116987274044571692) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 954873079279550536) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 1130517868430622782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 1026904284635267079) (lf 104462731952136) (lf 2483200005)) (node (lf 96218878664867) (lf 7379508360984463310872) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829174317131) (lf 100064014319670) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438291503) (lf 8486529212276024311894) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837190414745734) (lf 1116991672963498036) (lf 6051225691885624573972) (lf 927837190414745734)) (node (lf 11879686289) (lf 963853890255241240) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 1116998268757737530) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 1130493675819008012) (lf 2056381) (lf 2056381))) (node (node (lf 118209782161559) (lf 1026926277485690944) (lf 8191120065332397817882) (lf 118209782161559)) (node (lf 1116998272919437464) (lf 7822320301741961707564) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 52232909840411) (lf 918839884214009920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 1103492970386636836) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 1026940571136852058) (lf 111062486171696) (lf 11476967587)) (node (lf 125908377182403) (lf 7822284277342989189172) (lf 125908377182403) (lf 125908377182403)) (node (lf 55531981545509) (lf 1026930673317609544) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342687) (lf 16443293766) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 5682263784414951669772) (lf 581639)) (node (lf 103915728511147) (lf 819738703521300504) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982089117834) (lf 9150485880549023481910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 1026940570264436826) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1035927976698888203) (lf 96766955749396) (lf 14027202705)) (node (lf 12148170899) (lf 1035911485635477528) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1117004865827602490) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 1130488178797658132) (lf 3449251) (lf 3449251))) (node (node (lf 10268876937) (lf 1026930675263766600) (lf 122056126218266) (lf 10268876937)) (node (lf 69823350956087) (lf 918828890439909420) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 963875881829974080) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 1130517866820010022) (lf 3359035) (lf 3359035))) (node (node (lf 10773348927598900822020) (lf 123154362876000) (lf 122058944790596) (lf 10773348927598900822020)) (node (lf 1630279) (lf 900818889976905780) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 8486466156383682871372) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162479) (lf 2056296) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286727) (lf 3416479) (lf 7010438362724686807048) (lf 286727)) (node (lf 88859811120685952352403462) (lf 1117019160754192486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 8412697181293080428596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498697) (lf 1117004865827848268) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 7305658327697637818380) (lf 1155211)) (node (lf 4228243499) (lf 864774699795087384) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 963870384271835190) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 1117019159479009382) (lf 2007253) (lf 2007253))) (node (node (lf 5704425491) (lf 125353654517818) (lf 91269531746326) (lf 5704425491)) (node (lf 11437512784544503480342) (lf 7527091331768779194412) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510330671253) (lf 123152416636986) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211543) (lf 1130514567211335702) (lf 3211543) (lf 3211543))) (node (node (lf 253975) (lf 963886877550231636) (lf 7453340380972290916390) (lf 253975)) (node (lf 12953559217) (lf 8412724198492798189612) (lf 12953559217) (lf 12953559217)) (node (lf 123160269373646) (lf 105561572851776) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457353) (lf 1130512369932877872) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 864774700399067160) (lf 7453232278088559411208) (lf 1597579)) (node (lf 1450121) (lf 7379472332187444281368) (lf 1450121) (lf 1450121)) (node (lf 12101532526851584983048) (lf 98964503085108) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 876645) (lf 1026937271729553492) (lf 876645) (lf 876645))) (node (node (lf 647199) (lf 1008905281637974068) (lf 108861046964236) (lf 647199)) (node (lf 1450033) (lf 918817895323631640) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1116992771199942710) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 1130514566271811592) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 954868679756480519) (lf 122055857782806) (lf 7822230218758660702340)) (node (lf 1499289) (lf 1116987273641410604) (lf 1499289) (lf 1499289)) (node (lf 118211661586583) (lf 8265042170506912530496) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227941) (lf 1130517866014703642) (lf 3227941) (lf 3227941))) (node (node (lf 794689) (lf 1035945571099918422) (lf 7453376411968333201450) (lf 794689)) (node (lf 15235375299) (lf 8412535051706494795828) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 8265105225299742343240) (lf 6913024067) (lf 6913024067)) (node (lf 3408215) (lf 138001460822078) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 1035911484024225803) (lf 7453376393276635529224) (lf 11074084997)) (node (lf 94569476931722) (lf 8412526029114077249560) (lf 94569476931722) (lf 94569476931722)) (node (lf 58829979639883) (lf 7896071254737473241142) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 1035945569153761366) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 100064886734902) (lf 7010456383720266088468) (lf 3288473613)) (node (lf 1581233) (lf 9150566928849641881624) (lf 1581233) (lf 1581233)) (node (lf 123709085556937) (lf 981894675969933370) (lf 123709085556937) (lf 123709085556937)) (node (lf 137455329837244) (lf 1103478675124649996) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 7896026202252887867526) (lf 1116998269764829248) (lf 7305766421785276301338) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 8486403088396713525292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 8043735284817523802176) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 1130525563267301412) (lf 3260721) (lf 3260721))) (node (node (lf 12013854883) (lf 119853881704459) (lf 11812012080) (lf 12013854883)) (node (lf 117111478853765) (lf 8412580087702768582708) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9150620998433449492552) (lf 6778560549) (lf 6778560549)) (node (lf 3490145) (lf 1130534361642156102) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 900814492802809900) (lf 7305577262904345001996) (lf 1630343)) (node (lf 103915460059277) (lf 954846689523875864) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 8412634131997808754742) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 119855224012890) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 107762072190996) (lf 1812111379)) (node (lf 1482805) (lf 810742494819418156) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1026937269984591930) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 1130494775867523092) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 109958276907015) (lf 7453232293481722200100) (lf 3959644179)) (node (lf 34638576148511) (lf 8486457131592242069548) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 981890278997311552) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 137999850209318) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 1117015862219309152) (lf 114362497499206) (lf 125906229436579)) (node (lf 56630687899719) (lf 8412634130898297126964) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 8265123241897275113548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3482023) (lf 138004682096744) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 675614717875765256) (lf 548899)) (node (lf 127005875298467) (lf 136347495776267) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8412724202890844700724) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 963886876946251860) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 98959939239947) (lf 7305676342096147333132) (lf 1155085)) (node (lf 7449600047) (lf 8043681219631762702360) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 1130480481410842632) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 7114014727) (lf 7305766419586253045782) (lf 46732801155093)) (node (lf 12819292327) (lf 8412535047308448284716) (lf 12819292327) (lf 12819292327)) (node (lf 9003002017000365523092) (lf 125351439925306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408153) (lf 1130525562327777302) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 116555346771979) (lf 8191246172719034187814) (lf 4228112411)) (node (lf 5033730115) (lf 8486529189186280128556) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 8486421118188385828936) (lf 6510338129) (lf 6510338129)) (node (lf 3342667) (lf 16845766704) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 918817895927611416) (lf 7010528434717234380808) (lf 7158066364012550996100)) (node (lf 32438613270563) (lf 8043555118842196099096) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455598217) (lf 954863182198292534) (lf 114912455598217) (lf 114912455598217)) (node (lf 827437) (lf 116556689129556) (lf 827437) (lf 827437))) (node (node (lf 1187975) (lf 1026919677798285323) (lf 909804097522712588) (lf 1187975)) (node (lf 1369121227842879504) (lf 8486457120597125791768) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040845519) (lf 918839882200645690) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 1130525561388253192) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 963875879145439243) (lf 90170288537626) (lf 47832447000599)) (node (lf 12953493657) (lf 7822284272944942678060) (lf 12953493657) (lf 12953493657)) (node (lf 1108007568553951430) (lf 9150485886046581620800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260711) (lf 1130534358689366042) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207314849808) (lf 1117010364392734806) (lf 114360618450986) (lf 10625756967207314849808)) (node (lf 55530505183301) (lf 954862082686664756) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 8265123239698251857992) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 1130517868833275972) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 111059801817096) (lf 13221601413)) (node (lf 26941055131661) (lf 810731504266543128) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 8486367065097252634678) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1949872) (lf 117656200757334) (lf 1949872) (lf 1949872))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 7453223277486374420500) (lf 5435957257)) (node (lf 3691421747) (lf 1008889886529028120) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 109958276907066) (lf 14027432081) (lf 14027432081)) (node (lf 1720444884563509310) (lf 1130512367516958732) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1677910037) (lf 105561572507659) (lf 7453367395972985421850) (lf 1677910037)) (node (lf 12685058221) (lf 7822338316140471222316) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 954868681233039424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1130500274633703462) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 1117012563684425818) (lf 882809987549134910) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 864790092957876276) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370084) (lf 1117002667207360584) (lf 134155788370084) (lf 134155788370084)) (node (lf 3424615) (lf 1130525565817438282) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79791760533807327459983364) (lf 918828891312324652) (lf 7305586270103599759372) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 83569997725720) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 7896161326730020814902) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 9150612004428334268512) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 105562176487482) (lf 111060607123476) (lf 10134659219)) (node (lf 169328347742228) (lf 7822230229749414133804) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 1008923970718318650) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 1103489670777962516) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 109960223506504) (lf 96768029491236) (lf 50031738740763)) (node (lf 96111964126363120197550110) (lf 8265105209906579554348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 8486511185782886891584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 1130507971483648042) (lf 3350935) (lf 3350935))) (node (node (lf 15369412773) (lf 1035953265466703883) (lf 114362765934666) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 7896161325630509187124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127008828350631) (lf 981896877409255500) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506547) (lf 6272523563778688778248) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 774702701744422923) (lf 84671522357256) (lf 1204357)) (node (lf 1368229) (lf 9329164394) (lf 1368229) (lf 1368229)) (node (lf 57729796874311) (lf 1008905281033994292) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 981901275455766612) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552868493) (lf 864790093830291508) (lf 7010555458514021908492) (lf 112711552868493)) (node (lf 16040468655) (lf 900803496814116888) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1008906380545622070) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 1103473177297993736) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 136348502523962) (lf 7453376400973216923670) (lf 117108257235091)) (node (lf 100617327796375) (lf 864785690750566444) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 126452293746746) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440925) (lf 1130494776270176282) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 1117009265149542484) (lf 11140923430) (lf 6375858207)) (node (lf 13356277955) (lf 1035922479409578028) (lf 13356277955) (lf 13356277955)) (node (lf 15101313244) (lf 8043735289215570313288) (lf 15101313244) (lf 15101313244)) (node (lf 3178833) (lf 1130534360165761072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 963853892201398296) (lf 96766150443016) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9150359763266782461976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362699792520) (lf 1026920777309962294) (lf 114362699792520) (lf 114362699792520)) (node (lf 61030076833839) (lf 981902374967394390) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 98965107064884) (lf 6124994653782087483412) (lf 1695883)) (node (lf 11879702701) (lf 8043744270026546003992) (lf 11879702701) (lf 11879702701)) (node (lf 101553310987325458780586000) (lf 1008911876090232890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924200) (lf 1130484879725854732) (lf 25233924200) (lf 25233924200))) (node (node (lf 84023517546408279848181766) (lf 1008911878707740736) (lf 91269800181786) (lf 84023517546408279848181766)) (node (lf 1581209) (lf 8486367059599694495788) (lf 1581209) (lf 1581209)) (node (lf 1108007568553853078) (lf 8043699256020504772672) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195179) (lf 1103478676735262756) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1008926172358901850) (lf 107763951239216) (lf 2886000675)) (node (lf 117111478853827) (lf 98963160514612) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258211) (lf 8412724213885960978504) (lf 7047258211) (lf 7047258211)) (node (lf 3539291) (lf 138001863475268) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 83571339624459) (lf 122054918258696) (lf 1105927)) (node (lf 3020251149) (lf 7822239225953552613400) (lf 3020251149) (lf 3020251149)) (node (lf 8043708269824413548682) (lf 8265042165009354391606) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 9150593986731289870426) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 91269397528596) (lf 11879456909)) (node (lf 3959873587) (lf 1026904285038542872) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 1008918473160097850) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227907) (lf 16845471756) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 963880280480464968) (lf 7674755346455666966554) (lf 1261021641035644936)) (node (lf 35738356244527) (lf 8412634126500250615852) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956933029609626) (lf 8412679173491640680512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408183) (lf 1103490771497566246) (lf 3408183) (lf 3408183))) (node (node (lf 55528894275589) (lf 1026943869403299936) (lf 122058542137406) (lf 55528894275589)) (node (lf 8412634141899923931268) (lf 8412616116499787612212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 9150539935839179931724) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342697) (lf 138002668781648) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13490069641) (lf 1026915279751708679) (lf 7010456379322219577356) (lf 13490069641)) (node (lf 846771849111306380) (lf 7822284261949826400280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 954863183674900534) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 123153758896224) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 112159514787898) (lf 9932963860) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 8412526040109193527340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 1008926169741606970) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 134700107366420) (lf 3244301) (lf 3244301))) (node (node (lf 14631002250) (lf 1008918476045942860) (lf 7453376408669798318116) (lf 14631002250)) (node (lf 12886466734) (lf 9150548925446248644652) (lf 12886466734) (lf 12886466734)) (node (lf 105784551419033653416149022) (lf 8486529200181396406336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522881) (lf 1130517867088445482) (lf 3522881) (lf 3522881))) (node (node (lf 125906229436549) (lf 1117018059967332363) (lf 13959495760) (lf 125906229436549)) (node (lf 118210990497987) (lf 954862084163272756) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805189808295) (lf 9150593979034708475980) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 76974940848136) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 81372987424776) (lf 155653)) (node (lf 10846928735012479320070) (lf 126453166194790) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 963869283418030132) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 1026932873683042380) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 94567328989228) (lf 7453223273088327909388) (lf 221195)) (node (lf 4228259887) (lf 8486367048604578218008) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989769868) (lf 8486466144289054965814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9224480056518695862450) (lf 1117018059967381604) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 123154362794042) (lf 7453223278585886048278) (lf 1220629)) (node (lf 11437512784544503578662) (lf 819749694074175532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 119855223881786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 1130496975025029142) (lf 3293455) (lf 3293455))) (node (node (lf 172045) (lf 112159515033676) (lf 7453250308979743342630) (lf 172045)) (node (lf 175926223028272) (lf 981879283881033772) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162959) (lf 9150620994035402981440) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227975) (lf 1130507971886301232) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 819738704393715736) (lf 90169080578056) (lf 1597575)) (node (lf 1450149) (lf 6715389545532692463640) (lf 1450149) (lf 1450149)) (node (lf 57729259970569) (lf 1035926877456089140) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801099) (lf 8486529211176512684116) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 918828891648401546) (lf 963869285364187188) (lf 7305793435686459179020) (lf 918828891648401546)) (node (lf 16040452263) (lf 8486421091800106762264) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1035927976967716918) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 1130511267736879112) (lf 16712130791) (lf 16712130791))) (node (node (lf 810731505810817156) (lf 9329164346) (lf 8191264178321450680342) (lf 810731505810817156)) (node (lf 16711606453) (lf 1008900880973905964) (lf 16711606453) (lf 16711606453)) (node (lf 12618104422856248573974) (lf 7822320312737077985344) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277089) (lf 1130512368456482842) (lf 3277089) (lf 3277089))) (node (node (lf 794649) (lf 1008923970718318603) (lf 7453340383171314171946) (lf 794649)) (node (lf 14161600707) (lf 819754092120686644) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 9150539933640156676168) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 16443228222) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 1026904286984699928) (lf 8781505937789120135176) (lf 4630814725)) (node (lf 783720904639398026) (lf 7822230218754297856024) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 50032947060803) (lf 7379562420672666271798) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1026938369899003990) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 98965107228724) (lf 6125012668180596998164) (lf 1187857)) (node (lf 1450157) (lf 963853891597418520) (lf 1450157) (lf 1450157)) (node (lf 14027448525) (lf 105561572507706) (lf 14027448525) (lf 14027448525)) (node (lf 2007261) (lf 1130494775330652172) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 1035933476472012864) (lf 7305703371390492999706) (lf 118209782145171)) (node (lf 34638576050203) (lf 7896107278036934131756) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 9150503900445091135552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 1130514568150859812) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 8191264192615101841456) (lf 12013838499)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9150611991234194735176) (lf 7047258181) (lf 7047258181)) (node (lf 3375457) (lf 16845946950) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 94561892663307) (lf 6124985642184786214924) (lf 1122439)) (node (lf 97318390292621) (lf 864774695634288664) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 900819989488533558) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1035947768177016922) (lf 679987) (lf 679987))) (node (node (lf 936845489248239752) (lf 1035927979182309430) (lf 7305766418486741418004) (lf 936845489248239752)) (node (lf 12282388643) (lf 1116976278525526040) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 112158642372666) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 1103472078591655956) (lf 3514795) (lf 3514795))) (node (node (lf 84122707067016) (lf 1026930672914726923) (lf 10335617050) (lf 84122707067016)) (node (lf 69823350956079) (lf 7896161321232462676012) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832853197) (lf 8265123235300205346880) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 16443031590) (lf 3391803) (lf 3391803))) (node (node (lf 11611185315) (lf 123152416636939) (lf 13154189380) (lf 11611185315)) (node (lf 47833655337027) (lf 7822338320538517733428) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 963882477557563468) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 16846274670) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 7305586267904576503816) (lf 286731)) (node (lf 15503515811) (lf 126452293746699) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 981883681927544884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 112158642618444) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269899) (lf 94566456066059) (lf 7453232280287582666764) (lf 1269899)) (node (lf 7449468971) (lf 7527172385566955733016) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 8412697182392592056374) (lf 5436465227) (lf 5436465227)) (node (lf 2007221) (lf 126452293779558) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122323) (lf 126452897726522) (lf 7453250300183650320406) (lf 46732801122323)) (node (lf 12819292339) (lf 7822239236948668891180) (lf 12819292339) (lf 12819292339)) (node (lf 1098999269653364932) (lf 1117015860944044090) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227927) (lf 1130517865746268182) (lf 3227927) (lf 3227927))) (node (node (lf 516127) (lf 1008922873824018516) (lf 104464745218086) (lf 516127)) (node (lf 106115624304816) (lf 1008900881645305900) (lf 106115624304816) (lf 106115624304816)) (node (lf 123160269340878) (lf 1116998269160849472) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490121) (lf 1130514568956166192) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 864774695634010123) (lf 91268592222216) (lf 1335443)) (node (lf 96768164659336) (lf 7527046284777389129752) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455614661) (lf 864791188308705334) (lf 114912455614661) (lf 114912455614661)) (node (lf 876621) (lf 1035944469642133588) (lf 876621) (lf 876621))) (node (node (lf 647215) (lf 1008905281906409524) (lf 891789699013197836) (lf 647215)) (node (lf 35737416605713) (lf 7896161310237346398232) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 100064014712886) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 1130517864806744072) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 954868683179196480) (lf 10067181590) (lf 954862087049461892)) (node (lf 2039991) (lf 94566456180780) (lf 2039991) (lf 2039991)) (node (lf 135804653068487) (lf 8412616123096857378880) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162407) (lf 16845586458) (lf 3162407) (lf 3162407))) (node (node (lf 4362280977) (lf 1035945568885194763) (lf 891806191687614506) (lf 4362280977)) (node (lf 8338874188302428700867) (lf 819754095341912116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 8412679177889687191624) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 1130534361105285182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 83571944275992) (lf 108860778528776) (lf 13221568645)) (node (lf 95668988559498) (lf 8486313005409049673752) (lf 95668988559498) (lf 95668988559498)) (node (lf 58829979607107) (lf 8043645207327418089526) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 9150621006130030886998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 864791193073483830) (lf 7305604288900155785236) (lf 5435957261)) (node (lf 1450129) (lf 981868290106933272) (lf 1450129) (lf 1450129)) (node (lf 14027432137) (lf 1008916274136809530) (lf 14027432137) (lf 14027432137)) (node (lf 69826438225983) (lf 1130500272888872972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870386017198214) (lf 1116998268757737483) (lf 7453340374375221149722) (lf 963870386017198214)) (node (lf 1414162721943142426) (lf 900814490588217388) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 8265096213702441074752) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309873) (lf 1130534359360454692) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 119856096428122) (lf 130853695766576) (lf 15235080355)) (node (lf 125907571875973) (lf 8486367063997741006900) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 1035937873914544200) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3514795) (lf 1130517869235929162) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 918828887084204039) (lf 7453151215494289850380) (lf 1122313)) (node (lf 103915728511141) (lf 963853888912834584) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 1117012562812010586) (lf 2007267) (lf 2007267))) (node (node (lf 5570207763) (lf 100064618856502) (lf 882786897804951572) (lf 5570207763)) (node (lf 169328347856932) (lf 7084360466799689891884) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 116555346772026) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 1130496974890811412) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 109960223342664) (lf 7010528450110397169700) (lf 6107127827)) (node (lf 69823216705591) (lf 954857686116761644) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 9150566950839874437184) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 1130534359494672422) (lf 3522875) (lf 3522875))) (node (node (lf 12148121765) (lf 123154363039840) (lf 122059079008326) (lf 12148121765)) (node (lf 56630151012419) (lf 918833287144243252) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214755541699262988326) (lf 8412697194487219961932) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359091) (lf 5460866824533992112136) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 7010456377123196321800) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 136348770959466) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 8486511179185817124916) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 8265123246295321624660) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 5167489029) (lf 98965375107124) (lf 7453250294686092181516) (lf 5167489029)) (node (lf 11879702699) (lf 8265042148516679974936) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 1130485978969063432) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941829) (lf 9060565050) (lf 104463671476246) (lf 3556941829)) (node (lf 12819292311) (lf 819749697295401004) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269653250196) (lf 1117018059967332410) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195163) (lf 137998776467478) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 116557561544788) (lf 111061815083046) (lf 6375596059)) (node (lf 5033746499) (lf 1026915280154820652) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 918844282260521032) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391821) (lf 1130525564072607792) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 918817896196046872) (lf 7305676339897124077576) (lf 1089541)) (node (lf 58827831877675) (lf 8412490000317058220056) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362699792580) (lf 963870381587251254) (lf 114362699792580) (lf 114362699792580)) (node (lf 630829) (lf 8412697199984778100822) (lf 630829) (lf 630829))) (node (node (lf 1433745) (lf 1026919680415924276) (lf 8781559983183671934988) (lf 1433745)) (node (lf 1369129474381430800) (lf 954846691000483864) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8781650092566125297862) (lf 954868679756480570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 206716307161192) (lf 134699302060040) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447049751) (lf 963875882702389312) (lf 7010510430214329516058) (lf 47832447049751)) (node (lf 1482905) (lf 7896071249239915102252) (lf 1482905) (lf 1482905)) (node (lf 999917328870719638) (lf 900825487046672448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309863) (lf 1130494776941264932) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1117010364661170262) (lf 11409358890) (lf 1335331)) (node (lf 55531042054213) (lf 981883680853540916) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 8412697192288196706376) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 16443277380) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 1116976278524854283) (lf 909801898499457032) (lf 11074183301)) (node (lf 3288703019) (lf 819738698957897752) (lf 3288703019) (lf 3288703019)) (node (lf 99740291233317385788735498) (lf 864791191127326774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973613744) (lf 8412724223781565628506) (lf 15973613744) (lf 15973613744))) (node (node (lf 401425) (lf 918834388602028086) (lf 90169885884436) (lf 401425)) (node (lf 3959857203) (lf 9150593950447406153752) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 1117002666804314170) (lf 15101206729) (lf 15101206729)) (node (lf 3162371) (lf 1130514566540247052) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 105562445430848) (lf 7453376403172240179226) (lf 13745439023113)) (node (lf 105565801316524) (lf 7896125292435443646508) (lf 105565801316524) (lf 105565801316524)) (node (lf 122610245001371) (lf 9150539929242110165056) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 1130507971215212582) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 119855828156506) (lf 108864402407486) (lf 1351717)) (node (lf 125908377182341) (lf 7822320306140008218676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 8412670172889455689804) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457383) (lf 138002266128458) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205138888510980100) (lf 954857688331354156) (lf 7453160222693544607756) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 83571339903000) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1026943868799320160) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 105557411708939) (lf 909808495569223700) (lf 10403094675)) (node (lf 99517816152213) (lf 7896017206044386557996) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 1026938369496236090) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 1103490770289606676) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 981896878281670732) (lf 7453340379872779288612) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 8412679162496524402732) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 1008911876761583680) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375425) (lf 1130511270018580522) (lf 3375425) (lf 3375425))) (node (node (lf 15369281669) (lf 125351439925259) (lf 122059347443786) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8043735278220454035508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941383) (lf 8412724216084984234060) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539315) (lf 6493884492663606050824) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335429) (lf 774702708119928856) (lf 693629116385280008) (lf 1335429)) (node (lf 11208532105) (lf 136348502573176) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 8486529193584326639668) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 8412724220483030745172) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 900818890580885556) (lf 7453277316283856453644) (lf 112711552835717)) (node (lf 11745452199) (lf 7822338305145354944536) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 8486529194683838267446) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1130494775062216712) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 136347495383051) (lf 108861718052886) (lf 117110136283283)) (node (lf 105015642742935) (lf 900814488306401324) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 136347495776314) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 1130496975293464602) (lf 3490077) (lf 3490077))) (node (node (lf 253977) (lf 116557293273172) (lf 7010555475006696325162) (lf 253977)) (node (lf 13624713411) (lf 9150620983040286703660) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 8265096218100487585864) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342673) (lf 1130511271360757822) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 981868290979348504) (lf 7231979435594699227144) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 774702707247513624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699776136) (lf 1035927976698921014) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 8412724221582542372950) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 98965375500340) (lf 7453160227091591118868) (lf 1433735)) (node (lf 1450159) (lf 8265105198911463276568) (lf 1450159) (lf 1450159)) (node (lf 12396576851988690042896) (lf 1026926274868150330) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712122612) (lf 1130485979237498892) (lf 16712122612) (lf 16712122612))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 7305676349792728727578) (lf 84023517546408279781031942)) (node (lf 2040001) (lf 864785693569187884) (lf 2040001) (lf 2040001)) (node (lf 9076798001593970114710) (lf 8265060184905422045248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244331) (lf 1130500274499485732) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 1008926169741606923) (lf 7453376415266868084784) (lf 3422871587)) (node (lf 125907571876035) (lf 98964502691892) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139264549) (lf 1008916274808094792) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244383) (lf 1130534361507938372) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 83572212875288) (lf 9127657480) (lf 73735)) (node (lf 26941055082509) (lf 8412535036313332006936) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 8412616117599299239990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 1008926171754922074) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 7453250299084138692628) (lf 14026940557)) (node (lf 3959840803) (lf 9150611964845915668504) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 1026932871938015290) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 1130525561656688652) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 981894679258415176) (lf 111061009776666) (lf 84122774184073)) (node (lf 69823350956091) (lf 8486421102795223040044) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224362949183415074970) (lf 8486466149786613104704) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424567) (lf 1130512369261789222) (lf 3424567) (lf 3424567))) (node (node (lf 10773132750418740527108) (lf 1026943867054456843) (lf 12751536190) (lf 10773132750418740527108)) (node (lf 8412670170696942895236) (lf 8486403092794760036404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 954875279644983372) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441003) (lf 1130534362313244752) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13490135177) (lf 1026915282100977708) (lf 7305604284502109274124) (lf 13490135177)) (node (lf 846773498580074636) (lf 7896071238244798824472) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510062301325) (lf 954863185017077814) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 1117015861346893920) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 116553870163979) (lf 130851816718356) (lf 14161207443)) (node (lf 1499191) (lf 8486313016404165951532) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1026940568519524410) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 137998642249748) (lf 3162383) (lf 3162383))) (node (node (lf 119857170497674) (lf 1026932874287022156) (lf 108862657576996) (lf 119857170497674)) (node (lf 105565935550638) (lf 963864886713696300) (lf 105565935550638) (lf 105565935550638)) (node (lf 105785658228184424664121374) (lf 1026926275271098432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 16845717546) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1117018061242564708) (lf 14899019870) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 9150539922645040398388) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 1008918475173527628) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 5534689829625983565832) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8191020976244990836744) (lf 286725)) (node (lf 10847144907794593103878) (lf 1117019160485757030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 963869284760207412) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1035940071595622476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 1116987274648551468) (lf 90169349013516) (lf 352267)) (node (lf 7449485359) (lf 864774698452910104) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 963870382929657910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 125352782151780) (lf 2040053) (lf 2040053))) (node (node (lf 1677893651) (lf 123154631229498) (lf 90170020102166) (lf 1677893651)) (node (lf 11437512784544503578646) (lf 7084369473998944649260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 186922681532436) (lf 1026943867054456890) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326223) (lf 1130507970141470742) (lf 3326223) (lf 3326223))) (node (node (lf 156132396138508) (lf 1117004866834595916) (lf 7453277330577507614758) (lf 156132396138508)) (node (lf 12953575613) (lf 9150566939844758159404) (lf 12953575613) (lf 12953575613)) (node (lf 122610245099727) (lf 1035933475868033088) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260743) (lf 1130511270421233712) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 83571943882776) (lf 6272640657369000624136) (lf 1204363)) (node (lf 11879620745) (lf 774702702684110872) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874249) (lf 1035926878798266420) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 1026937270387376212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828891447050372) (lf 981883683873701940) (lf 7453367388276404027404) (lf 918828891447050372)) (node (lf 16040583343) (lf 918817893981454360) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 9150620988537844842550) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 1103490769484300296) (lf 16712130775) (lf 16712130775))) (node (node (lf 954846693886673028) (lf 900825487650652224) (lf 909809595080851478) (lf 954846693886673028)) (node (lf 1581239) (lf 1026915279751823404) (lf 1581239) (lf 1581239)) (node (lf 103367511432038389123694614) (lf 7896107289032050409536) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178789) (lf 1103492969715548186) (lf 3178789) (lf 3178789))) (node (node (lf 532497) (lf 1026938369496236039) (lf 104465013653546) (lf 532497)) (node (lf 15235342531) (lf 7084369478396991160372) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 954873080621727816) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 16845881406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 1026904284635267083) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 783720904639398026) (lf 8043591147639215128600) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829040083011) (lf 7527136373262611120182) (lf 58829040083011) (lf 58829040083011)) (node (lf 13503584176538181550126) (lf 9150611998930776129622) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 98964502642699) (lf 6272586620770541846548) (lf 1140957193)) (node (lf 12953460909) (lf 8265123213309972791320) (lf 12953460909) (lf 12953460909)) (node (lf 14027448521) (lf 918844280247222330) (lf 14027448521) (lf 14027448521)) (node (lf 2007229) (lf 1103475376589717516) (lf 2007229) (lf 2007229))) (node (node (lf 819738705199775878) (lf 1035933474257109003) (lf 7453277323980437848090) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 8265042159511796252716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 918839885556187200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 1130517866685792292) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 1035947767908483083) (lf 909823888732012592) (lf 15235063971)) (node (lf 125907840344261) (lf 8043645206227906461748) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1026930674659786824) (lf 7047258149) (lf 7047258149)) (node (lf 3408225) (lf 1130525565549002822) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 94567328596012) (lf 6272559594774731063308) (lf 1237127)) (node (lf 103915460059301) (lf 900803493190123544) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 7896125297933001785398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1666396739890462770) (lf 1035947769519194202) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 100064887128118) (lf 7453340371076686266388) (lf 1204243)) (node (lf 12282388627) (lf 83571340296216) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 981901273039798330) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 1130493676355878932) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1035937874518523976) (lf 130852219371546) (lf 1269787)) (node (lf 69823350956063) (lf 8265096202707324796972) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 8412697187890150195264) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 16845684774) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 1117015861950873696) (lf 111063962566726) (lf 15369281699)) (node (lf 47834058006599) (lf 8043699249423435006004) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427854647335) (lf 9150548943038434689100) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309935) (lf 138003608305758) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7453160220494521352200) (lf 286739)) (node (lf 12282355879) (lf 126453166358630) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489772093574) (lf 9150566944242804670516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1117004866230616140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1400971) (lf 819754097288069172) (lf 91268860657676) (lf 1400971)) (node (lf 4228243495) (lf 7822320290746845429784) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 981884781439172662) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 1117019159881777254) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 126450682773515) (lf 7453277321781414592534) (lf 3556974613)) (node (lf 12282388647) (lf 7896026213243641315372) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269653364884) (lf 123153758814266) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277079) (lf 16442900502) (lf 3277079) (lf 3277079))) (node (node (lf 778271) (lf 1035944471588290644) (lf 7453376409769309945894) (lf 778271)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 122610177982670) (lf 7896125307828606435400) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195211) (lf 1130517867491098672) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 864774700667502616) (lf 8781397851398063046664) (lf 1597587)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 900819985864540214) (lf 110514274869385) (lf 110514274869385)) (node (lf 876589) (lf 1035944470984310868) (lf 876589) (lf 876589))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285319) (lf 7674755338759085572108) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 8043735262827291246616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1116992771602710582) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 16442785800) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087250813060) (lf 954868679756480523) (lf 7305649328194964455450) (lf 954862087250813060)) (node (lf 16711606425) (lf 7379562415175108132908) (lf 16711606425) (lf 16711606425)) (node (lf 122609976533143) (lf 8486403099391829803072) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211559) (lf 1130525562596212762) (lf 3211559) (lf 3211559))) (node (node (lf 6510092313) (lf 117654858416135) (lf 111062083518506) (lf 6510092313)) (node (lf 1613893) (lf 864790088797077556) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 963880278534307912) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 1130512371275055172) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 83569997447179) (lf 8781541966586139164680) (lf 10000375941)) (node (lf 1417261) (lf 810731502924365848) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 8265006136212335362102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040730801) (lf 1035945570495938646) (lf 16040730801) (lf 16040730801))) (node (node (lf 139273) (lf 864791188308672523) (lf 7453178241490100633620) (lf 139273)) (node (lf 12953460881) (lf 8412724187497681911832) (lf 12953460881) (lf 12953460881)) (node (lf 15101206733) (lf 1026930672914726970) (lf 15101206733) (lf 15101206733)) (node (lf 1720444884563640414) (lf 1130507969470382092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870385950048390) (lf 1116998270033264704) (lf 104463939911706) (lf 963870385950048390)) (node (lf 12953559221) (lf 9150485875051465343020) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350171) (lf 8412670166292385923136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375413) (lf 1130496976098770982) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 1117012563415990362) (lf 7305793463174249873470) (lf 12013887651)) (node (lf 125908377247941) (lf 864790091615698996) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1117002666804592712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 16443326538) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852209157) (lf 918828891043889196) (lf 81373255860236) (lf 40133852209157)) (node (lf 97318390243469) (lf 1008889885857628184) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 918834386655871030) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 8486529217773582450784) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 100064887291958) (lf 108861583835156) (lf 1812127763)) (node (lf 169328347856916) (lf 7379508371979579588652) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 116556688949306) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 1103478675661520916) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 109960491778120) (lf 7453250307880231714852) (lf 6107389979)) (node (lf 69823216705567) (lf 9150539918246993887276) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034775) (lf 981890280339488832) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 1103478677137915946) (lf 3211583) (lf 3211583))) (node (node (lf 11611185285) (lf 123153758814219) (lf 13288407110) (lf 11611185285)) (node (lf 56630687883331) (lf 9150503893848021368884) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 981896876067078220) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 5682227753418909384712) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 7305604282303086018568) (lf 1106053)) (node (lf 8486322024707295297670) (lf 9060728938) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1008905279691817012) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598295112) (lf 8412697198885266473044) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 5167751181) (lf 864790093561856052) (lf 93467883945996) (lf 5167751181)) (node (lf 11879702695) (lf 8412616101106624823320) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1008906379203444790) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 1130488177992351752) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 7114014731) (lf 855766399552307222) (lf 5704687637)) (node (lf 16577454263) (lf 9150404810258172526636) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 125352782102586) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 1130534358420930582) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 8781559997477323096102) (lf 4228112407)) (node (lf 5570617411) (lf 9150611975841031946284) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212113) (lf 9150503904843137646664) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440973) (lf 134701986414640) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 954846692946640920) (lf 93467615510536) (lf 872488965)) (node (lf 58827831894059) (lf 8486276976612030644248) (lf 58827831894059) (lf 58827831894059)) (node (lf 936859236700815496) (lf 981884780365168694) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 8486484176279750525014) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 1035926879402246196) (lf 9396092940) (lf 1695889)) (node (lf 1369129474381414416) (lf 9150539907251877609496) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1712209) (lf 963875879145439290) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 137997836943368) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84022336846697872777953286) (lf 981890277923356683) (lf 7305658335394219212826) (lf 84022336846697872777953286)) (node (lf 2039989) (lf 8043645201829859950636) (lf 2039989) (lf 2039989)) (node (lf 1108007568553951382) (lf 7822338327135587500096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326247) (lf 1103475378200330276) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 117656804900950) (lf 7453340386469849055280) (lf 2617548835)) (node (lf 55531042086981) (lf 1008905279020417076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 9150566955237920948296) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 16845930564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1116976279800709144) (lf 8781559980984648679432) (lf 13221666949)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 9150449851752004452406) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973613744) (lf 8486511200076538052698) (lf 15973613744) (lf 15973613744))) (node (node (lf 663569) (lf 918834388870463542) (lf 7010510426915794632724) (lf 663569)) (node (lf 3557187619) (lf 1008889887871205400) (lf 3557187619) (lf 3557187619)) (node (lf 14027399313) (lf 109959619084346) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 1130517865075179532) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 918844284206678088) (lf 108861986488346) (lf 1677910025)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 954868682575216704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 1103489671985922086) (lf 3522869) (lf 3522869))) (node (node (lf 55528894275619) (lf 119855223881739) (lf 111063425695806) (lf 55528894275619)) (node (lf 8412670172896167502018) (lf 7896107282434980642868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788124324) (lf 8486457149184428113996) (lf 134155788124324) (lf 134155788124324)) (node (lf 3178857) (lf 1130534361910591562) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205143286557491204) (lf 981879286095626284) (lf 82472767504396) (lf 9740205143286557491204)) (node (lf 792728653582860428) (lf 7379562404179991855128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 8412670160794827784246) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 9150621011627589025888) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 105562444922938) (lf 114359142055956) (lf 12013707411)) (node (lf 12685058197) (lf 8043591158634331406380) (lf 12685058197) (lf 12685058197)) (node (lf 14430134419) (lf 117654858416186) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 1130517865612050452) (lf 3178765) (lf 3178765))) (node (node (lf 10403070090) (lf 1008918475777507404) (lf 104464611000356) (lf 10403070090)) (node (lf 105565935550638) (lf 8486466138791496826924) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364451407) (lf 9150593972437638709312) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408193) (lf 1130512369530224682) (lf 3408193) (lf 3408193))) (node (node (lf 125906229502117) (lf 125353654567012) (lf 13556842570) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 8265096207105371308084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 8486511192379956658252) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 7010393326728413020168) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 810731504870522904) (lf 6272631650169745866760) (lf 1597573)) (node (lf 1450151) (lf 136347898544139) (lf 1450151) (lf 1450151)) (node (lf 57729259986953) (lf 1026919678201331764) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181459531) (lf 1008922871877861460) (lf 7181459531) (lf 7181459531))) (node (node (lf 774698310208405636) (lf 918833289090400308) (lf 96766418878476) (lf 774698310208405636)) (node (lf 12819226795) (lf 7896125281440327368728) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1026920777712959542) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1130496974085505032) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235077) (lf 136348770959418) (lf 8191246163922941165590) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 918828887084318764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 8456585274) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3522845) (lf 1130500273828397082) (lf 3522845) (lf 3522845))) (node (node (lf 532511) (lf 116556688949259) (lf 7453277332776530870314) (lf 532511)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 15101313232) (lf 8412670170690432434248) (lf 15101313232) (lf 15101313232)) (node (lf 3375445) (lf 1130512370872401982) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 1008889888475185176) (lf 7305766411889671651336) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 810731499703140376) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 100062672142390) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 1008923971389489238) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 82473304375316) (lf 1695879)) (node (lf 12953460911) (lf 8412679151501408124952) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502292496) (lf 1035933474257109050) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056411) (lf 1130488178260787212) (lf 2056411) (lf 2056411))) (node (node (lf 100615582834835) (lf 1008911878976176192) (lf 7453250302382673575962) (lf 100615582834835)) (node (lf 16711688345) (lf 864785694911365164) (lf 16711688345) (lf 16711688345)) (node (lf 1794139) (lf 8412634137495366893632) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 1130507971080994852) (lf 3260715) (lf 3260715))) (node (node (lf 6644097059) (lf 1008926172627337306) (lf 108863462883376) (lf 6644097059)) (node (lf 117111747289283) (lf 7379562419573154644020) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806341) (lf 9150593976835685220424) (lf 6778806341) (lf 6778806341)) (node (lf 3277151) (lf 1130514570432561222) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 130851011411976) (lf 188423)) (node (lf 3288703013) (lf 8486322012608304431128) (lf 3288703013) (lf 3288703013)) (node (lf 981897982156300426) (lf 8486403093894271664182) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974899) (lf 1026940568922259546) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 93468420816916) (lf 11879456905)) (node (lf 12282405043) (lf 1026904286380720152) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1035940071326974010) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 137998105378828) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 1008916276754251848) (lf 8191264180520473935898) (lf 10268893333)) (node (lf 35738356211759) (lf 918828889097732140) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956382669815962) (lf 963875880487796800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473719) (lf 1103492970520854566) (lf 3473719) (lf 3473719))) (node (node (lf 10773348927599370608674) (lf 1035951068658057312) (lf 108864805060676) (lf 10773348927599370608674)) (node (lf 8412670172895966150788) (lf 900818888634728500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 8265105227498765598796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457387) (lf 16443490398) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7379382255801213173892) (lf 1026915282369413164) (lf 7453178237092054122508) (lf 7379382255801213173892)) (node (lf 1433647) (lf 8043645190834743672856) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 8043744286519220420662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 1035953265735155812) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 117656804573242) (lf 7305604289999667413014) (lf 12013756563)) (node (lf 30239992635415) (lf 810742498040643628) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647172) (lf 1035947767908483130) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211535) (lf 1130488178931875862) (lf 3211535) (lf 3211535))) (node (node (lf 221205) (lf 1026932871938015243) (lf 111061680865316) (lf 221205)) (node (lf 12819284142) (lf 8265123224305089069100) (lf 12819284142) (lf 12819284142)) (node (lf 105785658223678075989245982) (lf 9150611986836148224064) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195205) (lf 1130525563669954602) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 125352782102539) (lf 15972810856) (lf 1368103)) (node (lf 118211393167559) (lf 954862085505450036) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720846502) (lf 8486529206778466173004) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 5682263782215928414216) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 666607518621007880) (lf 548869)) (node (lf 10847144912193109417990) (lf 1117019159478976523) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7896134315035445444742) (lf 8265123228703135580212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 1035940072937799756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 614411) (lf 1116987273641295883) (lf 7010510422517748121612) (lf 614411)) (node (lf 3154468903) (lf 9150449835259330035736) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989720716) (lf 9150548930943806783542) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007269) (lf 1117018060370149476) (lf 2007269) (lf 2007269))) (node (node (lf 3556941843) (lf 125351036928011) (lf 7010510428015306260502) (lf 3556941843)) (node (lf 11437512780695877238806) (lf 7379517379178834346028) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 1035951066443415610) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 1130512368188047382) (lf 3162391) (lf 3162391))) (node (node (lf 253979) (lf 1117004867103031372) (lf 7305766428382346068006) (lf 253979)) (node (lf 12953575601) (lf 981879285223211052) (lf 12953575601) (lf 12953575601)) (node (lf 123160269373654) (lf 1116998268758081600) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293511) (lf 1103490772168654896) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 83572212318232) (lf 7305658325498614562824) (lf 1335435)) (node (lf 1351817) (lf 7084324427007554584600) (lf 1351817) (lf 1351817)) (node (lf 12101532530700077023300) (lf 1116991671688314932) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13355938164155175485482) (lf 9150611997831264501844) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 139271) (lf 981883680853491723) (lf 7453376395475658784780) (lf 139271)) (node (lf 8781505959783715651750) (lf 9150503878454858579992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1035927978309894198) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 1130512367248523272) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087250813074) (lf 918839882200645643) (lf 114359276273686) (lf 954862087250813074)) (node (lf 12953510041) (lf 94565114003500) (lf 12953510041) (lf 12953510041)) (node (lf 122609976631495) (lf 8043681241621995257920) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195173) (lf 1130514567479771162) (lf 3195173) (lf 3195173))) (node (node (lf 794641) (lf 1026938369496236043) (lf 7453367404769078444074) (lf 794641)) (node (lf 14161633475) (lf 8264961099116549947444) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 8043744296414825070664) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 1130525565012131902) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 107761266884616) (lf 10000343173)) (node (lf 95669055742090) (lf 8264952076524132401176) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979623499) (lf 7822284278442500816950) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 1026938371241181270) (lf 16040911055) (lf 16040911055))) (node (node (lf 139277) (lf 100059450884107) (lf 6493947549655459119124) (lf 139277)) (node (lf 11879686289) (lf 8412697165899917639704) (lf 11879686289) (lf 11879686289)) (node (lf 15101206735) (lf 954873077803057210) (lf 15101206735) (lf 15101206735)) (node (lf 1810621) (lf 1130496974353940492) (lf 1810621) (lf 1810621))) (node (node (lf 963853893275631750) (lf 105560230330379) (lf 96767358402586) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 8412616112101741101100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 7896161332227578953792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 16443015204) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 1035947770391609434) (lf 122057602613296) (lf 11476983971)) (node (lf 125908377215173) (lf 8265006135112823734324) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 1035937872572366920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440993) (lf 138001997692998) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 7010429357724455305228) (lf 1368199)) (node (lf 95119232770189) (lf 918817891968040984) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448843) (lf 8265060179407863906358) (lf 5436448843) (lf 5436448843)) (node (lf 2023669) (lf 1117012562409242714) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 104463537258516) (lf 1543675923)) (node (lf 819754100241744018) (lf 6715425585324827770924) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107586627) (lf 1008922871206674490) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 1103473178103300116) (lf 3383707) (lf 3383707))) (node (node (lf 3959676955) (lf 1035937872303685643) (lf 7010510435711887654948) (lf 3959676955)) (node (lf 34638576148527) (lf 8412670155297269645356) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 8486484164185122619456) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 1130525563401519142) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 1117015860944044043) (lf 8781560015069509140550) (lf 125905692565667)) (node (lf 56630151028807) (lf 8265060178308352278580) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 963882478899740748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342703) (lf 1130534363252768862) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 82472499068936) (lf 548883)) (node (lf 15503646887) (lf 136348502524010) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 981883683269722164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311524) (lf 963886875604074580) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1663115) (lf 98965106671668) (lf 7010528436916257636364) (lf 1663115)) (node (lf 7449468967) (lf 7896107267041817853976) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 981884782781349942) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 136347898544234) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 126453166161978) (lf 96767089967126) (lf 5704458261)) (node (lf 12282388631) (lf 8043600165833586163756) (lf 12282388631) (lf 12282388631)) (node (lf 1098995421161226388) (lf 1035953265466703930) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293463) (lf 16845553686) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 108862791794726) (lf 2080595991)) (node (lf 4765294659) (lf 1008900882987483180) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8412634141893413404744) (lf 1843297) (lf 1843297)) (node (lf 3293515) (lf 16443113520) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597603) (lf 900803497418096664) (lf 6494019600652427411464) (lf 1597603)) (node (lf 32438747504683) (lf 7895981166252251250712) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614601) (lf 918834384642457654) (lf 114912455614601) (lf 114912455614601)) (node (lf 827469) (lf 1117009263874359380) (lf 827469) (lf 827469))) (node (node (lf 1187979) (lf 1026919680147488820) (lf 111060070252556) (lf 1187979)) (node (lf 1369129474381430828) (lf 8412670144302153367576) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714439) (lf 900825483422728250) (lf 16040714439) (lf 16040714439)) (node (lf 1117028512710705334) (lf 16845438984) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 963875882433953856) (lf 7453223280784909303834) (lf 1237015)) (node (lf 1581237) (lf 7527136367765052981292) (lf 1581237) (lf 1581237)) (node (lf 135804116066455) (lf 900825485704495168) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227943) (lf 137999044902938) (lf 3227943) (lf 3227943))) (node (node (lf 6510092305) (lf 117657073172566) (lf 909820590197129258) (lf 6510092305)) (node (lf 46734412161093) (lf 900818886352912436) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 963880279876485192) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 1130514570298343492) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 83572212711448) (lf 7674755336560062316552) (lf 11074117765)) (node (lf 26941055131685) (lf 9150395792063801491480) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 8412580088802280210486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1949904) (lf 1117010363385987158) (lf 1949904) (lf 1949904))) (node (node (lf 3288473609) (lf 864791193341919286) (lf 84672327663636) (lf 3288473609)) (node (lf 1466419) (lf 8486511163792654336024) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 1035937872303685690) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 1103490769752735756) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1253401) (lf 105562176995392) (lf 7305793443383040573466) (lf 1253401)) (node (lf 12953559213) (lf 900814491930394668) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 8486457142587358347328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 1103478676869480486) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 1117012562409111563) (lf 107764890763326) (lf 15235113123)) (node (lf 117111747289221) (lf 9150449850652492824628) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370116) (lf 109959619362888) (lf 134155788370116) (lf 134155788370116)) (node (lf 3408231) (lf 16845979722) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9739988966106397196292) (lf 918828887084204043) (lf 5682272791614206427148) (lf 9739988966106397196292)) (node (lf 103915728511117) (lf 1026904284635545624) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 918834387998048310) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056439) (lf 1026943867457142880) (lf 2056439) (lf 2056439))) (node (node (lf 5570224147) (lf 105557411708935) (lf 7674755343157132083220) (lf 5570224147)) (node (lf 1387137825643986964) (lf 7527082324569524437036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 981902372551442490) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 1130500273425743892) (lf 3260681) (lf 3260681))) (node (node (lf 50029859659795) (lf 1117002667811340360) (lf 7010555471708161441828) (lf 50029859659795)) (node (lf 69823216672815) (lf 8043744281021662281772) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 8412724209487914467392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 1130500274902138922) (lf 3244351) (lf 3244351))) (node (node (lf 15369347237) (lf 1035953267681312868) (lf 130855172161606) (lf 15369347237)) (node (lf 56630687948871) (lf 918833288486420532) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143526567) (lf 9150566957436944203852) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424627) (lf 6051162634893771505672) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 136348770959367) (lf 7453178234893030866952) (lf 1138821)) (node (lf 11879637157) (lf 8456585227) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 9150593965840568942644) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960547) (lf 9150566961834990714964) (lf 7449960547) (lf 7449960547))) (node (node (lf 81000834017446539126980612) (lf 864790088797028363) (lf 765688909446594572) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 900803495471939608) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 1130493675550572552) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801122309) (lf 9329000506) (lf 107762206408726) (lf 46732801122309)) (node (lf 12282290327) (lf 819749698637578284) (lf 12282290327) (lf 12282290327)) (node (lf 52232641470487) (lf 126450951569466) (lf 52232641470487) (lf 52232641470487)) (node (lf 3391773) (lf 1130493676758532122) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 122056931524646) (lf 6375596055)) (node (lf 6644392003) (lf 1026915281496997932) (lf 6644392003) (lf 6644392003)) (node (lf 123709958095056) (lf 918844283602698312) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457357) (lf 138000521297968) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 954846693215076376) (lf 7010555456314998652936) (lf 1409359877)) (node (lf 58827831861283) (lf 774702705905336344) (lf 58827831861283) (lf 58827831861283)) (node (lf 110514207752328) (lf 1008906378532044854) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324327) (lf 981902373625217110) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 1035926877187244043) (lf 130851279847436) (lf 1433739)) (node (lf 11879702701) (lf 954846692342661144) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 981890277923356730) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924214) (lf 1130534357481406472) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517438318590189256710) (lf 1008911876090232839) (lf 7453232287984164061210) (lf 84023517438318590189256710)) (node (lf 16711590041) (lf 8412580083304722071596) (lf 16711590041) (lf 16711590041)) (node (lf 1108003719927611542) (lf 7896125303430559924288) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162411) (lf 1130496975964553252) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 117656200593419) (lf 104465416306736) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 1026919677798334516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876069) (lf 981894678385999944) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 1130525565414785092) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 83571944439832) (lf 114358336749576) (lf 13221798021)) (node (lf 3020251173) (lf 7527091320773662916632) (lf 3020251173) (lf 3020251173)) (node (lf 120410282221763) (lf 7527172402059630149686) (lf 120410282221763) (lf 120410282221763)) (node (lf 1704112) (lf 1008926170412744794) (lf 1704112) (lf 1704112))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 7453232284685629177876) (lf 9731940489)) (node (lf 3557187603) (lf 8486529178191163850776) (lf 3557187603) (lf 3557187603)) (node (lf 15101206673) (lf 981896874993221690) (lf 15101206673) (lf 15101206673)) (node (lf 3195139) (lf 16442818572) (lf 3195139) (lf 3195139))) (node (node (lf 1677893641) (lf 954873081225707592) (lf 891797395594592282) (lf 1677893641)) (node (lf 35738356244535) (lf 8265060173910305767468) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 8043744292016778559552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 1130511269750145062) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 119856096591962) (lf 114361960628286) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 954875278302806092) (lf 1892455) (lf 1892455)) (node (lf 3309929) (lf 1130525566220091472) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205143287027277830) (lf 1008900883591462956) (lf 6272586616372495335436) (lf 9740205143287027277830)) (node (lf 846773498580123788) (lf 7527136356769936703512) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301381) (lf 8486457137089800208438) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1117015860944126048) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 112155286781963) (lf 122055723565076) (lf 14161191059)) (node (lf 12148056213) (lf 8264952087519248678956) (lf 12148056213) (lf 12148056213)) (node (lf 14698569923) (lf 117656200593466) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 16442884116) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 1008918473160097803) (lf 7453367401470543560740) (lf 119857170497674)) (node (lf 12886466742) (lf 963864885371519020) (lf 12886466742) (lf 12886466742)) (node (lf 69825364418639) (lf 1008911878103760960) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440961) (lf 1130514568553513002) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565637) (lf 1117018060974129252) (lf 999910174930747466) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 8412670159695316156468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 1008918473831350348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 7453115184498247565320) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 810731505138958360) (lf 6493992579054663139336) (lf 1204359)) (node (lf 11879637129) (lf 136348771008632) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 9150611980239078457396) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181459499) (lf 9150593983432754987092) (lf 7181459499) (lf 7181459499))) (node (node (lf 918813498284261508) (lf 954862086109429812) (lf 7453340366678639755276) (lf 918813498284261508)) (node (lf 16040452267) (lf 8265060162915189489688) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 9150611981338590085174) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 1130500272620437512) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136316053) (lf 9060728890) (lf 891795196571336726) (lf 117110136316053)) (node (lf 1499317) (lf 963864884029112364) (lf 1499317) (lf 1499317)) (node (lf 12618104422856248672278) (lf 136347898544186) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178785) (lf 1130507970409906202) (lf 3178785) (lf 3178785))) (node (node (lf 794655) (lf 981902375571374166) (lf 96768432144426) (lf 794655)) (node (lf 15235326147) (lf 94566456573996) (lf 15235326147) (lf 15235326147)) (node (lf 15101296848) (lf 8486457146985404858440) (lf 15101296848) (lf 15101296848)) (node (lf 3391829) (lf 1130514569895690302) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 1008889888743620632) (lf 7453340364479616499720) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 7084360455804573614104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 1116992771199549494) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291535) (lf 1008923972731666518) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 675621314945531924) (lf 1695919)) (node (lf 12953460909) (lf 8486466127796380549144) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 105560230330426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056413) (lf 1103472078054785036) (lf 2056413) (lf 2056413))) (node (node (lf 118207768879251) (lf 1026926274868150283) (lf 93468823470106) (lf 118207768879251)) (node (lf 2039961) (lf 7527172396562072010796) (lf 2039961) (lf 2039961)) (node (lf 52232909905947) (lf 8486421113790339317824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 1130512369127571492) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1026940568519524363) (lf 7674755358550294872112) (lf 11208532131)) (node (lf 125907840311491) (lf 7527136372163099492404) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806309) (lf 1008916276150272072) (lf 6778806309) (lf 6778806309)) (node (lf 3318163) (lf 1130517868967493702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 810742500255236140) (lf 999873891047030792) (lf 319495)) (node (lf 97318390292645) (lf 819738702179123224) (lf 97318390292645) (lf 97318390292645)) (node (lf 981896882577490058) (lf 900819988146356278) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 9150612001129799385178) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 1026920777309929483) (lf 7453277320681902964756) (lf 14026940553)) (node (lf 12148170915) (lf 1035911484293300248) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 112157300195386) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1130534357749841932) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 1026930672914726919) (lf 909811794104107034) (lf 10268893321)) (node (lf 35738356211743) (lf 9150503889449974857772) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305051) (lf 9150548936441364922432) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 1130514568285077542) (lf 3522871) (lf 3522871))) (node (node (lf 10773348923200854310916) (lf 1035951066443415563) (lf 114362363281476) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 9150485879449511854132) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 8412679180088710447180) (lf 61029808365607) (lf 61029808365607)) (node (lf 3506539) (lf 2007144) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138699) (lf 1035922479140667403) (lf 84671790792716) (lf 1138699)) (node (lf 3288719403) (lf 8265006119719660945432) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769924) (lf 8265105215404137693238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 9150621013826612281444) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 119852807700491) (lf 7453178242589612261398) (lf 14161240211)) (node (lf 34638307581975) (lf 9150395803058917769260) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647124) (lf 119853881704506) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244303) (lf 1130493676490096662) (lf 3244303) (lf 3244303))) (node (node (lf 221197) (lf 1035940073541779532) (lf 11006705700) (lf 221197)) (node (lf 1581121) (lf 8412697176895033917484) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 1026926276613275712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162439) (lf 138000118644778) (lf 3162439) (lf 3162439))) (node (node (lf 56628540137507) (lf 125353654730852) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486189767) (lf 8265105214304626065460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 1026932872340865100) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 6124985639985762959368) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p35644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc9cdcc2903ae1744742539983ae174464e53978cd219ec33b866f19560c7410c85d10c623a129cac34705b20b4c9c853938452089c78e824f1e2d4e469c892cd1e3d4e469c68379271f0c941978baaa71b0a949c5c2970ca14e2616c836b068d202e406880b25414e1e78d86251e4d48869108e94a70b2e142b98b78a70719dc33793818c02192a9bfc4a501814df698e8f4d1eea081c2ee8f7ea61712c42c452f180ba3df47ba930b032e4bc29bdc31306f94de606b93289dc33b8475c817d1d793b860c1817f1dc14dc60329370a6ef4dcc9bac2a526ad4dce1548650a6e30c4c0a2535b85a64d6a9b7c23b26db02b49708738a6cb201439b5345a6ca4d14763536b8d7a3ddc9258f74a5d3023414e8247049609340d992e8a6d302b497e92c8a6cf1fd4397536584b6094479b53638e424d863fa86eca687017c9a1535f8d7a125c24d8f5f24963d6a9aec05d015a4bfc09d46d58daa1d0c159535b85d6072c1a35359901a1d829abc379064a0df29aac6bd011e492c22e8ed108e63efa9a9c25304754d4619c934f86520dda9a6c2eb26974a7435a534984764d1e39c930505614d161278ec0a68700dc0375341a53e1ad299fc0d3261d4cf67af85e31f794c1e98380968def201c37b46e78dce202c368533b9f7e4c547eb533981b64b7a99bc23b0e5a4cd64038738a5fb4bf4397533380be4c6298ac4ad26294cc604480db01394cbe96a8654a65b1bec40286f4a657014405053298112011404e52d5893e4b5297bc49709363ef236fc72b0e661b5436f86e90f0e4bda36dc6db264f1bfc0565325815a1bec37f86d50db61ba43c192f7a5ee01ca991c0ad07e61bfc990c7f50f054c7e97d82b0a63b017c0308f5aa63706cc12553198372081296ac0890d7a4b5298bc3930a360fda98ac6bd0a5a1632989c6bd092e126c988cf8b24963e220bdc08b02f54c3e05686fb0daa1d0c158530da4963f12985c0e501da4adc78d530980de000c09a53078dee4c164038744a6074bfc05653018fea1c2a97fc70b25fb1fd437f52fb8dbe1d2a97cc18f03263c4297bc00707e54bd604180851e354b0604492c0a5e7201438352c380ba00e4066815500de02b496186e8a5e3146c09d52ef86fe0aca976c1c704954bae21583d886230e1c1888376a5d30a0402f80ad258a1bfc1bf86db06ee1cbc17d8202a5af4b5c39552e7831e04d2972c8050e55489e0e0824a871f118c35e924b08ea11cc7e48fbb1fb60184246838f08264b8c7f384a90b1216342c78515244d1dfe402877ea5c712340308193015a1bec37f86d50db61e643c184b90ada0fc2970c8070df94b7e027809ca5bb03c40a252db8e1a1f8c39852d9826a01bc38392d7900a1ba2967c08d259d4b56239845ca46b023c91a52d38dbe1cca968c733015a1b7c381417b8d7a05ea967c29d048d4b3635e8179811605e2965c08b02f54b260dc8202a58f1af40bc417b81f205ea962c2ad015a1d0c961c8050df54b06026809ca57f1af424c8495257b3f249258fd4a577483c35952b98cee19bc10785fca56f1af495ac08b02f5484e3479212a56719e43378409081612b429a5273854a0de23afc689078615a428546e58dca1d7a0e5d2730ec107260e481cb0d054ac627f92af8f461adc371c6e310014ab694c927aa5571a3c9509299a532202a954c2c90cad4a9e1a386630a894a963d182d30dc61d4c17652a38206058a950c68f0da1498e9318760a53f0bb494ec7f90e9f20243a7529b8ff21ada370c7fb0dc21ddc1c152998dce1fdc35b529785520e0a94ac6d50f3212ea949c4dd09fd4a4634e83e90a394a3e25a8654a51b1a9c930528b90161b9c3a682eca5131ab493052878cc60bb2942c68f0d6d4a0e0e18030a5031b9c3b9527f8f4213fa93ec4df0a8949ee34d86d0a4f31dcc3abc80d0ead49de2708544a4eb202c939c80d0e9949c625a864ea4df0b44176526d80f610e2935c5630d9149a609883048fdf1fbc33247a18ffa1e82933c7b70f961da2932c79d0f5f20343d75263901a1fda930c6850d75497e370875b060949763ce87a7901a1e9a3a8c7fd0ea10af616682bd0181496e015802d0b694966098851ea4af15a41e6847ea4ab19c433586baa4a7164c3fd87fd0f8d173e34385cea4a31a6c1b08302a49f137427e524d803200b41eb42438382099412145278a5a149c08042f385e603d4091524b811e129c1d08460a49303c40915247a0ae10648255245800a0004140820524870ac43959241900a1d0a91fc34f0d9148f603484090d52101a91dc78524731f8c38641c5817202f401841c38386071434145338d5214cc03484a7081148de03484a7080d48d62548460a4670bdc091523180d21aec35186a5081d48be3278657053248b625880c0a45719c433e8534897b122c25e52298ace121a913c3f1097248963bf88050f3114e629c86730a65488e2ca86c8a4433aa42a08eb0a43f1a2c0f885d4a43b14d429986a9243507e6047839b03f1486e250806908560e64204521980c6037c218807c83f311c424f845883d307e40f480308f9b20243e652178cf219b490ac5670d91484e35a92118d9e483e3fb920d901a202a905c6930d6d05de07f8176a4131a5435b520789da13bc018520585b20d5c1a25203838e0a6c10a52018ada150e2708542a3ff12dc213c3e9084d) (ReplayFast.packedGroup 6 0x19e42b5866f07c214ec35e8d0319ee150428d8f08a70f0b6c9c38f3088a7189422953cf85124f3aa08c0ad0df62014374805b281f00ec20b8072a81b08f4319844e88970a241a1800f002205cc225823ea8171074992c05b264950269258fd0a80f05549d852f7a5ee3f242498fd4a80b1bec0565403a5aa3e7aa00c00500e54ffe1c0834316314ff69ea82831ee14fee0dc92d0a7f3106c25f53f7868633e29fac6bd092a12647cf93f3a4963e729f8d3f1051e0a447a953f19ed60a347d5530da61a3f429f7c24d05614f1e2f193c6a7db18949f652d1a5a208129f6c23b0c6611429f5cf150d7a19dc337823f1a2e1ce4302880724961bf4784849701594fa63128f70a7cf18d432847ed90121fb433253e58586091a9f1c1b90686093411c53c58d7a4f141ab83611a054f8635e8c4b1ada0dac65b53db80b64f6a1b8c34306e14f7e9b0874680ef016c03b53dd8a2a163c2c353db807201ba9ecc155019a0a0496c53d79f023b947a553d5851209fc7c153d38bee192a9e8c6251fa14f3e1488f80a79b3bbc32885f71eea3e247ce82892797033c9e4c38105654f1e20b83f2a613164425f52d980b64c243df87330406003400292d8a613016c378870f26114afe24e92bea5fb4bf410353c58d7a323c1ad8c34a787125405653c1852e0df2970c013015a4b8436b473f8f7e1cfa913c08d244d4efe14c864aa77b4ef47984ee583823b929dec3431f014eee1498f4ca77303c49b842638112098c123532da65a02b29dbc807276b1bf405653b38532193a777c08d038d3b96046825f04913ae601a80371dca3ae414d8eee8df34d8437c53b181da04d29d7c34304714eb62b68e72a7570a5c1bc53a9810a08e29d2c6470cee19bc2fd84a10c9d4e8e1ad8382a5bf203c3b1c8090ec50a6e04480d904da4b7a0e3c1c70536092a9d0d39d149a043c5fc539d821a0454559539b9e221b2c78a4f0f9e1e0554757539589be4ac2371c6e30f454e4e34786b4a66f203c3d8c8090f614b1e980873a8ff71ff43fd4a198e0602b23cfc8090f3d1dce0a882ec8aeb0b4c17642db85b628643b985749e3b030406d86568ee74e6c96345758ee63c7c2ba8f1d25030dfc94093931a39490639b924105593c763608a190ee63c7c2ba838b273915d62ba8a191e3a1dcc78f828305b619ec33782fb041a3c6418e805f064a4cdc14f8f3103160e0406989471b124b14365849b1e5a4c54791533780be3c6c97a81b925db4cdc96445758ee6286416d92ed0aea3c62976cf1f27364bb49ca93a1164e2e7c1ad832516754e8636093a0a72b3c7c360939527430864139539da50232fa9cad395164d15d650c87730d8207f41c58574a7371b04046808904ee220a9ccc05f2592080c98d8f1a8aeb1dcc9cc8f1900be286478e8f1f05060b6c35e818b0702034c65f89471ad2362415692c506d61d1c24485750fea3cb43979315040e4e0c31f8f30a7333c6478f867b0cde3bf418e82ff271b4a0461e4a1985920b6c50c8f3da71a0de250cc2c31e7a3c7c50c8b9f06b60b2459d4f3d943219ec337817b043a0c7479e9281057e4e565cf836b16254a06940835706d63622940ccab06b6314a79ec6770cd2088c2e8817b0cf619bc10e831d1e7a3ea49ca92810b8a3272940ca1905520b649408346a72b0b241618b3aa5030e0c3b0d2810ec128661618b2685b7286416d8f17a71a3c8216dca1905b634743348677259a3c7c1118f170ba234440eb8bb9065e0c7c65f939386c230f250cd2cd14314b3e94e82ea94333c7416d92cf1e3e245c68e824d0d7a4e4c05980bf14323c5c127825b1e363af4124829f00363cc405086cb1e5a16249c8c4cd0ca9286616d92cf1e3a245c1268219044e3a540678a191e323c7c78e8283122a244468e93911e354e4e14182db122a245c4888d1d049a091c78d824f27263c5c74a8219019e3c649c8c1b926af08fc39d87390fea201c397874526a34b241b082b2a59f0934967938d259a3c6c9a8937b272629c477e81551d293c861648378942b1a642b886d085b70b6c3b9d38d26ad0b6e50a82db272a1d8440687731e423e0c1118f3d07064e8a790ca1505b63c7c1268f211ee24e543b0880d0e9a093c9c8939785a60baa50ad2cd14294e3e7cf84971f553c860458f20943307041244a1585f60b6c78f86d5a71a0df216dc24d0daa0b6c17d836b06ae286450a8d89259a3c6c124802b038e3c6417f8339028a3bf2790c24900564ada16dd3950ec220343a682db1e420d6c9c74f218daa0d541268a19272e05ec78d8f21036609229c7c6690cee4e3c192831f179a0bac0e985d127414e3e334867718a64e3c17581d327310b6e36a835505b64e6a9cad39506aa1b541a582db05b24e6e1698f2102f64e5c1ad938f179a0c7c6294f21849a1af478d808d0492091c00d802f0382071c05980bf04fa0a4c14f84611e2e3c6478e8f311e4e096c02f8203010e125c75e873301421efc231878f089e0e4479084790ca91b5611792cd273a4e6c1ad93a5272608641118e951e323c7402d80cf25921b5439553a7884600ec03953a59e2e4e8e33486770ba24e846298c9d03ae4e3a9d0c325063e2f340eb8d7aa73719a433b8cab27423c5c18f939aa743088c1928f1d070236229ced2cd06aa1b041b583571b124e749cfc22307154e7633486771e2e)) (q (ReplayFast.packedGroup 6 0x3e9c7be80cf0372064497c8fc527f611249ab8d1ca7f7016c05692d10df6175c402921b0dd23edc9d38fe4a5f3124c96885dd1fc94ba60b784a50e963f440b680830c9a3e4ca008fe51efa4ba40c892f926f63e9a974c27f019e192c2eb805b1f5e3f149e98f6703724c64968872f08921fd439d823e9f5f033c249940a82df1d2c7e8808300b63f5c068848b02de09f414c82a5053e3e4c7d38f7d0322094c987416f8e963f5c0b78faf1efa061c32585d70e963f4424580d10106016ca0c8fa706fa4ba49958fc527a63d9c14393faa657122c02d83932655506632585d709160344041805b051202b437e86ff100e1fd438987390f061cbc22594071f8a4f4c98c8f66a80f016c995c41b07e53ebe04682470496008406082c70cad05be3a58fd11fae02e405a84af1f8a0e4c20d932b1f4e05bc7be8faf26f64be27d7c37908361d2c7e880d102da020c02d8faf04fe0e1c7c94faf89163eba974c2fb1fa2122c068808300b61e0c3c287f50fc61bfc38680ad050e3d9c18d9407284505be1be82fb06f23f5c068808300b6071c1258f67036607047a4803900e61ba440286d3002605bc974532b8e9612bc7e2841b016a02e424580d102da020c02d81911e3a3df41448faf815a1bec37e8805100e1e6439c84bb08c6111c2328469047a3edc76d824d26553c7602d81c704963d9c0e0828d28323d223a5cf1d0e9602fc05b8541032605b404186bd1f5e492c22e8471099a132ca218fb91f5a108c7e34fb9883a105c7dc5435819e031476554118a82064c041805b28524dac7b980c5006a1264a224faf853e0a8c14c827d00b63ddc7c58f5f019e06e43248fd328223ef490d8faf0076108c03986e9100a1cdc1298238a823033c24c85dd28153c763a582a504fa02fc05b85410d7a3c74a0e8f9f1f4211742308463071a4b8a78ec74b05460a6413e80bf016e15040c9816d0106016c35e8f1d286a492c22e846108c60e341cd94411f1a3efc7d880cf09325042a22c417283551060c9808300b6034424792e3015a3eb437d8421252950f620b9324a86b016c7e58f8b1ebe034424781b9015a1bec37e8805100e1d0c39c82b126d318b411f4f1d8e960a7c05d8541032650d23a5c5410326020c02d8f1d26d21294325864d0bae5004a098f9f1eee3e2c1bc80cf04fe0dfc15987470e961fd43df872f0e064c640568f5f09324f4c7de54138d7a50f29b4c6bf0d7a504ca20808f26d1510e66a856f1995510678e85411f3e0de41c38656a84f1644482541382da3c742a086bf0cde19e425784ab1f7a511429d94232826146c2b7859b19e13c762a0816d0d7a3c7425a84a50c9619342eb9401284e3b4ca1ec08f2707118401194429da71294326940128aa3b4c060806700d24e0a769cf8b0d823b4aa13c5410326020c9b59429284e3dfc24c80c50506502aa00c08d04960084a204f1d8d7e1af478e808f09564da69b4845c9e3b50f41448f1d0a82064c0b6808300b6508c7e580d1091e02b437d86fd0dfe201440387f50dd21e6439c87830e5e500432585d728a23ef49e98f5f05fe06e410454019f960344a00543d8a82064c04186bd287a512c04784ab0046118278ec54102da1b040328f1d094a1934a2094431eee3e2ca2a80c11da70224769827704a22192a2acf8b1eee0d5436080db0716514e7698277289b09449ff54438d7a023ca21845ca8831b040468247049603040e094409e3b01940b686bf0d7a512c144944d011e12ac22e846101820e6c78e8486a89b15040c9808300b63f2c068848f015a1bec37f88050fea1e643c1872f289a192c2eb94511f7a4f4c98c8f5ea8a3123c068805b083612fc2b683f4a89b020c2a08fcb01a2064c02d848f015a1bf440387390df620143cc86e9280302e405a84af1f7a106ca00944d0471513e28a814f028d500602d9400a89b1afc126944d013a028c028847ea89b3f2c24786bf09063b4c04a8ce30ade12e2a25c5410326020ca1e943f286b50d49b5543d9f963ddc247808d038e092ca1981b32879512601180c0a6d311841cd84870046030478ec0d91e394ba67eb808309164ba47be828726d14ba67eb848b0106023412392e9057e3e4aa23c0d90cad51167cf82a526f5510e26880c0a883036c13d543f811a0a7c125802f0d7a12ac230543d80b63ef47e58f5f095e0344247828d2877192ca1cc5d725a150d61f09435096a50dc0bf9428a86f129433b866f011a071c14f9380a86b12642a080830d7e1af4a19808f095611742308463005e0e341cd8487012250d49719429053e092a971c08301a2106c971543584fa0a0c060824b01b23dbaa19c05b1eee3f2c066808d038e0a7c125841b1ebe07041468f43283302b401c9418a8634f4c7c4864d1f7d50be7f3851b1e2950b676d92d51fad50ae76f92d51fb5500e7d38fa11d9a1504a0154299efa3b1c7bc854125aa3ddaa13cf6f0c9a3de29e8c6cb27a11c1638280aca84b0d0ca06c62508965032a11cf110a823c22a10cf15092e3c22a0fd36b092e3e027d5d3cf1f554af635e92bca83b1af47ce8fa7249615047cf539ba6d615047be4fab9ee20a2c7d5457da5ea1af42be8d0302e603b49cd457da77a0d0c7818f7d0d96146c2be541b815a506637d88050dd201caa0bc46308b93bae0be8eeaa82b016c0aa81368067016c0198072a827) (q (ReplayFast.packedGroup 6 0xe4c2f183f7265614547bc93d7894616329e7c16f26f63f8a9e3c58d01da0bfc28a935ca7171bfc3fa872f0df620143748f81011a071c7b5835527e2016c9eb8293036a4f6c1258203029e008401582fb05fe051478a537b89620c449b4c7031ef54b6617f92d8a44b3edc7de8f75091650dc7df4fb787c2124c2468f77286e3f2a485c283051a3d42381c29f2802195a36dc3e11eee50dca1943118d7a12c42c486bf0c9a167a150c0ed05fe4d720b7c6bd02de0a84912924b1f8a1c0c48586db1f4e061c7f383110516126c041805b03723c862f192d08db7242c041819106861b6a485c0c501a250b236dcfe705161af49258fc50936023c02d80ad0df6201437a86db1f264a3c7eb92d5093e3c8476d46db8d7a492c7db8fe71f8a126c145805b015a1bec40286e90dfe1fd43c1872f12160a5436d490b9fce0a2c7e2849b00b619dc3378f670c0a06e42f1820912160fcc1fa82fb05fe001c28a8f1100e24c960a7814a8e0705bc1508fe70d7a48949258fc50936023c0418f7d038e3d9c14785e326d21c0c7d3819126494da61508f7d244a033ca2082931f254c967db86bd24964c947e24fb78d7a492c7e2841708363edc0fc8fd6a44b033491252f19ece3f9c33b866f1f8a1814971c5e31a2d098e1498262a44b0a847e8922525c63e9a188cf6706221942971c16f1e2e1942381c08300b602340e3829d1ece092c1be828f03660bec10187330f7e1c0c0c380aca44b05bc1508fe7092e020c02d8191052202b437e88070e261ce43c692251dde50947be522582de0a847f384970106064402d8291015a1bf440387391ece48947be8625068606e411f5225854205bc7f384970106064402d8291015a48947c9808d05224c3c1268249038209747a45225811a1bf440386d70df6201437a82a10106016c1498263048e092c76d824d036600d47f4d419088605ae0b580129e43094479042a182de4da41508fe9052a19427f4c6db25c61952790d41728311b6e7b9864e871f00e403942a185424da40b7838f0db63c8406780c501a2500c14b940e9e4305bc9b482a1071e1b6c04786bd017e11841cd838d04fa4afc0c9808300b602b437f87f50f064e2c0b78fe300b650747a993c71f351b6e116835505760a9a1c7c0cd02de19440b792bf0106064c15086db1fc60a2c02d80ad0dfe1fd439787830df620143cc86bd26d2492c35f8f731fd20e3c0b6859b24490e3e35e924b071e3c847ce4fe99fd23efa7b9c08f0d7a3dca7f4c28b00b63d847d081b90bc60df417d82088db705bc9b482a10326020c1a186db25c63fa432a52e3893e504a7f4c6cb0d7a247c04786bf1fd2117423080c128260e6c06c84869fd3127c32746db8db60314068942a8db73dac0dc82890cde1af492586770c0a023c95f805b015a1bec37e86ff100a201c3fa86e90f321ce43c182390db63e647a5825107363b7c23a845e8db71af49258fc9011e4afc36d838f1fb63dce24f80e1289211821c7c05b08360e3a36dcd190c8b17747f4438f811e1af42b9856f07e212e41c6846308bd0a8635e9369249605bc95f8193010619bc33c838f1fc61914777939b1ee20a841be944105f60c6c781853b01da146c9ae816d19ea18f467b464582de0e3c7f19369011e4afc0c980830d7a191436d80bf04fa0a741498461283a3d4c7c1839b0bc6033ca1e8f9a8db719140b78fe326d2510436d93f1050a0a3c1bc83871ea11b6e35e808f049600bc22f846308c2127c123824d24964afc0c9808300b602b437d88050dea4fea322c38f0d7a4da4925816f257e064c041805b1f023d347b8828f1ee6510436d86449ee705bc7c08f4d051e4e6c9b4808f0d7a02fc22e846108c60e341cd92e328211916385837d05f64bc49bd8f02871f4da4047816f257e064c041805b0d7a0e3c05f827d08c20e6c3228eef052a4e6c7b98f6f0076105c067941a8c8b4da41c780bf04fa191414993cf019e0344a07d43525aa3e329e7c16f0cde1af49b4924b011e11841cd845d257e064c041805b0cf202b437d88050dd23d2c365865502da1334686856d0a6233da7a5c05b1f92503c7dd4645a6d2023c35e838f017e11841c6845d08c609f40b7939b1f024b8c7a580c528510e3e9b4816f28820e3c777939b1dde4afc041819300b64f3c05687030f7e1f947c086cb0c8a17647bf5441811e030c06780c501a250a412580210182127c7c682631da90e3e0b7835527e21af49b4924b011e4afc0c9808300b602b437d88050dea0e3c7a5824704960934017846108be127c23193fb8caa098c9fd9419806a025a9fdced51d863b4420d93838bc64c927a5c6cb02de4afc041819306aa4fc402d80ad0e061efc3f2939b1e9a178c322438f811e020c35e8f81048e092c126802f0382117c7a58463071e00e404b8edea6d315047e753578e061efc3f28fd505164afc36584a11f7a3f5432285d91fa548962c88d0c8e974da411c416f8106016c35e816d0e9605bc047924b09561174a1f84611f8a118c7be838d07363edc01d8417244a3f5c96a8edb018a4ba413e829905463e4c7b38251037208e403992f9a6c21cea974c08f09561af49c152258106016c068848d244a09f41528fa70322506a912c48d01a2192c2eb84bb244a501a0b7c74b02da020c02d8fd102de4ba413e829905460a9414f8f931ece) (ReplayFast.packedGroup 6 0x51c21c8327199236dc1ad8d269e273c4c2ee8f670a363c02789cfe50a363c4a775c191017e02e4041802b01ca03c4125817306863baa983c1910066020c007839302e60d0c36d4033a60e00cc9f3533b81da5052019cf1700654c1e01992ffa6ea3f8a019c0331f494ace05692ff026d3ec67d8838d07263f3c7ddc6bd08c3023c2304fb189361af42c6851500b60fdc2f18f64806703340194f4385fe189461e4ed5894612b47df474b9daa098c7bc423d8cee19bc7dd416f883a3f620b5c7130e721e3411e403382de1b0435e816b045a0a241a18033087a023c92584a908ba16249838fb10e964cec7c493cd26aa3d0c959809104a24af431d827716554f3625a86568e97023c35e816f095211841cd924b1f5a020c7ad874b02fe4d523a5c1b90076016c21080730dd2201439b874aa70318b411c4fb1a60e1af40b78033095216240b5849b091a4e0439582a326764ba432b472b811e1af4254846107360e3401680230b12117426682890106016c7b08fb1037200ec20b80730dd22014369872b00264b2407480ed05f63bd4785815d02894e060bf942aa677023c35e84610736008c22e82951ee6030406c9228a60f00cc04786bd02de12a4230839b24960e342c6851502d60a24041819100b602b437f87f50f063f0c02d8fb907e100ce0198fce92270a8c9e9403382de05ac01984bd0d7a12242c48343092e122c21f844919be244c7a184cd1fb53d0e151943105523d2a489c917122612241aa867b0cde4cec7a192f7260e3dac98a82ff063a30f299dc3550d8219ec33792b3262a0c74940838b197d4ace1aa86c11f120e2c7e3c381197d3d2e26686569e8719dc33782990c963d0c30044bd89263f3a019c16b05120644041805b015a1bf440387130e721e347a5803302d60a24041819100b602b437d88050f321d0c1aa816f0d7a3d5c2c685151fc63f1c7b284bd05423ef498a8f089f8f1af42c4858f0546192c9e68295055250c49e984bf084a3f1a25ec6bd02de3d5c2c4858f0b1a14540b582890106064402d80ad0dfe1fd439786fd100e1ce437d88050f320d0c1aa856b0d823d940dc823f088e0a8498392b3097a4cec266838b19c632c41b092c8a6774cec785532580b650e2959c29925654c1e7e493151e290a860c8808305414ace7ab83550cf619bc7f48fc900d24c547a1831d1e2a0bfc4644fe980b650ea7abc4ad09623f22019c16b0512020c0c8805b015a1bf4403878d0e721c4c0198f4b847a3f3a79fc05b000e01ca11ec34305120644041940c806705ac1a1823d1e7e00cc7ea82a31da6195a019c03305463f8a79fc16b0512020c0c8805b015a1bfc3fa872f1e7e3d7c98c85dd1fa53cfe0b582890106064402d80ad0dfe1fd43c186fd100e1ce438986fb100a1e641a1816f0d7a112c7a58eff0b1a14541f8841d1fc108f60b582890106064402d80ad0df620143cc834302de1af47ab829500663f542588ed30b123f2c2c793f8806705ac14480830322016c05686ff0fea1e0c37e88070e721c4c37d88050f321ba41a1816f0d7a112c79f841b040e0fc4231844708d214540198917047a163412680b50962028476f4f5787c205bc33b866f1eae3f542588fbb85324e027abc16b0512020c0c8805b015a1bfc3fa87830dfa201c39c87130df620143cc834302de112c7a58f3f05323f8a7a5c05b0d7a106c10383f1088e145411f858d037212c47b54f3f80b61af477f858d0a2a0fdc2eb864b1fc53bfe25184b11fb5081e02d86bd08360fc49ee84b882d706440b780830d7a05ac21e808f249612a422e846108c600bc1cd82071d8250fc12582490526093477f92bd1f123eb4248803b26aa4c1c7f44eff8d7a492c24d848d1f7650ac7a5803b0df2025a760c43d26d612347bc92d5071f05fc76342078d7a12a42c68515011e11841cd838d004600bc925835500b63dec0e3943f04964fc414980ad0df61bfc40287f50dd21e0c7a582071e7e3d6a103c05b07e20fdc20b85e31ead05ae0c8816f26f64f3c0b5849b25ee125ca0f8069262a02340e3942126be0bfc9ec8f8b05263d0a0b5c16b1dde3dea0b5d3cf052206440b793c702d6081c0b7819101063d94046829100b602b437d88050e863b0405d8f3f262a3e441c793ef04910e3e37f87f50e5e1bec40286e900b600bc0d981c1040a080c2eb82ff25663bfc208838e9e7f023437f87f50e5e1bec40287430dd20a4402d8f891fd20934124802b036607041018f3f05f60bfc9ed8f07029e05127f4c29105613b0604686bf0d7a091c1268ec1095a1624a00859e9d831bec402874305220ac47c44207811a0a44041819100b602b437f87f50e5e1e0c37d88050dd20f847608f5f267a081410381b30022001417d82ff04960fdc0378f09017614549924ec181063d941c9808d00b602b437f87f50f061af42f183f70a2a163405f824b03664b420b5c08d0106016c056816f05263b9413182470496093401081b302d63d0c7608fbc9e871afc35e84ad0b120304070859e9d831bf440386d70df6201437a808300b63cfc76880391fd105ae041805b015a1bf440386d71d8200e47908f5f072605aa790c05b1e413b0637e88070dae020c02d8f431d820e4c01a816aa78f0a44041819100b602b437f87f50f061af47bb8f4d27f63dd498a84ad278e3c0a9fdc05b0d7a)))) (q (q (ReplayFast.packedGroup 6 0x1b2c0708d0313a6275c06083432775003e0c8808300b6000c0b7846527e202b401986bd09660f84925844b001e0d0c67f93d11a05003e03484b91fae3df4070800e897301a401986bd0d96275c25c80c105263dea25cc0e102fe1d2a225c1910106016c05686fd100e1e3439c871300661af47ed938b257a03841a181b908961134480823908c6025412680a31dbd12ce9f880330d7a19dc33786051f8a12cc2f189c319fa39941a186cb1ed23df2259c6fd100e1ce401980830d7a4e2c1a181b9270233fa232c23d053201a43268fe51ec23de414681b91fd105be0c880030066020c02d86bd017202fc0b793f1015a1bec40286e90e4a119475c84a11fae3f6c3658d0306863de43a58ee50496091c01a8f45003600ac0d9824d27b6076c0a782e9021a048c77a44658cee19bc1f086051eca0644041805b015a1bfc3fa872f017e02e401986bd08ca178c67e8e6506860dac3658f7d26360822232c1910106016c05680330d7a3f9c7ed938b093e4d5c1a1862119fd05be0c880030106016c25584a5095e3f2c7b08fbf07260a3405686ff0fea1e0c229816f07e5114e2ee8fd88007000c7d243ed8f02201c3c6400387da000c246849109160c4495e400387da12d435f86bd0006081e2cf8588801f023414980c0800f023c22e400383220fb4019808300b612b425884a927e202b437d86fd0dfe201440387f50f321e343c180031eb63d7c7b583931caa081a001c0830322016c05686fd100e1e3439c86fb100a1bd425484ad017e02e4019800308363d5c7de846508a2113431280070965000e041819100b602b437e88070f1a1ce437d88050dd219bc2588677095a181425480bd0066000c7de84651e7e1132001c0830322016c05686ff0fea1e0c37e88070e261bec40286e900661af4229834302e633f4072800f000603b42f183f100e2513c78a44538106064402d80ad27064e2a1f6c0330106016c35e83ed097215ec2298fa71ea63e740c9806924963e7c36d93f11fc602b437d86fd100a201c374878d1e3a0e340088f3f08223baa36dc2990c963f942eb8fa91ee210941438fac8af71af4247848b2619114e0c884b907da00cc041805b1e424fc405687010fc61ef47e284531ece3dac36585910af5114e35e924b0106064402d80ad0dfa201c3c680330db63c4c78083431a06114c7f14f018e021f8c3de86fd100e1e340c8803301063c049c54f13882201a4041819100b60e340088eeba872102236dc6bd24961bf4403878d0066020c77592710686340c36d845388a63c4a938c0691ed23dea7e2c6bd1f8a3f243658d0313a60d0c7ba8f6985263f92790c1910066020c02d86bd047a0a6432580692496175c7f28f2124e23d9c7b48f4d084a0a241a180ad1a06332437d8401100a33bc3cc8571097d49c60c880330106016c35e828d015a1bf4403878d1f5a10947e98f7f089a11a41a18edd120203640604fad80b602b437d88050dd201cc00292d09e430644041805b1e423d9c7b484251e9a3eb414480ac9fcb023412382c7858e03027d6c6fb100a1e649844f2180220644041805b051a4b4225cc3ed0066020c02d86bd017202fc24484b91f4e3e740c9924b095e3e7c9f88fe3015a1bec37e8805100e1bd439c878d1e3a001c0088f2127da3dc2790c263048e3b341268469012d3c76229844d1ee211a41318ecc9e271b2c7e84f01896a1afc35e8f010d9615ec25b844d1be24dac13184829e033f447be844d04c611a476d44b987da016c01984b924e13bae37d88050dd23cfa75cc0bf017200cc35e8fc51f921b2c681834327ca3dd225cc191091202fc05c8083095612bc7de8f5b051a02b437d86fd100a201c37a87130e721e34232844d000e112c259cf7504c6091c768824d012d119614680b50172020c231846508d23eb4768826300a23dd49f180a087db00cc041805b0d7a19dc33783e1091a106c259823d27e218141f68fa71ea63f8c0c985e3015a399437d86ff100a1fd43cc8783097e15c425c43ed87c212cc11e93f1091a020c02d819107da02b272ac45308d23d341318ec287db016c246841b07c208f437f87f50f0612e437d88050f321ba433786770c0a1b6c25a86bf0b36106c24683ed280e178c9848f668db712d435f859b00661af47f3938b0b224fda1f6c03300b61af400383ed00e2068c72a44b987c20fc41fa838d07263eec99e8fd48967106c24683e10066020c02d86bd0cee19bc2598fa71ea6064c25c8fe327e218142f180ad1cca1bec37f88050fea1e643c184bf0ae20fd225cc48d0066020c02d84ab1f3e0e4c25c932b0afb17747d444b98f021e0c40387f50f1a1bfc22680ad08d20a1c76682631ee112ce20d848d07c212d4154808300b6064436d93f1096602b437d86fd100a201c3748713097214542be80bd0066016c7758147029e057403880391d7115f6041819100b602b438087e30f7a1bf44038713017e02e401981650afa50bc78e824b0a3606cc7908f0089731bfc3fa87830df620143cc86e90172106c246805b0d7a0fc41c6800708be01c423181a309711b6e2558191091a12d4019808300b61afc35e859b1e2602b4144828d0db63d9c7a682630b22120c76184691bd13c4e25580bd083612341f084b50066016c03586bd0dfa1bfc40387f50e261e0c98383f1280e14547898eeb029a) (ReplayFast.packedGroup 6 0x3f5c02f81b90916035496844b38c9a1afc98a859b07c20a64032800309664884a0e854101ba0d0c7e59427018112ce32686bf262a166c14c806500061af425983431d423e8406e8591137a0302259c29900ca000c35e890101820374757444b8c9a33bc22084b1095e15f47318eb9089603542594eb981aa3f2a225c3430d7e166c33786790a8214c42254e6381aa3e8272ac00301aa3aaa677c00304523a72590c0dd056e4ca2220c44105120a1c7a9444188823dc22bed2f51ef60b242be8b20986b08a474a457d891212bc98e80ad0dfe1fd439784b1186a3d4c7ce857d263130d617d8003138608a49104b21891212bc98e80ad0dfe1fd439780b905322c849cc8f1882e705cc11c4b21891212bc98e80ad0dfe1fd439786fd100e1c4c25880030f020d0c0b9822904063a6a0b9c00d037205cc7af85411ecd1e06001874b84523a82395c4b1047919163228f148e0f134c32b47039e36188416d46f58a6e1632001d2cd00063caa322c6251e0512f67c085e31e99114e35f86bd011602240478ebd090611947934441851a3d32159c77f0dd105ee0ca81991e2205ec79641c7815a4a5437d4003819a000a0d9cf531fc61af433b866f0c0a3e742f18e6281573dac3228fc8815319147b5403385760302001c0030ca20acc0d9800300661b0435e81c701521d2c39581b301521af49c78fe32496126c7e140a9838e06cc24486f50152019c48982a325d202ac7ce84931f3d02ae24492e900661af41a18ed319fe240422080c109a2335a054c6f5038e06cc05480ab0912016c03586bd097a1c0c9fa8f531f4e3e742c6852d0a2a3c1478780ed282a1c1c38688050fc61ba4398806f263200ec2eb84528e071c0c0e3800300661b0435e872b86860e2c31dc381196d12f637a8703038e06cc24984bd1f3e4b540bf8ecc897b06cc24c84930c76000c01983430f021cac25e4781845a1b0435e8fd125aa09dc76d825116411c0e0d984890c76000c7c68703054650c497484931f151c0e0018f83038e06cc01986c10cf619bc3818f890f0212547c9931507160c744e1d3c527c11c0e0d9863b0006124c24c8f8b0e563e4a0e3c1b3000600cc36086bd0cf619bc38192bf0e963f8c24d8497283e02340e389c31f860e2c9259315063a3e7c5c0c38127c1270e35e930c8e974c4c7cc47038366000c25c870326d612549bd8f7c8e073b047db44b989121c0a0d9c0030ca206cc159c63525fd06ce159863b030e020c02d89c3000606cc77793fd015a1bf440387390e260a8c25c874b1f42129432589130bae3e74a058fa88e970a8c03380030066020c35e8343120205cc006823904a2195c25292e90c96030476985d701b63b744898faf1da112e61518eef1ef2129432589130bae3dd4a058f7e88a7486c7cd41b383660ace00186508367061c001808300b606cc22993d5015a1bec40286e9056612e47ce8f5303724c9490d8f9b274e3ea225cc08300b602b437e88070e721c4c4e180330d7a0d0c681890102e6003411c824d04a2093c5c0805b015a1bfc3fa872f0df620143a19350856718ec0c3808300b6000c22993d5015a1bfc3fa872f0df620143a189c300663d847d092c905f64f1415944538c76061c0d984b900064da20d9c1b308a6000c9ea89c30066020c02d86bd015a1bf440387130e721d2c7a98343120205cc0068239049a09441278b819d864ce4799474b8dfe1fd439786fb100a1d0c02d92c926320bec2ee82b3278a3ea2229c00327aa18ec041805b1ec23e840dc819108a64b420d9c3e1036650dc7bd41b3938618ec7b08f791f420a34046829f0496091c0c881b3049a1d2a4e1c0031f211e361a182ff18691e0635e93108e97020c02d80ad0dfe1fd43978033258a080c17d93c48deb000c32b46db8d96178c732463b80064f3215ac6ed0fea1d1c15a457b8d7a0d0c3658d02897312942578fbe896712c42528fd688cb11a44b9445d9cd2395c2b88e3688971af46818cf90ae233ba188c19103263e9a001c21d1e2e000a0b7d2fd0159003e14392c8800700cc35e8003001e3e84070816f091219349c7831127e505be001800f1f420384019808300b61af40b78fa70946061c326858d27e20c4428a80ad1f3a1bfc98a87f51e0a1c2c99d416f8006003c7d080e11ea600cc041805b0d7a064c0b7864d27e23f8c05686fd100e1ce43c683111f3a01a49258f9f089603041498f7103724fb2225c6bd011a4fa44e543119fc63d4c35e86770cde0f842f186051386271c7318cfd01820a4c7b882b904662e020b7c003001e3e847a9808300b6127c25084a51f3e3e749f88fe30726178c05686ff0fea1e0c1f9841d1f51003e00180330d7a19ec337800f02de0c442258fc324964c5418e94211fc64d7c17f8c8f0c763232225c6bd09121624019816507c2126c97b8fdb011e11747b981f909920a4c7dc93bd199105be24486bd02de4afc7f3849b092e50247e2416f89121af411e924b0c9a3f5c24a8fca801f003c001816f0322020c02d803306224fc405686ff0fea1e0c7f18fb10df6201438f86bd0b12163c035867b0cde3f0c98a831d1e1e4f140d8416f80661af433b866f017202fc25184ad096212a477f8ed51ec23f2c30285e31cc633f4732862506b64f1c6b382c5048d003e0c880030066020c35e816f08ca003c7b38f611ed6)) (q (ReplayFast.packedGroup 6 0x81e02f820483a3000c75b8e9d0c4a0d0c7e340ab81560a7c0468247049a00f44858191010607447af8f8b00be0e0406984b92589074601e80ab0d82023414f82470496070413d8021049a242c0c88083000612e40e884b10182035c1038e9e83a31b041c5890b0322020c0e8820701ae03042528656840f000c74d80d300be0e0496241d180061afc35e8e9f1f26035c2a080c1094a166c7c685911ac633e41ad8e5a82f71b0413b80031d3a08f474f40ab807a02ac7bb83431ebe06e40018ea900c63e2c485819101061b0435f86bd07160e040698cbf02e6035c022817b096216242c7859f09a601f40a781b10e461f8c39e938082f71af465b8cc30d7e3f442b78599197105ce7bb8f8b0d82514a055c0ab094a00f448581910106000c36086bd071605cc74d8f4d1ea2018c06f83430702034c4778cbf196e111c2248541196202b47b386fb0b1220142c784c90e3e06c40be817f029e3ba4761804d00f905ce360803d071602ac252890b0d7a05cc2c4858d040e3dec1a181d1047205ec1c082928473000c75741d1807a02ac0b9890b0d820e2c25286bd0b1a16241038f7b0686036c0018e9f02f608e40e881a5052732fc22384cd196108e633d866f092611247c48cbf262a0c7494041d180063a7c0dc834300be064404181d082f7011403180890cf619dc337867913860c740a18141262a48641d5822702f5081e28a86c104ee0e3c103823d068608e435f838101a64ffc65f8251268a111c2248ee1009232c415084851d76056c90c423d8006513474841b38e0202b20b9c05f0d8200f41c5890b0322020c0d9823d05260d0c18884410a820e040698cbf089202b437e88070e261ce40b9824f044e3d22220c6c1071608e2188c0450cd21af433d86770cde3e4c2a089c3063a057c90c82271f0a174c79d8f970b8e33ea149c0450122037c03186c1071612d44858191010619ec3378f6f1efa50a40698b81092a02b417d831d0dfe057c3fa807d0e5e10bc9be423d8d8209dc1c78343040e08e42a0944d1db508e635e863a840f05fc76541b380061af474e8e9f24420d0c31d40ab81563d341a1803d1ea21b0435f86bd07160e0465b854103663d9a0e8c239015902ae01e81d112161b0435f86bd071602ac0d980d700be06440418207068606e411e82398dfa201c39c823904c70934994423d847a3e347eb80d3278508f624580d50159081e35f859b0d7a3dbc7be8f79070215042c88d6281571b0401e838b0d7e1af424181b30d7e1af42cd8207068602ac2a08cf9035232da103c6bf0b363dbc7638f7d1ef211a41c085911a7507460018e9d06861afc35e80a9036712c4103417b83a200c2065c0031d6e4884758857b1d3a098c0bf8e90815705fc76d40a98d7e166c00186bd24423ac4755859119f100f601e8003186900f63c080ab01520234149824b004200f432780e10942030201ec083032202ac97b931d01520234149824b0042091c12682631dca032c01e817181c2128c06040cb815608a433786770c0a000c35e8e9b1d6e3a9c91086db1d6102ae0018c350152032c257800301561d2a065c08d0526092c0108fe48157020c055864d015202341498247049a098c772822d263a489401ec22900063aa40018e9b1d563a5c748828d007a11a40658097a65a025a054c6770cde02a405593870322063c1888f9f1ea63dc47f18f05262a18943028f9d0366178c0b88d16815708f478f819502f602ac77e423d8322063c1888f0501574c5439540a9800608f4225938708ca02a43a5867b0cde0c7422086bd068602ac7af8f091faa017c0dc80ed05fe310461e86cb0c6e3f4410484ad0b1a1ccc28a87bf0e1e04ea055c67b0cde0c741a18229096502a6001874b0cde112c33b860508ca4e1c33d823d063a0d0c0548f5f1e123f5499e82ff187502a6232844b270e19ec337823d063a110497a80a908a6128c05544538d7a19bc33c86f481570d0c97b931d015612f47b584531ec112f698e81b905fe3c1c7858f150c8a178c06a93ea815719bc33b8605187a30ec31280aa8967000c74d8e931e863ada232c44b270e19ec337823d063a110400186bd1d3a3dc47bb8f4d1e063e0402f80ed05fe11941f084b3095a163428a813b0e1a1f8c39882251e6e06d410144b38d7a3df49cd86cb191d11967c086770cde3dd430284bd0c32328a225c44b0e063c9a225c64d047a1afc35e844b0afa01a41f084af040e193414c867b0cde0c7435f86bd09660374060808909061e347cf941d1f421194766478d8d7a0d0c4648901122e23e4a11844705fe3d7a2bec72b045212ce33d866f063a000c35e8e9b1d263a84910878c8897193414c867b0cde0c7400186bf0d7a3a747b88f771e9a3c0c03180dd05fe112c25780c10112239446b8483088e2352225cf030d7a19bc33c872b1eea14ec7be851b0a8231f211ec23d08964e1a054c3430152189468e86cb25e102a633786770c0a3f247f385410151112e11e8cef0452112a229c0d5276e05aa054c6bd068615ec0548cfc8897000c35e86770cde3a6c7508ea91d6e0d0c3128cff24424c5430292e31d4d08f6326829900ca110400186bf08960b6c7938e951e52037406a857d047a030498a808908a6166c7968483088e16444bc444b8c9a0a64677844125ea112c11e864b262a175c2598f671fa2) (q (ReplayFast.packedGroup 6 0x8ee042823a87e701841f9444f810e113a1f8c06107e10fde03083f687eb01841fa420980be082209dc05d027504de02e81368273017409c413580ba04d2226c087089911460438450847f021411f44538d0a114a3bec7fd0fdd1dee3fe87d08ef31ff43d5475b8ffa1d6a3b8c8090f251c5e40487168db31fd436c47298fea1ca23b6c80528091b4e40286d28ed720143f047558ef61de23a5c77b0ed51d163bd87548e3b1dec38e473d8f961f2239cc7cb0f6d1cde3e587ac8e671f2c3d147318f961e2a38dc7cb0e351cbe3f487dc8e571fa43e947278fd21e5a391c7e90f111b7640686dc8e3f1dc43f347138ee21f62386c7710f811c2e3b8879a8e071efc3f247018f7e1f5a37fc7e30f791bf63f187228daf201c36b46fb900e1df237ac8070e4d19963f986648ddb1fc433246dd8fd61992009c6dd00251b6636c80128daf1b5c00946d38da6004a007c05f001d1b6e076805d25cd0bce02982f2848702341214459811e1162052c0890149028604480a08ba31a1c2e842f98d160be222dc08f08b5117e047845e842b019c10a424b811a092a122c08d0489092604682488a1b1a2428645578d7a155a2acc6bd0ab1156e35e855a8aab1af42aa440980d210220a5c06502950536032814c80fb018c03e409f8112027a04ec0890139028e04480a2829301940a4414780ca051a2eac6870ba9174e34385d28a271a24289450f8d12143a285c6890a151446344851082ef022c0bb4175811605d22aec6bd0ab9102e034840a881b01a4206440780d2101a35dc43d02f519a60ae93b88c8b1a8c930463b874248da2bec067240515ee0018eb0897f000c75444bd80063a9a25cc0031d4512ce0018e9e891f000c74d446580063a4a220c0031d290fae0018ea08757000c75a438f854a4dfa056c0ad23a90dc606981b901060a040ab83ab26850a560bf8ff6815b0a54056914502fa437c0ae817d04c6437a056c295015a44f40be90db02ba098e078814580ca0512056c0ad052a098c1b883eb202e0e3c0ae90cc87d706e40428283068608fc39c88070e8a094c2254371a26e05f40ae90d684c701941318371202e0e3c96e90cc871f033c1418157071e4d0a1b8c06502fa4b74141808503720d0c11f8739100e1d149e5900084c7019489b817d25ba435a074c0cf268502b614a80e9228a4614056817f213502b68ce828d010606e41a1823f0e72201c37e873b0fea1cbc0c8804501ae017c032815f00fa4c648e285dd237610bc8df80d5015a123c8e1852d029503a614a8371088203a4849817f227903a61c0913d03220a0c0af822701d203c402280d72652048c102c35104e503a6022806502be089c8b681b5235e035c03e80d3227a020c86d80e90082098c02f82ad258a1d1c3fa86d90e521cbc00981df040a0fac2e391a9085a469a229c6a50d751106141808503721104229907d04a21192234c17f02fa41aa229c1b908a6094412782272105114e14180850686114c11f4441888206e40428283044e44bc12784658476114e39c88070e8a112e069828305611126128824f21050dc68c191370702034c1a18283010a089c8b481b7049e490411f42a1a60a1ce214ac2a1052a46248da91a32296020c22480d306e11126127822722e50dc60dc828126910a5614a9145230a4674886808303220d0c14681b905fe08fc39d87390fea201c385876d081e06841b842958506112422582952216424c17f8453044e45b2229c0c900be06d412d924304050a56141808503720a5487f9073068608fc39c88070e8a094406482b0852b0bfc0dc808500be0a0c14a907d04a24bb214ac2ff0372021402f828306860a52225d13702fe422a224d193235a0a0c22090ff05fe06e4042805f25921cbc3fa873b0476093c113912e888306e40428283068608fc39c88070e8a034c14180d727de4ca2207c19100be0bfc9d842a1854247521d5c6e9100a1cdc9a942a18542464a1c7c6ed0fea1d1c9e442a185420bfc89042a18542405c8a290ff032a4f62188c069081d0a86146805f010646b41a181b9052b08fc39d87f50e5e4b22123c5890b1613c42ad421f8ae22dba0e8c7710f2105ee78b803c82e7132c23f416b81ce054409a40a9805a0f7201ed2cd000600f405482211d29032e01783dc815302a401e800304423a82054c6c101520e2c01e8eef0006032c75481731dde1b0432b816b043609ca065c03d01521b041c58221019505ae06f932881973bbc00186bd1d3a3a7c0bd834303a20e041238cbf196e195c753844719623ad42658479195e105475140a9807a000c150803d0006032c18880a9007a3bbc97a821f02d505c6200853682d706447778fab052a019c0018eb71d3a125c3128343122e24440b588070dfa02b40b88e54862300f400182a1007a0a5405484b10c96175c123864d1dde4bd435e819106223ddc7e58eb91f7a3f4c1448061091a106405686fb0dfe20143fa87990f0612fc9ee83f48623064401e8295015212c432585d7048e193477792f5043e000c74e8e551d563a9c75a8289091601841c98419264502a601e800301520a8610f8ea08197087c75440a9807a02a410f80ca85274db411f40a9807a3bbc326821f0151091e25789128153000c74e8343015100f601e8f2a847b012c90c403d807a3e92055c29f0c9500f601e80ab0ca1) (ReplayFast.packedGroup 6 0x31f625184d70181310626f85488017017c3c3932125a64c9c005820697031b1c23f4b6f8ac6156a590c051013d001e0038461073648a24e1c393083a11ae1f982b3856601ca09dc05d0a361e4491d813a812f00ec067842300e500fe235803f012d26f6022809e8ffb007c95a47e18b0a13c42aa455181f205d20bbc55102ed1f260ae81448f470ca40a646fb832a0bfc09a466989e2157c2bf8554889303cc0ba43b7873214b422440ff82ea05e407f8554815b4c7c387400fa35a456c0079193015a0edc4de86690fc10ede1db89bc881f17b42f98682876f053c3f080f1028a0bec3d191d4874b16d43414389874a0e8c3414293810a0a241a1829286d310742ee807525ae081a007c00f019a02b214ac7c107ad09b6250840883c30bfc20740ad83c202b211fc4e90a1507861149050801f003c8d64077836a4f6c96b8202801f464c056829500ee078437492e5001e0bec9e041e1a7b6088c8be4077852a464c056826d2296078403b8369047e1ba21b4c91320f901de14a826d015a464c0f0907d050e06e403b823b04aa088c897423f850e06e49729365001e0da411f41e181b20a1c0dc829b225e1f249ed824d0dd6028c04e86f50df6118c0268051219a45440f0915e85330e2436441e18072171c21181e1022a0eda136c295232602b413680d90532061c14381b9068601dc11f448980a603c417b83e782ba048a136c18723260a5414381b904da01dc11f8343053305fc84f4077850e021402f873b266a4d849b393b500de01dc9998489007600d420883e70bae42943fe90a684db02b48c9829505320a1c136817d25824392246d27907050a6614381b9010a017c1a1823f0e764cd414d936126ce4ed49ed806f00ee4ccc244803b08220f9c2eb91770ffa45e2136c24d04da1f248b94295a32602b414c89c3091a037406c8294891b08a4246900d0cd22dba246c2950112063c14381b9010a017c5c0817d0536093480090210476013499a809f276a12348278479208a010c3d685c520a50a66056829901ba036414a9016853302b414c89c38452405a207c05f02d61c3c969800e853305fc14c9193050e06e4042805f138640fc7fb83430322022411f873b266a4c049da840f0912403403280c0938708a40564299a3260a1c0dc80ad053240fc1a1817d047e400439d930114e2103c0ae900c8533061c14c82870372021402f89c31642427c85984690686011c11f873b266a4c049da840f093641cc853815b085e01f24e1c299050e06e402f8b21138642b261ac73b2602103a5c0d379013a01345b7c17d2001270e042909f21660d0c0c88491052525e60628913806a01ba488c0bf09b11eb60db823b0f5a077a485c4e90ebd23be078814c901b015c1eb438f80ca0e3a3fac2fb001d1ede152922c889312b420340ada38202b48c9844901a644f40dc828120fa09443db4449889220343fa48d585a60d12224c4490feb05fc8494449a0a206e40698227089102b605691c08fdf128420347e985d61d3c3ba838284134b6c10447e3826e1f4691c801286e3128426c40ad815a46b2074c0db08f6027a056c0ad01b61f8a056c7e32326244c0568371202e456407490cd0cd243fc0aa87ef22bd03a60dc827f02ae03a4374936512150dc63f19193015a1fa41b8814f23e21fbc8fa437186e219a43e887e182aa44823e8c3710fea1f443f0480987320f5a3e8c24d0cd202cc3e891030f120bec1be47d185ee1f42403c02f07b10dc61b889bd11aa1fbe06180b304fe109403b86e911de1bc23f1d1930372244c06987e3202e2444866804d10111f8e3f7814f23261fa43f1804d009e25e21b8c37121dd1fbe8c98913097e02b43f78f25202e2444866866921fe05543fa8807225d24460dc827f02ae03a43fa86e9225e4d9402789108fdf464c05687e90fde0064026804f26e225e40ab815521751f8e0dc87e2937b055c87849798fea05f486848d586e243ca3f7c7ef11a9245e14085db2486081a489d1c1235a01ac3f447e181a61f823f4c7e923251f8e0698808891b122424684912092415403487e292231fbc11d48efa5f64bbc47747e9a0a2089c3f4917c9217094c11d47e981a61fa2480c399062123e617d935c91df06e4972820305f60dd246ac0cf0fc1203606782530fc1202613f809d049a1eda403c2f7009e1f4404f812d04e220162b486c88ffb0e6420447f5819e09fc12787c88fe71a2c34283408fe31b743a647ef849a02723eec4a10621112622487dc8fd7132c32b47e9837209fc12787b68fcf09c404e47e5854a0dea3f1c2a501811f860dc87dd84fe1eda3ecc7370dd91f5e06d847901411f4e1cc83da8fa301340968123013a029401580db24ae07ea3e5d31f0de11f260db803904764be403747c1873e0e7434147bf8eae1d323dec27f049e06dc3dbd34704751eb6394873a8f571cf42c940ada32602b417d87ab235a464c05691d505f606e4140800f0e5a4cd411f834322b51eae8da9145233a1e8e1448343037208fc39d93670405025e04080968f37017c968416f80be05ba36fc0610dbd1e660c492c28a6714cc29a4797810a4eba3c9c28327911e4624a93168f1b1a14918416b831205aa3c5c18928291e260c493d88f070204a0c478180064882039c05b00e501be02d806e80eb016c03a407180b601c2101c05f0405))))) (q (q (q (ReplayFast.packedGroup 6 0x60605b818106fa3b4a78ec2bf04e93c462b585449e170d4478849238ad649ea0c0c181124600940a28f0b067e23a41ab894c9e1700940a28181067a233a4a9c34f1e39233e044808d14260b243168889069e09da0c0c1811e160d5446782c90d8e0e2a476c089011a022c83b81832189233e4918f0b12a623b41ad88ce92a70d5c1b589529387124c4e14f1d8112023478e4875939618b443a4f1782da272a787c85f0c5a22ea440ca030c5a2202785c18112463c2c787812f1e2d3c3e3638089011a3c3c4308f1d857e09da788c1eb04f13c2e05b83751da700940a2815d1e41235e75d8ed2830300940a68ed9124604bc7858f1d11ae0b640c083551e2906067908f11011202341a1909503024372790c0891d76022c8a64f1fa4be2042789cf1306093c76785892302da3c46044808b1e22433a78bc2d91e2b1a5418286b71e271b944014edf8d163b7a788c18320fd3c3e31688e49e1700943e44f098ade151276cc08f01163b46278855a9d6f1df4408492392463adc48e49239db2224c46482d1004a051409780b70112022c34a833906ea248c18287590e9e0bb40be8ed09db3009419981449da74324768c18320f13aee0be817f20cd248e47a892311913ade012833f0289248e1b08922839b07340e786829d6b021413f8a188da7017c0da86d29d53158c0964ea7810e12543b64e9f851a06649934e9b8d2e1b3a748c4af08190126024807c9017202c3fb430980ca0c22731d3370a890c26034853886030c0432e83089cab108488b4a0b8e3e1d02503c0e701da41824f8c6d70dd5277e02e92b2938b015c01849ab8b62263e3558682854309fc15682a127512606256840c87bf129c1ef413983124c0c09c4967853a0dd23e3c5930f8a1f1c3cf87fb0a0a13fc20a865b0d6525161b592ac91c3483436647718aca1b22237c5650a1504b62788556824f04b400c812684cf23844c7826708de277a393c3c50b9d099e3b88a070106020413387b90e3a1c9c0c2426784ce3a6c77e48e19356395413383c70a1621fe33e85ce909313ac3af47958d0a1b22237c771140e06a40d18945067a21221efc3a10811099e133810312ce282c0418087010223844ef83df08de263c2b089c51d821ee438e818487bf23844ef8e6310fe27c44b38771140e1a143ca898f07be26023cac8e113be398c43f89f10f2a1dc450386850a1619e436448e19d22259c7538e9f0f2a1dc450386850d92238433c850b131d3a9e2b2846f131d3a7e3ca89670d8e3a7c339850b131e23847484e9f8ee2498450347959d521e544c783cd1ca927c61a781a912891e56731887f04ce040c4b38771140e1a1423787951d7626064e286bd0d9123862378771140e1a141ef89c50d7a1e5436443df8106021c7538c4087ab0f5400e83de84cf099c4b388e1131e3a443ca846f0ee2281c3428081130222dc75a498192ce23844c78e910f2a11bc74f426792ce23844c78e9108de021c0428eb707660ebc4f889811da246b413384849da3259c470898f08de3a443ca8eb7076627c476983af13021dc4503868501023ad42398ed09da71dc45038685083e3f843644ed1810a46c4133c2670ba93ade4b388e1131e3a443ca846f0ee2281c3428fb50d913ad676c86c89d3f1dc45038685010e3f3c364490d81b6028245bc05108ea0e6c1eb47b5a4c219c42e847958106020448683511d3d11be3b88a0708de277c74d85670abe1ecc4c089c50f420ebc26f85030e4f045408788b7066e2122237c083010e02043938c41138a158c4c084b7075e11bc3ca87a10a0a06a408a810f128a22dc19888488e4f021c04087b50e4e3a9c4e28563130212dc1d7846e9d4f1ecc3d08771140e137c27e83ad076627c4750d2550b9d238647089ab8ad23aa2470ce95138a282c28684db09d23a9c4d587b30e721a642b987791026147c3688771140e3a84424813106562382750c771140e282c196833d1da2238274ac56109d614323b8c7711ca9152e2b9854a940313743cf84fc8ee33adc75a87f90f621dc44ef8e9b1d42260450086871da61b22500c083010e1af450089c5079a3a52769ceb50ff21d8c7694f0789d6144274bc35b0691280604180870cf21af42888e968ee3021c75a87f90f62020c75b87711e0e263c62089c50d7a1d8c3438ea11302158c500862d10fe24343644f079416020c04380811d4e3b044e285610a220eb41e383cd12ce260425b846e9e0b0f342884f0385921942780c3c71dff13a42874efd89a6167a77ac2d11dd70d84182439d8cfa17442e78057073a0f5a774c5651dc313a42864edf869a1b2276ec3cd0ba53b6e3b287510ae93b562b585569da724347484ed186c22512766c5ad0b9d3b2e35681410a693b1e1e385ce9d8716bc0184ec18ade151a753c083010e136c2758ea69d7b01ec21d4ebb8106021c6208eb989be49fc3d94eb78206020c0408eb50ff21c5c0c24eb5a50a282a758c5af0b5a00c2757c6870d912436041808506a22432755c4cd0c9d0b1e15c82c69d533a844c04ea78a922712751c4cd0b2d3a863158a009d3f1da445b871b1d3b04540c24e9b8106021c2af85651d2f271474acc41131d3a4e162838a9cab39544f84e9190fe398e3168a009cab18a45004cfd858a1952486c90d116e33e6169834a99df0a7c0e0824499871d94651c7fb0d6d) (ReplayFast.packedGroup 6 0x3e4c4ee45e580ce17948cc43ed87da04e47c189e500c623844ee860b20b5238605e8fa10b163e022f2cf8313ca17942f186b30fee23844f543ed9076018c7e383ed208e105482d43ed82723e0c4f2898b00c63f1c82c883b082201a40118015075a0f5c1f692471f6d0fb6231806308e2414403380632056416c1f685dd13b93f1e09c8f8313ca20ec20b841d13163ede7db86b89f8b107420b91e29f87477421191ec907704e47c189e500d247b441d860b13b93efe3fc874f24dd3ef68f4842523d93ede3fc879f0a093eb623c809e8c07180c7d68f989f37106c87a4f9980c6400a0dec1bd03761b724c6c6dd0fed1f1e4ec862913c104e62c7813900d2018c82581391f3610447c180bd0162019c031905720b240ac7cc84d9082a1774231904708e241441f68a050f8e3edc1e6898c9f3304e47cc4fb98b5617427dbc60b0c1a27ba7dac67d0ce214da7d8c06304553ebe00f801502491cc639888009f5306a44a44799810e1e624a1c28d25b104e67cd813912863e4c41d4fa18d523e2a7c9c411017a02c420b91e323f247ec26c846308e20fb48fa4943883a20ee05e806923d6162c3548f7e82733ebc7cd81391f42033421184111f0602f4058806900ca446c8ee91e902aa13642318479215200d403786eb0dee1e0c0d4883b10a2182c423483b803e005441d8885866604aa41dc24d00d2005401083cd023e07ec8bd883b0c160ce44a14139882e10748f18f830822107405e80b11f3647e426c8479216a031423891f50926021c23b8fdf00ce46648fd80652256221402c81551f520fa409c91db0d92162c7bf86ad1f253ea67d48a049f5f180c7d6c41d21f10fde3a782f087db0e4c24980bd0bae162c2c485150a7a0fb41fb460380d243b22ffc6030ce217fa7d5c5691dc13ea692986b89f4f060c0be907a9f4b055485e4f0589d215a47824f9f8d1e1b327cdcf9f084a3e6c7d0413985fe0a3409c4fa180d247b27cfcf9b1f3b018c034904a9ed706d47b54f9b883610647ccc06320b50fb61f6844c9f2f0d6c950435986b20d127c9c0bb117b0e141bd4885817a018c35e85890af520ee44288bd03ae27da235c83b0d7100460088feb02fe3ff2008c18302fa3fb2002c011000a11aa7c8c06900ca106c0aa911a8fd30b443f44f8580d2018c82e85e320953e0e7c18f8524c13dfe05e806900ca162c7bf85889f1b0d5418e4f8b80d201947c4c4e90a6d3e1605e86a50b153e0e19d8067232e01948948f8101760cfc0aa832b10420bfc1bd91d89f03018c82c4f7f89e214da7bec6bd017a02c493584d88f571eac4094f7b86c249ec7bcc3830eaa20527bbc74f05d93dd60e982a904553d5e4ae882f035a249244fc89f1ead3dce03480671ee316ac30047d98d3a1f649484f6f82224a4a005c28100153dae140879a8dbf1b7c1034f69836a0a3c1034f67808a035c03e4f65803a008c014802f240e143a7b0c4af08113d7e1cd84588f1f113c32187030f1d286602e819714311f8627983a90d0511562b184550fc13d6e7ad810d022a2aba7adca49021e2fda7abc835022a207244fc10f021a227a7a9c6910d653d462748f498d5a1a0a3eec4370fba10ea79dc6ad0a693cde32d865d1e6d3c76278855507be14ea78bc5ab0b9d3b66356853087770eec1e58030815300640544ed380a20292503c7a70a3d26be0879292924718b444448e5911218b450948c987264b82449c5671e391bb6376873309f921863198ed290bf07c42e8483b8ff21d3c2ba4771907e21c2117c33b124608bc41d89530ee2218240dc11110c91dc6197885f0672206c16c877090cb0bb4427c74510061ada41fc62b110520ee117895310c920ce0f78274904f0b4408682ec845f0cec491822f104e23220b8c6a902e1209e19c832f104e224c40fc2d10ee30434221c2ed0e8a200c904443f8d121dc2118c55f0d9108be0128339002e0cbc09181810112022c4768233045e3d440c1906f02a2213a117c339065e08bc0128017024623b41198231011e022c76c855b0ab222844d784db0ad6264c4728f3b109d08c60128017024623b41198f16845f009400b812311da08c4117823303023d240128017024623b4047808900fe022c7a888370aca15a40c1907d20de281c02e818902a220fc419881f034e044c21f88a1107510fe21f844325c13d46044808b20c2094412a90c7044643027a6c36b24253d2678b85630c66260a7a2c255049e42627a1c7f90e9e4e5a792d08104a245ba78ec08f0112133424148ed91da05fc4768089011a05f48324ed38c5a260a4d9c4df09fd2286047808b0ac23c9241bc8a1103e045441b48a1821e043445049998d4249a2491c91d11d23c740b689d11e8615844cc8ed305b2023c045811505da1d343a9920d0e664a4c4d984f1143e15741b589229e87247478e816d13a223a416c808f01163b642ac855b136615ac26d84eb13323cec42a8331118204541768f3f8ea61ccc9494f3b8d4204c4087851f24ba13fa79bc4ff1e670bb4796c7450f493ca6044808d04ed3c96275855a9e43022404682789e3b3c747908089004a005c046808b06720cbc42a81231182043483090c104aa4312790c089004a005c046808b0672088c1978855024623040869061218e09448624f1d911202240468f1d11120d3c044808d044609da769c32f1181)) (q (ReplayFast.packedGroup 6 0x3c965e6862917911e3e24b878e928b1a6c4a2429383220a4a791cf451e493a7e02f8e9e8277065c09d4f1b8d263e7278ccfc51f8523e63448f508a9713842a5479785121e5a3c9c0d30f251e46030879084873ba4121478386c249ea35dc0db013d181606287828a77020c35e80871e4e492c79180851e363bbc78c943f1e6219dc3378604891f008405d824b003e4adc97a806500c6119422080ed00d212f401186bd017a118425f84930d76019c24782810a7615ec2c68515031e00f406988f906f920fe319883e81d301340744fd39f96241a7e7c2290ca53f2e041808519f118162f1860504cd1b8e371920a9f7b020c04384db09d615244dd4fb78ce649827d6c0f1003200b41ed8fab07b11b7e33f86008147036c0514005800a1b7a7cec4dd0a413e6e2b2850c9d1b1a7434986991d193e66070859c827304e49234f938272416a7c8cbd9022a367209cc1391f793e160da828d040526f606b89bc9efb13ac2ab4ecf8d061f04753c5b30061263634792bb0d991fbe1cc87ee917b073412547e78952154c2c447c981e20c3c3e447e5837e08523ecc6f50e591bae028809c8dd3263435a46038ad2144223dc4df09f90e5e94c86cc84c3154c95a41f58312034c4ef4059a7521cfc75a400380b222f40fa8059083a105c8f1800302d62214122c18302fa41fa121c06500d214e405e8e950b1107d6031800300b2180c82d8415208e05ac0c18ff882d702c400a8fac80df06544a140598fca01a4032801f00b206240c3817521f901660018411017a02c4034801f03ea136402c816b048601bc2b192b51f4d090e03481831d9d05ae05e80b108221364034847b1f8201be0348063097a1b2202cc7e71f3a000c03480590846060c85540598fce000c034806700b2060c84440598fce104405e80b103ea13647ce800300d2060c03790a308e20162037c0bb00ce018c010824504860984115405982ae033401b806900ca016403786e90dd64bcc972818320e2429c84880e70f1605ac1438f7d26660bf475384e3072e1f623f3c0b1002a1f9c05880151f620b0c04e41f580063e740fa818300d242a20fac17d02ae01a4058801f002a027c23c84731f0a3e4495a91dd00d2018c25e8fc10162005404f847308f2159c04e810300ca018c911855502c6144c340889f106a0be41d981f510853e4603491549f0b02c400a809d02fa055c066803700d2019c0328059003e09a4138817522a644b489d914f226a43f41c893db01ce1bac7bec08503721b5a4d4c6ad0639221600f81748f03173c398c67d0a2110a63598731085114ee2b580bd00d201940318023003e19e433786bd08ca3eec95b853b0a361e044cf47fd85fe1e223cdc4950f3514063cf85008f3308cc902400b8f4a1d14178400380161044011801f002a000c2b3856507ae1ff409583330249000e3cc800b082202f405884d908ee000c3fec06900c6400c876841721d1000e00584110f3202f405884d90d861b1c7be87fd08f615a423b80030ad60c240328063003e00547d7812b066222144d4851b201e105c88b49a9934206a4497488580d242a40bf91548f33002c001856b00d2007c00a89a90b3a22f47ce91e908423e442c891dd107a1424442400b8fca002c00187991f0a104405e80b109b2019c032806300b2007c00a8f93083a3f1487c91c9233244ac2388479019e0a040cb91f5216a3a9c01a822b0dd20bdc037814f02453e4e20880bd01621364034806700ca016400f801521da46f488d918f1f86033c0cb828108e211e48f290a9010e12547538035261e1ba412d806f22f6053c919400b8f32000c7c98411017a02c426c806900ce019403180592072412c807902b0932065c82d84150bba411c238847920a23fe43c880c900153e4e0018f858ad616624d4c0691f323e6c876479980061f947c2856b0612104405e80b100d2019c03282230b32136432685ff0f3210748cc912b23fa146c2f189a88f3301a403380651f8611c48bd911b231e47bc8f2849d051e1e627c2c06900c61934825806700d217fc2b5830900ca018c807902b1f0a146c4d448bd8272180a3f2c60302723f2a301c06900c6491c82d4139883610748fc40038822180c09c8f930fca106c20b841d117a000c8fc841d1f6d3f2600f801506a2048a7dbc06700ca088c8bf9199225600e4066815500de1ba4972864d23fa178c7b448bd9f6e47842ca91de907706e43cd40039f261f94001841d0176019c032919922564724066815503121e2414092d905f622f48ed40038822105c001883b1f65000e00186c88fcb180c09c8f930fca01a420891e908423f248ee47e582723e4c7e7800300d2019c03285952236463c7e080cd02aa06248f686c91fa646f4140878925b20bec8e983850fca19427e9c069044645ec01c806900ce463c03786e925ca19348f785db1ed13f4614393329f9f01a48f54fcb80d23ef27c9c1390c0601a40318f932096018c20890570826411c7e4cfb70b3d202e40593929f6f008c00a85090ace0f5a7c9c6031f263eda7d8c0671f613ede0318fb71ff2018c2248fc782fe40627dbc0b1002a027a7d0c33902451aee03186bb09653e4e266813891c31a54427d34b24dd20ee01180150d121a1c1ed46bb817a018c0118fbb0bcb1aec25f43ed909e15d209cc83b02720fb420d841d0bca) (q (ReplayFast.packedGroup 6 0x2be657c862d18394b169628e84a737196c2a2421f8ade087a9ccc78324ea488a9cac56f0ae22ae29c7c3b308f54e2e29a8537095a1622799c1111e654e1e11285d0a70702d42c55211a4221ada91dc3e923d903ee07d81488f8b1f14407923aa70313cc341537f8c5a38729becaed0c5a2f7291dc6990ae248ea92fc11124bd4dee1d685d4a6eb12a422d536d875e493a9b5c40108714da61058600a6cb4d94319862b16254d96636935f8c5a2c22929d2530d6d47f68fe86330c562daa8fecdd70c5a2d428e1d1fd238526a60a089a8a677012c115498f8d0e16ac4c74f0989be3c2298bd33b262d4d5e0f985d4970b2e14733482f800620ba9aac68f0d2a1a446534591a3ae16448ec53538d2a1a4c62453519582111c54e50f3a1e612129a4c39b08b54d1e3478864a4434884315862d16c148865cf86331c15478691091e0a68b15c43d58f9ea6871aac10785ab0bf93de67bc86cea67b15cc7cf533b8c5a18ac5ab53398c0217f499bc4af080d4cce85d83611ef14cb62b8898ca6570f1c78b4435a6f210d2994c10d05e14c961cd845ea6471a3c34a8caaa207440c1785321993a18bc636531f9c8618c45bb531b8ff21d3c98d8631263b2c4c4138a36a63732744138ad8a63335043198b3aa62f37dc3198b8aa62b0f342e753138c622cea719c56f1c654c461b08a14a61b1aac2d98682a61318b45805307896e164a982c5731c754c0e2b084eb0a163a541cd805507b14bfe081926ea5fb16bc0f285d0a5f313ac2b0850aa1031adc0e99080a5ef16bc0f385d0a5eb1aa434142d785ae1b62979cbe9012a2be2978c1031d294bbe3158c689d9f1aac76752ed80ae014c28846e18dc21ad2974d06708bd4b9e31a922ca5cb494c9c947e986c21fa291dc6cd2476164a971c2c30e0d4b7602b83daa5b318dc34b86cca5af0b443f6929a970b18b45c252d58222422a968d16d1d1d4b263188b9ea58b18b45cb51ad8d6246b28a5d29d22954b0e79985048f0f1c043c352c18ae21b3295dc3e90c164aea95fc2230cad4aee95d86b6a57b074c1d68fd6a5771ffc39585e6a4cf18a493352b785a21a7c36e50658b4e18dc83252b39aa24ac63168b309d8717542e883d11d8547be95891ef0c623892958cb67255b18a45b5529da766195a83dc64f277e195a39bc73d0e6e1ccc34c84dd0ae241ea94cce8f0c5a2e8294bc1d30ba1426634d836124de42643a786350eea4a5694b8650a50f2c043168c28a5032bac3168bcc9db313c476c51b18b561aac8d8527f87be3b6293cc0e703e949c60eb913ba2764822934c2d1259e1ada933c62d166d497e7998f6ea4bb45b4921d24315fa18c460e4033859600ca92bc6a9080214c2923c4cb0c9d490e314862d15f14906578862d17f148ee25a92378c6a193a919c4b50c6a1952918c04f014948b61548652a44b075c911c2d105d5463e833918ea44318ac3168b5ea4333ee42ff82170ca5480e0e98fb8a3fb18b43158aeea3eb134c32751f18e52076a8f7c6290c5a2d9a6ffd1c51bfe18c43178b5c9bff2e4c3198dfea3c32e743198e08a38b18ac314862d16b1470e57e863317d546fe027809ea3070b448c151bd8c5634d28ddc62b0c52374a8dac2a904e53d4e3038f52a363083c30051ad822a422c8ce51a98c5618a46f951a7a2b23a0a8afd15f1af5467631586291c01464e31586291a79463e22d849f21452f8e3158be2a30b045479b910aa307074c175517d937a09ea8bdc165025945e6833845aa2ef127c22d517397d218ac60e516fa50e140a8b6c115211545a63178dd6a2bf18bc6a051598c5e3822845cf372115454e35485fa97572eac61451518742129c22d514f8c5618a45f4514b8956192a8a2c29b0ba944f63148e70a2770b4496748fb9d3a23ea89bc2c50cad44be1d485cea25b15d417682d1187144860d4911783422b32886c2bf04560ce403e504f869e413a885d0810d6d440e94e86b8a1cb15a487250ff823200c2879c4610986121a877c5731c7938ce2b88e3299471a3c65150e5879a142a86fc00312dd2496001892492d7000c4b550db82da0b6a86bc2d105dd43462798030a19304449ca50c78c523982862c6291cbd4306161827aa1771a6c1b086cea1671a5435a4f93899a3e4a374c5a70d221ba2751c5671d4542b61ad939324c62352853d267188142962ba929d2725419e1d4839b0b9d073e0e79066a14712ac327509f85a21fc4937509b8cfa19c4298509986c249bc93a86cea1270f1478b5091834e071a5d5c3611755422e35b8f318ff21d3c3cf8f30a11316ac35185faa10708a413d508187ee1fe283dc4fd0a3a104c2c9507989ea1a0a7c9c2c30ca504e609c8f92a0ef18a4627504589ba4112839c6291a9941c63148d6ea0df130c2558654a0431374810506b99f2072c9cb506783821742832c3e90bcd41862d386370c4d41761ad8d12a0ab0ecc927504f857e09ea822c115204140ae2688656a0431a4c9584fbf9f7e482280bc1f70ba53ff63478cc29fef0b0c3f54fed8c1639b27f5c5dd13193fa60f785d29fcf0d6c9ad4fe58006226a7f1c1ef0ba93f860f785d09fb7068c5404fd9822a3f5e005850492af000c4ab4fd59a9a3f163148d509f8718a46d64f9d80f6058a7a8c2c30cad386e70d86291c393d16608862918293cc694384fe9e4f000c4b5862912c1) (ReplayFast.packedGroup 6 0x22a40f882f704864fd243bc1d306ba2684184856b273227aa3e3c32f1152074c19e913b13c91b8616188770006257403480630872132c319897486d30d744d086a91ee61f1a1aec35d06d222a418f94a086d31f1c37089dd06ba0cf44f2806900ce16ac2ff945d0c6a23644f582d106d20bfc908436986d224e485d93ff24a11b8619e89e50dc22364a4c94a311520b44001895d269a2764a4986e913c14d3619e89e50d26526437088d9294622a4168806700c64d340e981d704560b0c43b54a386ba1b84a50c8d902620ccc41e549986ba1b8446c8131107a526419988a8a9331b8446c833d13ca182c4ae860713b2524c28a869305a21adc3fc87f70f3e52642d086dca9271374270898b292626e2370c35d067a2794349851500ce01940318329064a0c7c001883d127222a44ae920b0ff2200c3cf87550dc2181c4ec94990cfe19c418e835507060aa40a8908104551b8619e89e5065220f490587f90f3e1d3c1928939063e22a4001895d06ba1a4c28a806700ca018c370815106aa440c17681d3059e08ac18e82c30ce221dca4c81d713b11b8603380630dc20aa40a8822b03a6440a884c2d30db90da61ae8339064a20f409888d886bb01a4032911b29420ccc454832911b20b4419c8939067a053c88489e50d260194031900f24d23c540da803906ba0da489554a1907a528419781a11271528641e949f80c601947d28015003e048a884c06500ce4422a4ec5610d9127c64f88072867b0cf494688d8867b0cf47c1856b06122684098833f10790cf605d8065293a20f494688d913d60cf449c837b06c2444aa4ed49d066a22a2a4ed28d067624e446c82d10176019403189eb06f61a6c1b08ef520121d640ab8f76a9370b1432854999342173c1d683c7249e262a500ca010ff1525e034806700ca1aaca4ad45d0cfe0c72a49c3c725f152460a8949082e715a40b954598abe5162a48c189285d523e2b2859e9e673dbc1698f32a91b011c03e548b8b9e4bf41dd5489822a15d2a43c3510d91521602a83d6a9071a4c94d548182063e6aa3fc2d328fb0434432485f8b56217aa3dc56f24f5250e80c914d2272250c88054798112023c242541d8116023c2ad4f199e32411ca0e905aa8ef050c29b94250a6951d68fd91eb083a4162a39c21906390b86a0982e0862b0c5434154719ca239e42b68e68a2a71014323915285770aec3248652a8df19cc33a8100a8db0f449ab546b8d56083c99c40a181ae0282a34c5ad0782173aa33c23311a951962ea85d10b5a0f5aa31c3d326ad515e8cd9456a8c318b44b5544da89e5132529c35b14a5517e35681410a6d20267dc85ab041e51740f98808a8bb1aac300545b9dde4e042fe41cf839e092a9c0c649049532b66568d8a9dcb3b9412580b3017e0a7c26c86529d1b1ab49c04e4d9d1a393215cc27904f60ae412554598afe04b2a2bcb3b26ef18ac59744b3a6ee12caa2ac24f0705514e2bf8598a8a30f042768510a89f18cc3168cdea89b2c9c3158b1ca897093c46a519b8c6618b46a0516ba82e194a791cf232336423c12d916aa863023ca1854418d7a5102a24c2a7018151161b0835b1605510e1ad8346a883504c7a4543d8946162a7a4c4f11e91091e1238558a877505c3285439a82e5052a1ac0570b9d50ce07c8144a8630e6c0184fa5a85a3e94801542f81ce04daa16c15102ae403aa15cfbb007950a6152864aa84f0e048a35425895a102258fc571163d1e2682d91c922561e248cc54238d363bd2656cd1f06ae32b2a10c2dd1e91507e8c591b720821e2488951c7a3b20e048e3541d882a412aa0cd3750ab51efe91187bf1de949e6043849724f1505632b94150ca13c4e3478f132509504635594130d0530fe61f9410985b0d6c616507981660de2170c6ad20f10b7e16f82e10061504e17194128faf01443eb5417816602d43254b7b971e2e1c2b68b7aa82b129426c541385ca00c2939d273007948463479210a36746cc8ed834322c50e5e3478396a82333041b58c5480ef034403b540f93d6274c2b689b4a81b0eeca05c6ad09ea0b94341540989c215cc948540799da4e5c5fe4c3386b60d84619540586b60d12539c35714e54e569ca8ac50ae62aeaa01cacb0ada2b0a61fc36106b630faa00cd6b0ade35d29ffc75b10214ff607a80f70d054fee16982d1186d240e481857111f94fe67a193929c9b1a4472653f78c562a6a9fac0150046018c03483dd086d4fce2568438a7e31aa42fe53ef87f210e29f6c1450a6d4fae6298a85026235729f4c00310cd4f961cc840a9f1b1a647c653e389a610e292cc57324b14f8635585fca7bb0d841c1525989c249629ecc81121754f5605a858ca7a715ac2cd44c1899e130406046e78ad61b9a9e8c62f17c94f3e3068bbca79b1aa43418ea78b623a9a0b9c3c302e54da62d993689f1b1e9c90684e10ae6147c368812f1f194f2e2b98b70a7930ef428853c78f3e1f129e2c4cb2551328e50a8ca31021281e50387f68fe3075c16887f0a78718a496453c185a21a6c3be53bf8c5a35ea9decb670c5a38929ddcb950c5a3a0a9dcc07b086d2e7631886291739016613f8058a5af1a5496b53b78596135432952ad8c624ab29d9c7a70fed4ec67968502a75f1efc17646ff83661bfc2bc4e638d3213842b98e630da11fc635087f124454e9e168811105d9)))) (q (q (ReplayFast.packedGroup 6 0x34445283f901622d7c46c8b5b0c0e2d6497e886d10e2122c5a8946321fd122e0588b5f11b22d6c3038b5911462bbc24585d503a64612245c0d101622d7c46c8b5b0c0e2d6408192fd10da21c41d683bb09ea04fc29a856b16ba14143ce920d10f62d82068c8a507fa02c45af88d916b61a443038b5911462bbc51588e716a204444758127085a486c80190f501a24afc86940d181a2104401c807322f21bcc878870b091612ea475c8a315de28ac4738b51022202c45af90810ba9239e4518aef01622d7c27483c70baa143c0e98103221522960588b5f11b22d6c3038b5925fa228c4368871114a28ac4738b5109d20f1ca3185372492143a452c07b086e0eec27a88a491cf228c57781110162422c5af48d9880223646ff407989aa01e421c48dd80ae07ea46cc0b116be228c57785ab1f7218040e9820f22762c22058c0b108a62d4a058c8a315de02c45a8833f065628ac58481110d4223645b040b191462bbc0588b5724c219cc34686a716c23e6c584810311b30b4419f833b14562cbc09893af1de902c64518aef16c24a3458482d1067e0cec5158b2f02620d8405848a391460cd45af48a3863e2c244518b5b0c0e182c5ac8b3f243e0eb41e38b5124121fe43cf8505021e0ccc51548d3821e1412461c07b26d5229609f85369147217c6ff488f8b62100c300488d89a610ea43dc6910c6e1b3243bc67d0aae156c1d4937490973adc368483d8d0219d429a482583a62072410c63519f920761648fb90cae19442ea84a50c96505c151822b0672012c218807c8f7f13d429b4785869e3a4a36dca012509188e34d87be89371a6c78f927a889b46748d343f58726124c0308087031e1c149da81d1266a11340b693a880270e44021801287e3016ca0d432789260e4c1f8420981f209820dec0db093e11cc04f801d08b106562b08f7c826b3cfc2ba40e786aa525a058c6991e3e285200ac015017a162c19e806900ce019405883270d1e4a143fb920d07ea15c450a8f8123d6465c89490f7110a0a3428c887701ce06540a98135037a08221fac3270162005405e858b11460fd44128e95131221ec84543f5800601a4033806500c647ac8cb912920b243dc1cb92ab10ee126c1fa80e7032a054c3c29239026d0c9e0588015017a162c0328063064e26c419f8fa510710c9e19e806500c615c47c18f81225243dc0a9816310a102c600a806500c6058c03280631f4a215a00ac01f002a02c44618123136a040c19e833f14361a4c43282d111d60c9c0d4894e8163007c00a812b016220947c18623114626c4347810307da23f2311c0b1104a3e0c05e858b103a1b6c4e680bd0b163e047c180650c4621440aa91288c47138419e86991f06040c41088e705a249bc3a6920d0f5e1b7436692010c46283a410cf83067a0c9c7d446db903a1a64081806900ce019400f801523d6465c8948519107a048c95a814f22c21b6c38792d325563e14885481d914a007c95a916102da223a058c0bd0b1602c22aec55d063904a61699346816313ac0944023804602c419e81a9067a25247c186a5125e15c44a747c78ad60c22370c357113902c60588329067a06a437045e9840217a2370c0b100461a340328063112a232c16892a310c902c61ae833d004606a441440238d1a02c4370881d111a008c19c87c7136a274c42b84e124161fe43fb874f0f4e147c0a88575123d1f1e19c888d067a1b840d187c70d56211c1cb863710951f1e3e38820910b019c032919705fe44a22aec3552555008e44280bd0162162c33980230aae15742b1845a916b045493748af85a251f244ec2d3068d223640e86e10162209444689b512060b4c346889c915305d42ab489d90f62192446c33d0ae21b840588825103a482c3fc874f123e15d408181151d2a266a43dc11502063a544c4481d8dc20cf405888a3017a01a4032858b118615c443d911d113a207409883251119227603380692322019488e92ab05fe0c9c446487b867a02c445188c30ae202f42c586e100ce465c034806710ee22d42ff8635072d21de2f18fea907b4aac17f8a07241501c69b18070904b0cf4a0785710ade267a370c33b067221441aec1a3067904a62b088850aad02c609480b10d4a02f486f890b061226142c492f9078e18bc4fb40b182521aa405e800301622594485830912fe162497c83c70c5e27ba058c67302520d7437080b1048715a428540b182520d740018243017a02c441246e18006090c33380bd01621b84412c4d912aa18cc89b88668dc3000c24783cd0ad22584318923f10cd090e35680bd12160c24121858902064be41e386e105a220944bd929f1ea520962b08667091e18bc319923f10f51b86469862f11b90d7605e83090b124be47f2890b078e227431788ae82530194031801f002a0d74370812910391b860328063003e0054095816286bb0d7437083090ad61ab419c882110ae1f1e955836b10491b860328063003e00540a7812982523e921aec6a5132a1b8435286ad0d52281408a835c8dc3007c00a812a86d30454282435d91ce286c05d806900ce24641be857506d61d3486a90e3241a178c74d433d8dc223641ae89a10d5a0cf44f2836913ba1a4403480650a6e3e2c278898b13720ca418f883d219222a2370c35d134201a403380630006257421c86e1099608ac3e3893910ee) (q (ReplayFast.packedGroup 6 0x124c1c9818f01da0fd404992e0941b1bf405c80b7141a280e32586508bb302dc05c864b004e08542ec8b5c91c7238c2ec8a0296b30234045903316c240522ecc5dd0bb128362d586a30c0208647dc490f84563ee410a48e7921e239a491c089011a3c8a487c2270f69239e50989231067022404688328dfb1bf46c24735816e1cd237ec6fd13f51cd611783748dbf19d436f46fd867e0cd41108017015e01f4208802502461bf441b92610ce6143c5ac84311f9d1bf600b80250246022404588ed0dfa1d242ee8fd10c26189638987348bb302dc05c864b016e009c10a808f20520234312902d0bb2280a471c181016e009c10a80b9011a192c4738e930c4a17744718a0d06d6243a312d0250c4a40b2749d0310c4a410a473c0b7004e0854047903f201a40a447382ff11c53616044808b1f8e3fe25e9cff1203a096c8174b61868640f24fdca130c5227ea5aed04d0bb6409a5acc0b9016e19143254b57811a40cc0479049209a1894509908914052d5626586c7078a121c2ea829b0fd52d46017802d05cd2c7610782c304560ca47b382750cae194406f9381003601f2398c569079a1cc476e4b09805a13dc0ba8b6e94370f4c80b4a0f84f2036404f4a078b5e079c76e4a0586a207ac13946f98df21812500c08b018106ee0da81bb05d527de34a934b2445276621b843913b227be23c8b2093d7168c95b49e58d0e1a143458115183d2786546810d17a51f4e34386890fa52776324865093b3036c06b8438939b4e54a018ad493731aac18e454f86ae48141c1822d23690e9e1d3854f08c1201e00d8806936b033c9ed49b182063b82170c2e100612686115807b0681267e02d805d00c2402a1a6c34d27b5266e274945e932b1a2435e949c931715bc7cf40a18d8e09da022c04501410a4e027890c83570d0c24b8625052632fc0d58a70931350ac1cd803c87cf13a4770850b00aa0f9a4c2c4e91d9525fe774856512f70154285434586d60b641a249758e8e0ac24aec0f301ee155a49cc6a926d2223c018491f9b0a32f41b58c509233031403940d583160354382429f853e092a250c4a108191b362b7920d0f5e4e6c36649138ad2144a475c6630a41239e473918d0bb24652473c5dd0bb6479a3a4c74920d11bf637e9062914741b40bf90ce8e9305fc86546fd82fe430a267c6fd0e91129e0158122826f03b409b444188e2239a1f2c4a91ebd06ce2b2859880e301c41c281b2869b4f7c15641b38aca1a24253817f08821b22038c5650b32060c0bf856500e223ac286407188921a242b2948f00e21044253817f0882128c14c838b069a01541f3834f06fe163c1f284cf078223f448c88a30ba206cc2d5921a914700ac45193fd0432244a48cc34d1f41244e91e901521fa450c8a487fd226906ce07280f10365133e02a841107b200b47d043e58a0e01543448565291e01c4253817f08820a641c5834f069a000c1bf83bd099e0f947d049038392250a47ed019083a458a1f2c4110b1e00ac01280e501e203d41f281b3a20206cc0aa901887cb128c91e921b0d0617b42f88249289106ce0638081220201740c481b10e421bf49b09301026e23f41f2914d228e0a0c0d948fd92264052220d2cd088100162ee80048fdf10ac3f743e781e20f9a038c565094e05fc47e844908823b7c1bf858f120611240bf837f02ba01c2481c05502fe048c0788071818e406488080350312055403881b091fb3e6c0c1817f0aca1664475c177219d239e24f9348911b006444648d985b20d1a452d2fb0f25228e2e688dc854306dc12782a0911b00b41ec487b81ba195a437c02f005a0b9c3e044a78aca0ce411e859e81f303e40a34047808e4922188c4a707420c42435c1a9034629ea385c70b1aee068c544470b8352068456a4491893a12442c946d780ba017c18342bf869e0afc13945bba6021b64271942e891703c40a440d182223dda058c0b116be03445a9869311462bbc2458b3f0c1a182c5ac8b5b1e2e16ac7dc81d324d22c24a3594691011122e3858a2b0916068459744e5819e1f2c03944bb821a442a245c8a315de02c45af84bb01a22d4c2728b590baa074c90587f90e9e122a272c70b145613941928b0889cb02c45af860711462bbc43d81d903aa16ec0688b530262228c57782d101622d7c349886f10d6482c78a87f70eae0c1c14682070e5a4b5c27184e50dad21ee4518aef016244ec5af470b8e160ce4597487185461f92385c0d116a602c45af84bb00f622345ab920b06522c243fb920d26222d8225dc0b116be12ec5ad860716b20f1c5a883ad01a22d4c371c6e3249d12ee4518aef097602c45af870b16120f1c5ac85c522751c2e25d83b9079221b443886ab041e504c3858b5516c203445a980b116be3e343fb920a8e170ee41e4887110da504c35586890d7a13ac2b08ecf0d0621dc0798e9489770eb425d8b508197015c06581fa897703445a980b116be1b6c5b0448ba72e2c72068c0b116be03443548b5b0c0e2d6433885d103a61ab4584868d114649a457740d181a2228c57780b116be2cfc3068b590c162d6c5b0868f1f72074c78b85ab24d2442c5848103021a083c4048e951dd228aca2e84e91d9610142c440d181622d7c436887111b22d6c3038b5925fa22941fc80d100f6122c38584bb07751c2e03d9357006212ee09f81628917) (ReplayFast.packedGroup 6 0x2d861a7899496bf11247684b5d809a027a5acc389081507a627c84f703d12d5e6198c4896330ea422f47958ad21e52582c1ed21810eeea4592fd1d620eec9ab4af1a44649d485d4603879e180a539c62d1c6d294e20089d3841e17fa416ce610c5239a22d8c5b1080617ea346c6930d221a54347865d0d1a274c71c8c8f1cca275c5298c0f1cd229cc7dc8f1703a6015c107894d03ca223c5c380312826050c17594730e9a0d544168d0294e71a3c8634a6188023dc2529c6950d1e0c7c6474a2d8736118250fc02d003a048a509c10f021a2fca506c4c92451282e2098421209506fe03381be90770a1c41d4a0989d24392502c115254a14124ffc6bd0ac627d6345948693e30f0c48949e9878e21fc28749d18ce23b1a4e5cddd0c5e38ea4e3c62f19b127163178d04938749d493d49c1a3320bfc89549938c5234224c3ced52555260e119834492e74a141b0880324221d5431a922d070525b63178c6692b70b440689482929b07bc7dc48c181e64ad241fc83f11820d841b58a62921b11cc486801d22ed06fe0df87868bf3118422d85630aad17c62f885f90d05248e00e807c8edb062c141876c923f021414493268f0f1f044e2400d801a080a1f9c78707e524762ee82068f0f1e1c3084919851608ec5058642874f12a41d3483b810a20ea20dcedb1139104e20990470836477a209c413082e415a484c62f17dd23b63178a2a91d30b0c50248e7a0ba35f2472c91f1a320d5c65348e3994235fc1ab8d1491af235c627836b1975235e1b0835b1871233e48f836106b630ea464c8c9160a2c641b58b3c9193511458b83571655230641f8a73151120fe41f8a60916730fc65648a9a4123282451cc4d06d632e2444cd53022a2f3a441c62f16bd2206440810d021e2bc2440ca2d022a288243ed239002521d64c9811511750f7602b83dc90e74dd4454845e82570134095486980aa04aa42dc0b704f1215602887d28a9b15340bc483f94a62952419c35b06c230da123c589048e03023d1c0fd02e91bf606f948c86eb0d84616409399ee32241ab8d60811f13749e384fc8053023c42a802901260dd438986fd0c1622047dc81d303e23c3c3d1918510e51e8e316918513251bf6434862d12d9176627492f48127023c04985d910660dd22ecc08f01261762047c08f0dfa18a431888828dfb00a4047860d0dfa18a44b646fd811e3d44265862f0c52260a047c08f011202343d188b3107e250437e82c304ea074c484816d1fce27fa41fc9530df91e8e39a86fd90fa18b44fa44698f46058a047c08f0e6a0dd4014883f08d22704306895b09963d4443a4469907e023c014809312b6182c42f89c6811f005c01284690256228404786fc907f158c4498246811f00a4047871302e62704306895a88d311a441f89ca88d311a441f88ba90ab0b0c4194469914223b423488550c42264a42ad16d005120fe476862108d1208e26f810f09fd205e904926324091cd6044808d1e15024e2658092848b09144514469811e022404584690e6a060c83e4749804a005c0914735811e0224045846921991c4e2b483cd28f11bf64b9862b13951bce1e3823e816f005c01380b68bb30b0c1bac861107e02c2062c42f0cad02de16181fa8127023c04483c5090100a60148a13016e024c12385630189091e35e80b9011e022c1234093942627a450f80b913a216242b7808f0116024c48e816d0c424572049c08d011645040b6891c8053024c05c80290f1902de04980b900521e3444980b682d30b0c32840c58c56261a05bc9870c56284a049c6f3063e1bcc04983351239024e379822f01260cd44a64093818a02dc01382150de60604049808b06fe0dd437e833511d20d5c3a4833310aa1c4c2ec81688e271bcc04482f71d751bf637980c5066a2822062c6f3066a175c37980930112023448e831f11d21bf42ff8713045e222439a894d06ae284c119908f006a0314047808d2346270c8d04713811202340f5821d04e91bf6379831f0112023478588e9123a08bc444894d0c6a284c50f8233068a4b7c85d46f381261bf447280930dfa1bcc4a9894c8de7205c04986fd0652068442a4615806a185448c87130de5205e04986fd102e024c37e8823118223a44a680b70112009400b808d123a0dd41ab885b04ea074c9ad816d13a222840958eba90b70d5c46088891246074c9118a130e9a08cc9ac9204905b4d64a33482381261bf44674749a292177489946fd867e005c01281230e921bf494681448dfb01aca1686fc8e93005c01281230112022c45146fd816e0224045885b251a0cec411837b105a0d8446b45d98bba0554888416980b6023c044807f011a022c8c09133210e4624883918722ce06dc062803501da10741c989f082cf124c46440c982ce05a4970409381264a3437e88e310661764049808d1426282444480c9123a08cc3a486570652089c11e85d481931bf447188331112088410c80c891c7024c9468817858623922ecc09323621bf2049c6fd012617641118fb88e9340cc2ee90248bb31cd437e8093045202e405b864b0bb2238c5ab43f59f4e1d22049c73501250326044808d17a603247f7824f1fe503261288255203d024e37e808f011201fc046808b045e239c506881711d2284c4a68181123a2d641ab901320623fd481f9037201208d411982370192))) (q (ReplayFast.packedGroup 6 0x1d349ac86e102ca06a4a2c8dfa85830d3c1a8887301c61b1c1608c451a6a2efc65882d1022a0dac176874d241a4d6493d93890ad645ea160c8730d8e0b045af81a918cf514c6334b5f8c520d4416d8515049a11d445c85338ad61e0c408875b015911d61b0869b0e9a1d3c90687750d9e0e0c31a9372858306a4a298df2848322d467440ad85a2508c7bd925105da524406982810159038e22980e31f560b02071c2c109e21b1c5af80e306523f2422a845712160d4436286c1204a37e46148f2307be03d420782b70ca1038e16084550d8e115c48584f1283a0d441a783411dc23e2c285902507ce2d7c0b0802103c611d42388533056e038c13a82410181257604d812285831b1c8198e9516be040c812823f0772114c1608873069e257481f8cdb208718a466f503f90e640fc1a790431a7a41260d48df2a08715d43a2880310e613c43148f5326ea495c702503f86a22fa481bc62905b540ce16086c7260613c45af9015111a144280fc6a507ce14da6fcce9509e21ab44cd853701e230a24aecd43035237e2160c6c706a23f8c1e082c125ee3e2a160c6c71fc60f341e083511d2a30a45af937512b90ade15b82c1048d3e2e278941d1dc240947728f5780463e2a439d01f10e6118c74a94690d8e1bcc5af93751e45307660e8d7303422b42796c0031ead3c8e2788f2302590c2e18583768f5b09fc3d64873a03e3f8c796846309e21b1c9269015073621ca796d01f08c64bdc0f785d507963d4416186bb053e1942177cf2d05dd40c61ad92aaa05f04546a648e3a2da38a246bc8d711c540b60118f7ea03f407c317862b06a2114c16d8e8322da3892813c6c50d8214dc34184090bdb17b432848b989e21b1c09688b90aa9407e36384f10a16409c2c2901ea04f1b1c278812d0aa248747a8502588925162810c35b1139407e23184f10d8e142c74a934916bd40765db8ce922da344a80bc67f0cea19ec34081cd28b540560ba855aa02713842b9851ca01b0dac50a500b8d2613842b686b327661472804d0c51ccd322634a868f19113fd63148dba9fe71a4c3478e389dcb046408e803096131a6496045d98d12176222bc45716112d663358b588b631aa42d8415b8ad24f22023c15b008d223e354888e9c9b1ac4726497f89d225fa4f7c0db13dd07060e08ee49fe31a6492c4fef8d1650827a4c6bd1e9139363478e4c9fd70b8c9864fd187320e8c2884da79b4e36dc2b88db086e310ac1b84f2b80a64a0a614c123024e015497c4137831e04da37dc1610df900369809367001a1bea613c5532469282e262864707fe4862209c413141647725acc6710cfe19dc5ac4c2387324baa60ec1a303522a1260acad9181718c451b4c03823e3b820a6c35702992f367db875e949b1d6c18142db949a2f3416d81a918292fe61aa8784949b0ce452682db03463052480c43b120210e25f5c11d0792143a5eec3c51d79053616c8998828f051c196814c97730ee42854bab878a3f8a460c4010d5213a4298480986ae16560be88d885b7165416d833f14990b6e0d08bcd05b60cec61345958b2a309a36dc8091e2d165636d85950b3122e62a891510a711b6e45c8bdd0aca159c2af8bf917d6302c1d7847b0e6620049428c2885b70b6c36385650ace157c5fc8beb0c5e307497491c3058a1b6a16dc2db0b2a23047518bea9183118c8e1862f247e1a1c60e48bb821e408245cc4d30b2a167236dcc290b2a22e49c987f90f3e1b6c5f58567099a11fc90b83ad0aaa11ec60546db8db6493c23d8c030cd2302a36dc6db098e195a45cc8b911761c1c32b865117ba135c263860b0182192461142db8d7a0b6c5dc816d18151b6e1d683af076a2f7460e84d31e2e41ea2cacfd1099a2fac2ca8bf909a62f741d78bab184e2304605857f18521b6c60148c191763f4426388b911820b1c2668beb09a62f742ca8bf9075e2eac613856b08f61e749068c2927ce3e7a460cfd1099a470a2cacfd1098e1654460858d25f23a54275844115fb11242ad48c18d1215fc7748c291756309c7e884cd17d6302c26385950ad622e445d88c10c662bf41638bb902da3cac8a38cb9247e0e045e64fd18c9e167c2588567117222ec32b82c723853f1e1e68f169757114c5d54fa9875a3c5a7d3c5a30c12179a5d5c64518063f1c5ee89811f4e30743da8fa9098e2eac111865097574984353864518460fa4a14833b179a2eac8e94fc789a63ea632784b120f53e9e3178beb1f43159c266859e9417282c8f44f858d5214da7c0c62926253df608a8d54853f0a7c13a4f7381d227d27afc08526dd3d0e194831f024d3cfe275857f28b219a41cd8f238aa214ca78fc53701e24fb2183c131060d3c2e16982ee9deb18a45a547c982fa26ca0a2c4e91dc2142c02a83d9005a0e7c1cd83990a6e05749b881450f9200f447c4ed586d62ca2767c2d90fd93aee2df87ec9d6f203c3a787630aea05f4a214e939e864a1271bc35b142936160aa8ff89a33287c2da925b0036048a67bc3c50ba932e69508cad901e1d8c3d892a6945b12a45164c3fa1ce438485e90030ffa436261dc389080d049600d802b024921ee43d807c986b121c2b1846109010d0e1ab836b1a650a86069838106860a82193c41705670acc1934167810e059a3cbc1b9186a1e5a07bc0f721a130b62e785ad21e52f4e317862b1d09) (q (ReplayFast.packedGroup 6 0xa49e640c9a03214548aa88fd0565016604c851506a21b1c126805912fe3ba422b812301ca03c407980c92202167c0fc823d13de456c80c840920fd03261a78351013201647748fc9019103d60c8818f22250326774897f024603d407880e5004a115c27485150d8e1b1436085990b3e07e411e89ef019214ac90d93fd081e16ac61184c104fa020c0bf818720ea42bc85b8ff91b0a125c06689de81933ba44bf812301e213a480f8f890d5a0d0202cc09906a21b1c1268127056e160c0bc81ab00ca14b408290cf21da020c030859f048a06f4134827104de27bc0c390f121ba434c87090e909260e4c13f81b70086034c0648058820b05e41a881e1052e05b48aa806106a2078414b816d106e05e4093834f0d8e167c12281bd04d209c413780db018209f48ad9147227e44c40698041036e04240cd810502cd042603082c1147e290c0ce810902cd0b060308115020e29e40ce8166852f284c5568115148906ae04c817906a2049c28a834f0d8e06ac1bb8379052e0bec13e82a50b3e09140de857f219e42f487090fb21e2020c0c380ed01a6125c9ae41ab856e160c36381ab0b3d078623982c1147906ae04c817906a2049c28a834f048a02240de826904e209bc06d8527018209f40f082a30afe433c87390bd21f6434c87890dd00ba06dc0d5457f82fa44048ad914722ca054493c41e18afe05f4880914d227e078489c457fa19e439c150d0d321ba0a848704527824e018c033889f187d11ce086810f1761115e274846e88131e2c38486f708da1812039c41100e50fe6346886487430684528432ba54a26ca15bc6c70b310986130810f021a2fea130cab5022a293a106c1c9135102b61ab88d8813331542bf835104c20adc04c8585015a1ab427886c7283a40b429b82c707f2195c32884d50f6e091c22d820d0ab61e8c18e4261856e315405684f10d8e15441308ed0856f3fdc04c42a78c3608ea04cc34f06a202b462a857f01321ab427881410a6e1b1c1538ed107be0e848168585283a116c16386570ca213443248246854f1ab427886c50d821e8c1c494250be2103c9d5865084c31ab436286c126ea45443f0830f0a6d05d6566862915a1038e5578629156502661a880ad01c621cc3638099251209841388f6702ea3b4445b8c6714d218a458e83df054e007435d84131b250a9e9ba8c5482eb31542c2857f015a13c4153817484c302b462a85850afe038c27883510d8e0a9c15b826120290ade0938244854f1b1c1a8902d056e1ab4016814305ca409a04ccc550afe0d440718127015a40b435684f10d8e507436286c108ae02644a68feb054e102429b832b07b6504c01884850fce149a204c14300620cae0f68b1c854f02b404c827116390266363845718aa15fc1a880ad205a161415b834f01c6049c2b586ad09e2102429b85511da20cac1898317048a09a404c8473048e0a9c31a870b072e34d45ef44739ece11cc45b84129b0718a47054d359a6a360c2ba8889022a06a470f4d839a1606a46604d358e9a483469a81a91b06361c96c8d8a9a6b39d473b92d91cf5347e8b68dda98cf1b1c43b85d298ab13c436380ad025a154479d4b5f9ffa40825aacc1103522f222f8c6c50d8217c418e4a699eb638046e9908b17d1270e7be9285111111d631a816888ab41c46b942c1822a043453440ad81c621cc1a8834f0d8e31540568455058206a4a298cd885831b1c160845311720b444c38475022a0bb223ac74508ea200c9048d1e930f06a467348b983522ed2299d02505b511566598bad022a114c8458cc0815b3154056834f0d8e038c43983510a66261c22a836b1a6a2efc45c81150ad6270c2ba445598aa0d3c1a880e3015a14cc4c3836b05b213c422b8455129a2d7c3388bab08123ed45aa853096bf3f840564b558ad604bc24d498797a23df46aa84532116362a299cc55015a0d3c36380e310e613c4a0e835106ae14cc45c856b0b0a15fc816898716be115c5aa8453068207bc4a68fe108123b0c09f8fb4930f0b6475b8782917304b40b2855126b648ac94b453398aa0d5c4398351035214cc5f3857f117114ce1a888730d8e14cc2298c5509e20b047c58987182d14ce60c853317dd31561a780e310e60d446338c551e4706a45d24c55869e038c7918c47022a114c8458c549e470d4443980e30352319e3638c670d8e0b045d3845318e604548458c968583115c334857f0b2e132479140ad85823c9405685330dc218a464a81a91e491b860d48c908a6715fc75140ad9e4a1b841608351049a14542998629203a15ac2bf8783101e20443a7875b015a06a4608501d8d8e038c1a8812d1f16114c80e453381c613c428a83510d8e093416d82d108ea0bb48128f8b0a66155a812c11519d53c96812834f06a23c92812c6e10d8e038c278834f204a155c2b5903305a240bc3148d51197e04541b5903ea05f0b4446b902f207f4a2c93d50258dc20b041a790252067313c3148c52a04b0d3c7c58fab997618a465f4f8b8d360594363845709e20dac9c4874b102a49ec367856b0c6a15549238f228dc30d3c3708df99afe18a46c446e181c60d446fc86291c5234546108ca1022a49bc3a693590dc205940d494591ce537e61a880e305b638c422992d085830d3c1a8887301c60b0470186291a822d7e6ed8bef19c631bc08a82d105da) (ReplayFast.packedGroup 6 0x4c04c834f04e235bc729816d0aea1d349ac90211ce509c6009834f0c5e09c46948ff71a7509c602c801f025615d43a693590c52004c04c826502da395a132d0211cf104ae009812b04ca09be4c98d0484cb099427480130256439411bc23719b10996009801f00b204ac8458ce6846f18ac684412b835204ac02c801f069e422c659418787325092095c059003e0d3c0d4812b1f7e30aa095c01f00b21b04363834f035223d4478812b197a1a4443281870346298c7708119023a3ac47d5412b8d821b14363834f03520d4447888f509d23b842858055025616ac7d5420d8cba3dda0cec37519a9044e66d862b1a2101660098351069e01645da81a917590166009809906a2007c02c8c07033a2fd4089879d1365044e36383510132004c00f811300b206741068c0717ea05b43d78c41087a08dc3fc8717030a0244236848517cd08de9428c18841b301c5fa84df02da0eb4281879d0f4a1ebc38e8c410a8a061421e846d0ad602445f38483041a08dc95a90ce846f13d409f921c841b21a427a80f124390676009809906a20164603816d11560d3c5e3833d02261b1c36286c109d23b8408c850b023a067410687f9046e04ac9048ba6846f22ac19e8eb11d4e30447a98c12841b1d8c3d888d9068e2e9c3318f111d950676455833d06aa0d5c0d88ba680b302641a8834f00b206a45e2405986a20d3c00f816d0352067402c8bc11366499493e4059869e0d44089819d0352226444a86c70d8a1b042748ee10a1601641aa81b1174a0dac5e841b1823a13a4356899b02560e6433f820d1dc901661a7835100b22f420cec1a90ade2f42089c01306a20d3c0898a47035228fa089c01306a20d3c0d181a1178d007e0d8809906a2007c089819d052d044e1a88013022606c400f8237069e2f040d68a42833b0d4400981130362007c11b819d069e043c51f8265074108de5fa810f148d007e194801306a2044c1a7801f1e462e9a0f0c62b17d1044e08186c71dc2044a084c34b021209bc2a34113869e078408a8d51033a07840098099069e04546a58d4904e209fc273865b003e0934661816d020e044c494892d05a622741a58289046e09bc36c85470e761dbc39c82a710263e7c0cf837284ff196c1a7816d05a635446618621069509c61a781e1022a067404c8d4902da004c6a582710ff21ac41a8834f138509c63d8854504df15bc6aa426b8d8a1b0497b8f170b565032134c72503bd09962b7903083c306a436381031dc20674009809903c204540b68e1283c304540ce80130d8e040c7708b5f1c410726551862b15bd06f6545862b152d067608186c71dc206720dbc10d14d906761a881e1003e0ca407a401f836e1b1c1a78351003e06740098115117106de363834f06a2007c0ce810300263b844c3419d82062eb408a8ee1196506464a68d4c803f02641a7819d06a2007c08a8bc502da137c16c86950d6e1fe43b18ecf03220d2a00fc099069e06741a886c7003d06c636389b0803f040c00f8ee11aa1007e08186950d6e1fe43b186290c56007c0b68d491a723c146b2401fa7123b8400f41ab896a3d420cec35724121fe43b185948323187c16d418b83de0b0c2ea865125ee195c4f7829e8203050c08040c981920bc20c3c2cf05a20b4c47c8c2a8257502c47c81230256504a0b3cd2b0c5234ba0aecd270c1a35920a0d4251f6904ae1cc899a821318846a8410580d210e4492405982da32e2009c01300b103d65d18115186103265dd811519d90166363859e803f35b45e88d551efa0caa009c0590652026402c81790026007c137907f029e0d3c1bb914d0316031c122815d02c208744a1401f80b20ca402c809902f2004c8a3858f069e0ddc8a69427049a0a0c0a7818b003d004e36380130b3100d60f181ed0061007e06982ad099e06c2009c58f00b205fc009817d029e14540c380cd0192007c83a81370e1e4c0491c92d30e421bbc0d88035213a09ac9ed9084806b0d3c4da8381210a4284132821906ee42543fa908c803f0164009806b02fe163c2c1817d0192058c02d8035029e026428a8351069e093404481bd04d209c4137812b13de036c00f80e5018209f408280f5269e016c041911323aa46948ba91cf026e0e440db80390fa10416041919f22e247048dc910f036e21f409b40f5819a061c1c081b1069a1c848829301026d03261a7814102ba0ddc83690e704d209c413782a0802701640bf817d029e026428a80c9026e48e400980f502c23fe41348271206a06dc81140f5a0da09a413890dd036e434a009c0c901da0174041801302c203d2009cff9037a09c44f790512046004c82340f58106059412281bd04e227bc87890d3002643a2064c0c902ba058480740c9a17a057c801406fa49a21a201ac05901320d441a786c7049a0f9c22b81f903663ba44bf816113de13a40a785150d8a1b0401a80c91f0a266c1bb817f01ea267c83a90af1ff242848548137019a124c980806f123e42342be90948193046427480690a56486c1cc80c9279a00a40bf90b4819304640a7830b020a3b940e481cd01910416013808d05ce0c34064c17f20ea428484a8797211900d64f78449023213a40a7910122b641fc80c8189018e00d4064852b24360e6403481050616042401382e7061a250a084c14f0d8a1b044818ee4820b13a436286c122c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5610893e08007005419d80030176112a001c00321bd02ee1978014800700540018339064a0cbc41788d1103e226a034c11107d9019e2b5854280cb15847834063a4c219cc7cd40238a7a1162010c2d10d360d8485d880f10221d3c3ad87730609005600a80210006008c031897110ae0d740b54063802a000c031835d21be259403380690bfe18d400180bd0512484407388d080c70084796833d002a0084034806700ca018c21c84b5017617fc31a816b10a2125c7c29345107105ae19e81ad017902ee05e8021035a211a011c0030c8a25941ae8022802b000c0b592610d4a02ec4b8835d066a005205dc0bb02d64984353837b0d4a008400180bd00d2019c032802306ba20bc468895906c204c488391110bba44520b5c16b000625bc1ae82f486430b4492f42f580420cf405e81ad10a1008e9308335004505ae348929b02d60084001874f0f3e0bd4236882f12c2173c2ea8321243e19f40e98fe508de0bc4088895685eb05ac1d68691004201a403182f5105e210c21c835d078e12d419e8835249e494c3e3883885eb02f417a847306ba06b419e4473800625844ab83cd12aa062c31993e88643008479642f5875a0194031942d0a0905ae190847302d60bd2247c35728aa481217ac46d091e000c17a862f12a9123e010806500c63ebc7d244738042527a236c06900c610da17ac68b091e244c2b482f50d9105ae30385a31ea61fe43e683ad0b9618bc318862903a6000c034806302d610e44b5416b88da219c0b58351218111b623684cb10d90c86010806900c620bc21c84cb0641008619484730176018c0108f27099e07bc161890e899f11cca3093e8892f19f4339806900ce1802239c333089701a4031843909a6112a236c2c31f61112e011806900ca00547bf853886bb01a403193e2864318bc41843098abe166a082c5650b2d02f64a780bd125e114c4a4868f06420cf408284b5061215ac92940bd817a0c862368924817b0c844658515017a0cf42c585711f0625244428ca28643112c3fc879f124a11cc1908829135e24ac1ae847d8aca3bf2239c515124a0054236c4d3020b018c082444b8a2a2494031844b002a134c082444b86464a144a444439b8218b45a3443d99b218cc5914409879a15a43c043f98d124ff42838f2a86d33bbc13942ef86d2045417743e78102021c83e43a182da398a1c9c6ad0a6e3ed433c868105c10e463498c8886f315942894373a40e1442170ce8d05c10d9e1b39119092a44721b3c4990926448a1a6cee50a1d0d1e35e8683062b13e427b8030861b11f4590400d85fe112c141800d0e8d08ee0dc828704750c2e0da891c85830a04067924509c90ade6c88dd5076637f2159c0cf0f96025a156d3051ce50a862b7856d1b5d0a5e34488048513482490790ba82830504915427fa8260c52138c567099a036632b848301b204aa135c1770892153428641878cea19fc2fe412b89061bac23f4109821238043198b94821318c44414099973a4eea048c6310c5e02c202cc4ef12b900fe872867d1db9004e009801f0132114c135818700b209c468586c70212387c0488103007d024672c816d0256325c0d0809115a5042672c816d29121d349ac810884e306a4135409189d2059c048850a84d7062c00f8453069e09966be86291b0d072e0b680ac830f114c0098351003e0d3c60b81a9179d01661a8801f08a601641a78bcf002606a460b40598026007c04c845306a20d3c02c8cc11ad605b40c388891aa6137c0e5927d0f661d443d08f0b0a06074c7dc85c91af9072ea008d8a830f0d3c00f845300b2361c314862b1afa3f1c6a1412ba4de072c056405980b2004c00f809908a604ac0d48d0a825715d43a69359021205b40d48e58821340840d48e7a80b3004c00f84530d8e040c08a81a9007f3b8470f401f8132042401f80590256007c0c3826508d5059e274816684cb0d3c305860d04d609c40b6826484e325346b2426b869e062c6bc4265869e25341618d7f0cae19442b784b50c6a164c36687c2830f042401f812b00b2007c009834f030e182c3068d71129a35ba0d8d34b0ae9061e8528d7682cf142c4cd81871309042604c801f00b204ac0d485750e9a4d643d7801307da196c346816d19f215243108264812313a44cd8ecb08564c2c327403f812206a401f4091807e016400f834f0122422c0b38fd500b2007c09585750e9a4d640098099069e0b4c1a886c70d8a1b0411f8ee112163d5c138810904d635944a081a302da2a041a38355036109c6169844284d718bc3148d408213313c3178c44812302641a7803f00b204ac00f86c7012213a437990e5018f34843158d2e8123422c2ba874d26b21ebc1698d4902da042201fc05902560b4c00f801301320d3c363824d04e202446948d63126e1bcc0b68d4b09be09ac62685750e9a1d4c3d793590e361ccc6208545068e0614281849503320d9c063803e84d70d3c04c80131ac61b1c3798d4b09be04ac49e833d00b2007c1358d710d220b4c2ba874d0dba16847f0409180b204ac169801f013202440b683f88123024402c801f02560b4c04c83f88123016400f812b0aea1d349ac90210ea61c6c3d7827100261b1c0c280911b7e1bcc13f846d1882388213fc059003e04ac2ba874d26b2408404c86c70de6347c36383c5185909c602c812b003e) (ReplayFast.packedGroup 6 0x140608a85008f672b7445d8e288f432b0c96a8e1087ff191c1ff85fe8f3b2f5c3068c108dd72f843068c2086e30dc4375831f1e891bae1b886eb063e0b6c3148c008dd71bac1b8879d063e40da3cec31f18411e5e6ac860d1a491d066b7860d1a510dc61b887410f1735643148d5c8e831d041b884550dd7083c37547419bf20dc619483710e821e2c3cb8e3b0c1a36a23cbc68f0f2e18342368a8e8f2f06b455e478b841e1bac88b860d1fe91bae94287f70f4e48343478ca3161215c41aa86ea8e830dc43a087879ce618346df474186520dc4386c1ad06f51a066d2860d1c510dee56e860d15310dc6194837b0d56083c340868f250a200c3aa870d06aa0c4c90883830c6a0aa49db89d30bfa194c33e84cb06e210bc11581d32216040ca16850f01c51c36386886b0e7f068455d470da50a1fdc3d3920d0d1e1c3488b81750e8218d439f47418d1e1e9c10789d3030e0f844dc812f0a42198ca3e473fa4220d6c4c9470d841e2c242b886eb8c6a274c0c383e1137204bc291468186521c2a33ac6291ca1156616981d3259d14e6699860d1afd112e7c0828686f70c941bd8329063e40dc96a844b158614e4535437b86520c7c1bd8b548a73171474945018d6e442c43287f90b8e198c280444ba4161fe43cf844a88db04342e2910a88a33cf4a15444b8b86493a08dc11b00610f7e6108e2915ba01a468a431d8d56136c33e868128ba0c741f0812f0a410dee27d82e91eb6422a1a1c55f0d7a1a244248e95185203cc43b93fc854f0d6c9084287a77e2cda11dce2322da306a0dcd0bb25ce4f720d2c36b28f615bc0b68cac80e33ba422b810300e103b60768dcc825b003c37740ed8c5a2d32007c0ed0f161e5c096800e831f15bc168947b101619d4407412da50a1fe43fb876306f60dac4a288d90ad61c940b68339152206cc0d18286801f1e5c3c5869501da4a143fc87f70ec61d5c0c7836b05b225149088f1506064e241a2816502da04b40d282a7037208b40fe812f093a15ac34a86310c5e18a411d89190e82175c2d181d11d9e114426d8517001e155c1ef85630a723632153c2d9250a1fdc3ab869506d60c0c3fc8763068a06e49c4816d24220a3c4a2849d1e2a065c36b8db10c6218a40d38f5e834b1d8c1a2861b1b8104b694287f90ec60d149c4816d02ca0b643fb87570d2a0dac18181fd128a484424e8f15032e15ac2c781a5054e157c09685590aae18ec26d86730cfa3b3c30085a30b4a371a153cd990c6211b4314823b0af21c343a041a58e9e36741a188b50d7a157c76f8bd8831f03b43c58797250a1fe43cf874f199a331c45a8baf0c622c6c1988a65021e208c2828cc9076a27fc662407180e20612076c19d01da1e2c3cb818f03490a1e0b2816d032a36c20d2d2850e7e1fe43fb87630e4a23640b68d27035236c20c7c19d255604de2b581b281db06743c38695034a1adc3fc87f710061d8c3cf87570eaa112c0a786eb2556484424e873f05b24e241a28f130dae0c0c041818f01da06e414387c7026e0e0c0d4817d03ea4a4c6cd41379a4618c423682a7258e04da39fccaf0352332a375cd33035236fa225c7870d2a069435b87f90ec61e743d087b306820d1411688e90c621bac51441a58f0e1a540ce87c3250a4aac90887f90fee200c2b5849d0ec61d5c3aa844b05b24e241a28f130dae0c0c0c781b9050e1f1c3e58383034a3ad4318873f054d1f2e0b28d2302da349c23694591a491f1e94288030eaa4aac908849d1a560e0c30d8253034a3d7a225c44b19991f0e6e2862f1f42365a3dbc5670b3d1ece65781a114c91e8669581a115291e7669981a115311e1e0ce8c6318b6310c955856b035218bc3c38c588f2f1dbc6e2478b8e76316a3c3cea318ad1e066d3856f0ae636a2225cea308951dbe3148dce8e7718a462f472586d648349ac927b0ad61c9446c449b826215cc24d472582ca0652390c11526811c3e1b582d90d1e0a2490487f90fee200c4a2818d0ec61d5c3aa849d068a0c0c9d180d310750dd62b389f4868705b46d9419d833a310c0ce8343195d06760ce835706ea318a384d11302aa410237bc4db29011bbe19e8dc28d9b1b3466646eb8dd618c459681ad16891bae69581ad1b711b6627485b88d9b370c6d58a9517b21a4ca3f46758e9e1714175465d96a230ea1fccbd91f22422a001c00307f10dce00183728c43000c500439380060e4a1a3c003068d0c56001831485c3000c170434d80060d32302c0031e5500d600180348be3000c772427f800609fa019c003006507a600181e881ef000c07b45bd80063a9a2dcc0032799165600187868b0b000ca08457f80063ac2123c003048d15b600189388777000c1dd454d800650c2295c00328810b7e00182de8983000c26045278006504a163c003058d141e0018c7c8a07000c3db42bd80060af227cc003245d030600180c08063000c01844f78006481a005c00b1edd133e08a810f148109e604d8278892f18cc5a3435d8c5e0d720b5c16b1b1d11ce189814a81ff03fc2ac446d8d26137416c846d0b72170c376446d8d26137435987f90f3e3b3c2de924e889718bc66244438c5a373221cc44307db18c477a437b999a18a466842f585ea363c1aec6291b250cf63148dcc85eb18bc0b5c62b1b81039e6319271169d02f60528ed3009a144205dc3bd0485)) (q (ReplayFast.packedGroup 6 0x39602b85ab0d0e00a40f282e0802b3c5c7dc80570b561aac2eb82fb005200540b581af28d24ce4293821104360ffc18c80310b0e4c949d28989097e03942bd8407063612f409d8464835f1b6c0b5cf170b560efca3540159e2e3ee402b85ab0d561a1c0148513002a030ca3484e90b0a262415e85010cae037c25940c38d561a1c1eb839d111e16c420180c30a6100567dc8015044e08e200ac0291e2e3ee402b83bf0a4e1a1c2d586ab0a26263ca0582e1037e00542948649137203041c3902a81233d2c2434045a50a200c3aa87f90ec60d6c749944b2745002e1948091035e0114192800b0d6211f43e8839f0b723e840b5831f0586194436686350c160a9a1cfc56509d225fc77484571f4222341ec859902460e7c2c18fef1e7a2622153c2a71a1d05ae0b5860b092e363a0b5c683172102463068607008a06bc0058fa108fa1f1a022c091035e05ac26992e306523e84022831f1eb6049c836843b25e64b545b380951ba510ee5508095146501167698045087502460d7816b25c63e84048416b8c421f8430581af1f4205aa3f0c00b0c42388c8b6831f18351f466bc860b1a551f2e75584cd229609c23e3c62f1b211f0e3068fec890f18ac6fe4435862210d424347bd8c562a823cecb910c5a39f2236c033205603021efd25b281506be23683df064a35bc0d791168e1b00cc11541af88da0f7c386860b1b7206bc3cb879b9be618ac73743df83520ca423683251fb506be2368325035e35bc1949116835f1c34348846d065206bc18f83de835f1e6c0d681af063e29220d7c1af19d24b5453741afa50a200c3aa87f90ec60d6c74993a311aa48440d7861b0f791e6e3488325150232ec6a68069063e2f22386c46d00160c946bc81a91cd91a0e3198dfc88db002c30386830e1a002c30383290d061e7457086210f363934236479d8f3a2b82341c60700160c9434183291ae20684567468383520ca4303832500162a0c341868f08d91e6e485879a8f3b38b496a870c8f3718bc703479789960f0c75e4741a82e4eda386c31f18491a0e18f8bca8c43002c303860d1b96002c3068607199e1834303800b064a34b41ad92110c6218d40b48b48858f00a416386568bf72d7413d45ef859200a432b8f03094a0572257c4af24d916e66e2860b1d010ab61568e5289530654254853989d6158457e45138c8e10142fd450180520af44ee80c0897702d42c4445d8d121a0c35f850c87ff1a2435e84eb0d050f3e877845c86c701e401843198d1213dc2c24313898a1354060412197a60482147c3ad249d048668f8bee8237048408d41878ad213b427b85f1079e144a0aec4d70181030e2fb85ef1f0a0c647a4930a80f325ec28640479f320c4a005c325065201e4005831f0612011c06181ad0f39030e01483630975011e520860d1491002e005832900f20ba4107888f0d56030c29c868f0a5a0ffc28081870bfe101414785b90cd2057486480470c0916e6755845a8a03030c1ff800b065201e42968539250a1fdc906868f041e223c35580290c6a191c367839706aa15aca15850102ba4324302868909d225fc22b85270b723eb429a46059a4618346a645018c92191ca2c866908b63d2c165862087ff01e429c820f001614041ff455d8d1e15bc929452d9502183453a450180f21d0400592850fee483434786350d9e0e5c4c583550ad605742788647041e223ca1586490d5600a429a803301820c3c28040c3818612ee107800b07ff17fc202802900661942061c0c306cb00a41b1c6470c9200cc01480c10627135c32b416f92fe0f6422b40c380161aac10780c3030e17fc25d816f051f15ac296855c82df002c10793f10cfa1aac29a83130052002c10785ff080a0ca401985d705f6068494287f90e9e0d8c8c591b72556484414781bb01a612740c6891702de18c442243638702471c36591ca808f083c2ff840527e219ac33e92b9111e1aac0148535028600cc2de831d1dfe1814023822a8687194c11e822a8187002c107888f005218d43238649097648441cb928506aa0d941b187f928561d3c1a189b9018200cc29480c30ad6191c44785d707fe1404230870c8a5319f4294945c8e1b3d8c7e681bb010e1e6a280c4f11db2103c36186570aaa13448bb4343801618d41cb856b068512ee03c83290e1a1e1a1ffc6ab081e14c21b8c6050a210d0e187883c863b015c99d40798016083c014840114a60ffc324807901810c269e78bc880170c9400584bb0f2e14e41b8820f0d560ca494287f70a020c7431a818706863e34263830902b90c7694287f70f4e48343cb868f0d56484499e835502ba0c742af85550aae18ec07c94948a03083c2b583970c6a17fc25683428977002c1928371065214043e1863509760d0a3e1d21106b60684537860d14c91e869fb8ab28a0306841bd44bb898e193a1a1c20f0d564ae40c385fd0bfe19ac61d400b80160c941b892e3063e490a005c501064a0dc4971820f07fe0ca418f86ab0686002c347916d1a9a2cc453c81d70975002e6aa8a891ac235fc59e8f7d03ae002a280c7a10d1e083c1ff832506e20ca418f86ab06861f1c3e181a10a022af23e3c6ab064a0dc418f8329041e0ffc1a190450f87068407147a1841e0ffc192837106520c7c35583430f861e821a1c4d3020a0d0c2c647c38d261ecc28081a1156d) (q (ReplayFast.packedGroup 6 0x1bf4158880d049a001c1c882c30d6e1fe43fb88010f3e4834073873726da17946b78f4b1a79039e6ac89a5134e039c721480d800e3204161920b0ff220043cf873726da32447a58c6885630c2419c832f05611dae16185e48dfb001c358860d001d1b6e36d880d0dfa4b141438289241218d440187550ed5203619786db00d2001c1c8859724861adc3fc874f116a4ef239dcd7f1d0a2e5c68a863d8466205a158c0071c8e1a04375837b12b63282073c2890f0618f415840698e7601a4073801f101707ac16188e904f63d9c777822a900b200c3aa82890fcf18d43b5d37327b91cee1998068856348244018755051212749ee818d267d01a615880690d021bac1bd876b000e1cec650476b800e1834631873b8d2a0b4440d40698562039c39d80690ed61a3c55788af17ed1dae03482c306121f9c5e485e5a7ce0a22034c0070d1e2ea452d8c7500d230e2184c34d0f090ac6158868122da1baa158c73b01ce1dac94288030eaa1fdc3ab920d0ff21d3c0a7824d0a2a0c243c18289093a4f740c680d3050a0ac43a393010bca22c4456930e8bcb49bca1794228613039c39d85e50ed6353418487e7a50a1fe43a788b48ed7001c5d4916d18e9179600f85e48e77039c00f824d0bae001c30685e5250a1fdc401920d0eaa1cec3f382890f0612749ee80d3050a0ac43a1876b0c8718a432147e7a50a1fe43a78605116a0c222f2c2c5069a0e2a073c0e70db64b12073c0e70bae17923f0c60d0dfb001c2cb45e5865e001c358800f0c1a179437e8b370e1e2c9237ec0070d62003c306862d1af61c3c68845e5800e1ac4007860d0b2d039e2f286eb258a001c30680e68db718341f646ab8c8e3c0a2f2c6db0bca0fb435546db8bca1834355d243000e165c168868f1eb621922f2c14f0bae001c355833907da2f642f28c5a8d57053c2eb80070c1a0ce42cb92430bcb4a143fb8757241a1fe43a7851505a244ec176828721761e0ca119251032e50bc96d8f688b2f2c443168c9c8a5745f4115446d805211b2294cb410c162da2287c5ab1ee20e6499c40b1a33602c43158b3a898f13d4268400b8782002a240c46f0baa13b427783be88670f1c03d8ecd0fb90efe97e81f300610e169258432814b16b42d7811a802b0e14364400b8b560f4c18c400780160054003870709a647d4014929d014a0c6e83d84b10b3902961658a0b0181001e005818b000e002c00a83bf0c9e029409ec5650962165a052c64f20f61594052802925fa13dc19294690c8e04f2052c01907a6029418d43bf8016005400384c7063e51a4192946300524bf427b813d1f36131c2669177005217c437e83bf285219441a985e5087d0efea15837186a610fa14dc43b1c0a18cc5cc413d8d0e00a42d584510b0903e66e3862d16910296a3486870052173c33e86770ce20dc2003c00b0316001c95f83be800f002c00a80070f960c7c1df81f30902194409e84c728520a6c0f980a50b9e19fc338947306523d0c07c8244827b131c192868700521ab409e81430afe45e42e79273061f0c3c14a4481898e00a401943bf8016005400387cb063e0efa21dc62b0c5a02c21dfc5d505370eb414d40078d563c5c2d5820f0db60efc003933885371f9c8e1811523f904f635684cd0a51001e7dc813d0cae0a6c78b80570d5a16ac289868700521194295800704e104f62d582130d5a144c014815c802b120400a800b00520eec00c92fd09ee0f1c3f0813d243e10ec28747e1890200540058029077600b499583c700324bf427b8ec70ce21f843fac23f0ac24e2a3f3c5b10ff24a1491044818016062c18f84808fc3175411387dc8903005400584810f8f470c393d16d23f91b362d8929a8d0715fc2e74621a3864c5c9108e9324a6513c58f45fda4224a6c2dcc74f0f3e1414a0345b18f3e14148fe457ba3fa46148e14343878e0d0a27ec6b70ff21e7c282910b17c60b6a25fd2af09f9084e3558649042617f2243c48717dd12061e290930e4e33dc26585ad1fc61166a3680c702d712048518c34818f027414d916a802b0ca400a816b097e116406381a903422a4a294c39d027614dc2e7839908c91166194801502d612fc305845889a31ab4a3b445988b2130e0d081a9159d12fe16484bda8723c0a24bcd9f22da2f6a243c62b05b511962e7880d0ba1116669f862b1b0110ee078812300a60c6a1cfd1bf04ed0e1e35684e908b90af615e838a869b0d541c393e724210d0ea3480290b9e19f42d7834c863700a42ea83178ba20f4c2bf416b802a002c194816b042251b418f8f4306360d0c7d280f9062e10ec11581ef0cae13441cf443b85960b0c1cfc09d04890d0e113807d044208a42ea941706850c6e18d860b1562292c8228abe86372904547904515190a9e440862d274108461e6887f21c905ae00a800b00524bf4a36816b028600c42bf81bf877e173a0d7d469079a10242e785af0be105ae34380290276173c1df83d125fa03941c9413b8b5a0502072d21b1ec2193a061c4d10986030200ac00b00521aac78b8fb90b56015c00a80c328d24ce4108821b04720c62061c00b0db600540b5800a802b002c00a8f171f72015c2d586ab0d0e00a428980e50652030ca3484e90a5611642c2898920f2505403e85e481cb1aac2d58513002a3c5c7dc805700520efc293832901ca262411c90790091) (ReplayFast.packedGroup 6 0x14a6001850f08b2132c2bd80070a5111662658029077633dc1e2802d08b1031e02780c68af70cbc00193c50c0a20740e9857a8c0b000c9e28dfe8beb0a8c32845ef8d5210042748f1f1dc117966a2835719c5140635585008b2f17946fc45298b2e112a287c50f10be14a22ecc79f249e47f22cbc9730a5914a62cb85290006001c2ec85e5a41237fc3fb84cb241a179415486530c6a42ec9e1873a8bcb4824401875527ba0e0c39d863111911766003852c8b2f14a4225452d8a5a2c443148b128a5b18b43188c9c8a530cbc287c0030a1e424c8e180030a1e424c99587268a1f37fc001800f08db49748f740458d522982007c4cb078605cc42483848007000c007846d008a0ffc001800f08da1f2c0078045000611b419783330a1e18b45a28a29035a2cb2287cdbb1a5e06b454b40458006003c022846d800e0a6e1a888e903d60b0c2be827b04560ccc7b3423b8d261a5464140918c6618ac5cc40699c0a11b4635404580060114305829a808b3e84305800f00060ccc19784c30475003e022818b00d2003a022c06907fe02441088044812310e4034c003012218343058c1b0316182c034446d96b634fc31e8cdc812311b40c580910006062c305860d000e326c3e1869505a251f40d4850e892f13341e68f4b228a48a2236c04508da000c305946325fa00a427b829b21ca0112236c60b0c1a000c3ce43f9827e04ea022c46d008a000c1fc8d9f0c0e062c6ce43f988da011400184970c0e062c1fc4513822a4b0a048c60b0c1a000c73e82c30121143e56b83390fa10116236800303160112236c50f26fa143c8b6846c8a1f182c00180690c16000c8b685290c5a38aa25fcc5f0c5a2c1a11dcd810c5a2ce2034c2db0c5a2bea022c60b0c1a08ea001c045129a000c007c0070d62003a022c069000601147e383fe88cb14e474a43ff87fe2cfc3158b4a87ff18b43198d9282df3ba450f816e80d310e4001c00300d200a416186510cae0576323864902b90e7e4fa88e9287e00f2034c003129a01a21b2c6890db10a1e7b3822a81b7036c4f78243013d01a600180690c1a001c46b81690c6a4844232421b8be23b82034c00300d2000ca4d8649226e191c162834f03c6092c13b80db0a0101a6a4d8647226e0afc82780db09b2026c777910c800701140348287073e3c5c0038fb900060d9410d40039e2e51a47dc80290b561aa4774851300060ddc4c4439f850e01a47dc80451e2e001c1cf821b0c9217ba1cfcf1728d23ee401485ab0d523ba47818513000619241be8988859f08642ff428780d20a1c02285ab262a0ac698b81a901610a1e158828700d10ac603480450b564c547dc8007039e07c43478fb903a616ac98a82c90cae12d431085ab262a3ee40e994690d523c0c289864906fa50ac2ec82cf05610dee27485610ab61e8c1ff42879f72074c02281f10b564c5417741cf98de18cc58b406980d2073c14383330c1a1f8434a86b70ff20e7c6ff8eab0c6a06841bd439f8ec635fc59b8d7b130632ea143c069000e18342cb85d70e760a1c38781a91a090dee296828906f5073e0e780690c1a0e7c59b81a917110e7e003860d0b2e0e7c5aa825d22750e7e003860d0b2e0e7c232cd7f03521e1a1cfc6950d6e200c3aa93dd050d01a61978068839f3e846ff40698fc20b2492186950c1a44ec35b87f90ec6194431a80690c5a095c74283451a2101a65cb8b2506d64842022c069129a01a47dc81f1008903f65fe913b18f5011607e80691f72073c0e98007248244ec6238c311616011463d41cf80d2217c0e742b1a50a4b3c8e141cf80d203f40038fb903a63c5c1d681cf0722086c31a82b1073e12fc89d84dd18090e7e144913b25010d1e31682da8437194410b821a839f0d4c1bb8fb903a63c5c1d685ab0d0e1aa428989891d5e21bc23292150ac60e7a07ec0fd068e073c236cda10c5a2d021a3c94d00d1073e07e80691f7207c478b82c90cae12d4781863503a60eb400381cf08da001c158913b17c22f549a28bd68437193c3f785fe81fb01a44a68069000e3ee410d82c90cae12d4781863503e24bf40e980fd068e3d2c8fe4347896644ec5f88bf5268a2ff207ec0691e2e195c2208fb903a6015c2d580070d520d1c07e84b322762fd45fe8bb1034a2fca259cb0b0c5a31e210dc069129a01a47dc81d31e2e0eb400381f10592086c236cf4b05620bbe89d91c2843701a478b82c90cae110478186490c8e3ee40f881cf03a60eb4003821b0ce617d415882ef0592195c78186490c8e3ee478b805708da4934a0a901501be1b1c259421b80d23c5c7dc81f10b561a1c003850f043608e4437846d08c912ce1eb83990bfe04e4324864d07170df41c541cf80d23c5c259801f058a526c89b864913de073c13b44b38d5201a47dc81d31e2e015c1d685ab000e4bf40f882c90cae110407e8347073f0ac4177c2ef22760b6a177c62d22762c0457b8af5034a2ba2158c2ef05610d1e2d586a90a263ee478b80570d0e3d2c1eb888f10de086c2598988856330f415882da85df18b45818ae705630b4c17740fd8d0e00a435e84f1068e21bc173846501fa2dba073c39f04e501a6003806907221b6c37e80e71b8a316c1848d2b100a1ada073c6fd0db601a400382b101ce31d4340876b0c09039e03486fd01ce391c3d9916d06661baa073c0690db6)))) (q (q (ReplayFast.packedGroup 6 0x26ba021c21d00850abe3158d3680874d4c00186b30ff21e7c03486b10682010c90f83ad0316052c89584590262493c53c4043800601a49a986b30ff21e7c22d8043075a18a46ac924f1a99010e358800323c60d049a986b30ffe1cac27e844b05d209340f582c311d245fc8e4857d00860abc8cc874703fe47c2034c069073e0e121d3c1a10c5a288a1c2c38508fe0e9c257c1a114bd0e9e23f838500d21a243148a5b0c5631a41e184af08de0e9c33c9214895f06b464843a7899211bc5c083a7020911fe819838580d20e141cfc6b1068207c410a4385873e11fc933847f073e18a41c2862d146606b45c44385873e01a423f8385238911fe23f85011af62b6425781ad1cdd140660e839f08fe302c257c121000604c4895439f8d6212bc1a08629073e0aea27ec5a70c7217a2257c20b09530e7c60e447f958206846ae44598c5a2cca13cc2db263a09e489d8fbf03a6040c398863308b101a6105847f095207c4052806926c9125e315935e846718cc5894069892e12a40f880a508fe12bc034862b1a4101a60f880a5043a000c2e892fd16b218ac0348cb104922cbc69b823307d246aa257c62b03e202940d08a670c7a28aa24bcc1d095207c4052847f092e0ffa052cedd0e26029224bc21d0476000c35987f70f4e1d5c25784971aba2a149f583e907f6148c290865f25761b2c6c44497843a08ec00186b310061d5424b84c506ae068440b838304a628da262d44f164d02960528730895f392456f8d81029a345a254c47f0a5a11fc10e84a924ce000c11d86b30ff21d8c31481a114661e6453744a988fe112c0d08c1488ff1ac41a0821d0535116e3148d78873f07ac161835104f6159421f8377007a0e7c9974459903e2a921d1c40b0746142a09dc5ab027510ee35e926a886f1a6480943a98cfa0ea20dfc5ad037d0f9e04183e682b713b40ad443581de16ea0a2c6a50289001620e8004864f00ec193442f81a61db21d4c3a90bf10be6901913a85bf307431482bba2423f6c22a42b183463132146c62b177d09e6001931b0d710876092820b8d620d02103c10d14b504961998124840b007404d805521e5076e57281a11b1105d629c845b089212a2092c32f02ea076c39a842f043a07ac1a8820504160be4092820684170ac413c41db82ea10bc0ed86a908024da4103c35111d2082c15d824a83b7081c0ba831f03d6093417485d700060ddc4748eef03b5081e0ba831f043a2534054814911d23bbc21b41dba332476c8bf91e3036a0a3402181db0fb2081a13cc3510d16405c13c82de87630ecc1d88a9a885f05d41a8880a843b05d41a881eb085e10d2102c1eb1dde0874102443786ee000c895919923b60bfc46b8629271910d616183691ece09ea217c00f085d0e161e18569099211bc23f84eb070910be0ba81eb06a223a41618eef0a5505d642f8333065e05d46ff8eab11263d2c323803282eb112c0d481a102e90fee09888eb13310d0e707813115650b1e20086a909d23c7c77f42b187f61b7a0b9c5650bdd047e08f8ee88243052424584ef1f3502c6276846e803f2b7452d83611501000e0038003016204841a1801f058623a415e84cb02e6194c83780aa842b0f1c2ea401f81620b0c32b800301620d0c262801f069e0ac200fc003099602c4161834302421a2400386b10052062c21b821503da078c27b842f0d821b1c00f82c70a1a496c35793fc885f02c400183430586132c21b84d501cf131405580e684eb0a042724215934215f41518275042a006c35d434381620b0c1a18656858f13dc163812300620ee41b942c7858e14321a1c0b1000600a40b4864906250b1e5dc85f0855b38cc156420b858607ac13d88e90d160da47779017085e17fc17c94371ee504860588003024202d426a82c6824304840588ff70005048605880030242131489b82c3041612bc32941218162062c09042bd85860d4421a88e8824302c4001834302423fdc105c0b10d62001c10583510681082e05882bd0586001c073820b086b15f40f5852a857b02c4161820b0d160d4447481eb202e17ec17c420b8d62001c1a0412181620d0c15e84350416000c058800707220ccc16186b10ca218d432582a302422682105c0b1086a0af41a180b1000e0e4419981690c6a082c090c1d308764844090443b800e235c31785c30c5213f46eb811505b5082e0588169000601ec161822b041617dc4ec829e886b0af4001807b0996240400184cb00520aec060436986d208aa15ec0b100060d0c161801f086a0af407380ab086f05a405842bd8162000c03d8333003e10d416180290996194c9f78ebd0c6a02ac1d6827303a600d409f8f9d0206001c9aa86b70bfa1fe415e85b8886b01ec16180291186100426593b913b202a4582827b043215b21a1c34f0a020ac601482b129350c6e46788e484771a4411d42efa2a2110421b42bd800e235c30388ce8163000c28780b109a60c6c8fa42b1a8520af2058c0030a1e0ac421a8459078e487c2ea81d30af60d0c00380b1262e0bbc21d81ad14bd15ee22c800305620f1c2ea81d3243e143c21a800726aa00a478182c90cae12d42629429057a1b1c379862088b3000c28782b11bfe10d6265890b0ad20f0c21a8172856311642bd82b08a5306a498b44598af6143c001800708b214a430286070b2e329a302c73b1941) (ReplayFast.packedGroup 6 0xc35a87f90e9e062c03a82698c5a09a2138c2711d563d2c255803284d32bac45a8b3080eb000c03a80670d2a1ad43fc874f04d219f427684ef0ba2074c1df9223113109a63a7862b1f364394081926f177d019e0838067043b000c34a86b50ff21d3c3148bc9116a3532033c07500061a5435a87f90f62082c0818e951f36136c3148d59179235948c992d70c3a019c751420b8d2a082a0ddc6950d6a1fe43a7821c80eb01d4083c333008501d603a8003056a09a434a86b30fee1e9c3ff872b0ff21e7c0838bc3177a2f04927828f075a3c5c5e541078b6e1a5435987f70ffe1cac3fc874f24de488c0e980410c5a3ee445a81071a46351c4968d4f0b4e0fa40dd92b684d30ad4134862b177e18b41e68fe315d509a62db80030d2a1acc3ff872b0ff21d3c3fb926f2446040c0e987311f7249bc020862d0c5634844938d371a7e169c1f492b7020e06ee2f584e30da606ec13442b580061a54359844b0fee483431484551ab20b0c6bf8b090ae201ee31a928f24a501d6021800300ea01ec14682b189962f72146c6950d661fe4146874f116a46f203dd32b086501d6021800308960ac41268411029e01ec16190f920b6472401b8075019e0ad2158c1030d2a000c105c6b50ff21d3c105427989d650640ca423b8c524bba10ec103041718a49378bc8840718a43de41e78c5229220edc1e70ba5053635e855f13e902968b48e248087010c05284af18a50296052814d03b6010c24b41db899a224c1388f4b1d564a7416584ab01810536021818b20ee18a4092c1a114b5029602180a5074e0ac452a40a583160b7a021c0030d2a029435988030eaa1fdc90687f90ec6010c092814d0406082c10e921f075a076c2d888090989087600186950d66200c3aa87f7241a37fc0edc4cd0372076a105c0a51839080e052814d00061a5435987f7241a30740d9856b0f06076a0a6c1250086000c34a80a50d661fe43cf8a85167605346a8810f0a0a0eb4318921f1af5053602180a51676049422581f10baa0f348cd41258086000c34a80a50d661fe43a782db24de09e49ce404380061a5405286b310061d543fb920d0ff21d8c0218013024a082c0f5818b0a9e30740a684cd037234720a6c14d0c5e068456c414d83422a92092c0030d2a029435987f90f3e1d3c542882705b6062c6bd81251aa218bc4118d4113fe35a2092c0a5150a000c34a86b30ff21d3c41384a905b5029634a820b029a07c42ea83ad0ba204940c582030006010c05285ad0c5a18ac10e81dd01ca19c433e8f1f21f204eca19817d22c508768fe86cd021e28aa052c1f1014a18b431581a11455080e105814d03e217541d6818b0d2a080c00186b30ff218b43cf8b3111a6289a101c18b03e202940dac62d26ed05360a686290406112a0a6c14d024a087414d414d8c5206d490487f90e9e053427d8f5b24de068452441b5829a000c34a86290d661fe43cf81b51502043c28288231aca08ec69583af13fe34f211dc629029a06d4092821d85861fac15e41b580061a5435987f90e9e2a049d38bc8829b05340da862903422aba0dad073029b082c0a681b50c52080e31681a1146506d6225814d824a0a6c092804312160af2034cf5b24dd010e0348043029a31e452f88bb1909053610581250476010c03480030d661fe43cf81b5029a383c560810f0a0a0eb490f414d841606d40f88003024a08ec02186b30fee1d5c034814d26f61b8a0a6cab3029a35420dac043036a4c7c02181b5182a000c105812504761acc03487f9036a08748f741b5841607ac1a881250476010c03480030d661fe440187630eaa06d4101854f19e9080e03480430416049410182d9000608ec35987f90f3e0bf454b905515b10bf603480430416049410182d9000608ec1c242d9800608ec35987f70f4e1d5c3ff872b1c4a2acc7078da11c560d0c1f48fa707f6148c3658e30840701a4021820b024a000c11d86b3036a080c001823b0d661fe447492e30afa46640a5912b05fa0b6456081ad1c790b6626e81310fda2b7c2d18ad88407000c11d86b30fee1d5c5598e0f029b053467541b58ff21e7c6a88a85135e3572021c0690086080c105812505b206d4001823b0d661fe43cf921f075a4f948f684bf08b218b49278b0c88b331c41f48c7685b3000c105812504761acc3fc820300d21e7c16c862914b626bc64042d98c5231d2147c4dd0d2a116a101c20324121fe43cf820b036a0a3c90f83ad0c5a493c282810f145d0a3e0da820324121fe43cf86290c5a28cc4d78b728407082c09280690086000c0da8203243e4f948f6862d16822d8c1f48b68840701a48f781b58416049414d804380060b641058125036a010c29681dd83e233da021c2d9008618ac632404380060b641058125008606d411d86b30ff21e7c147852c836b0ba412681eb058623a42be917f233247240da828104061cb437a862903b9010e02182d900d2068452c42d985b2116431586290c5a2a7455e8bab145d11660d0804285b3010c034820b024a116490487f90f3e000c27e828f09ba48243fc86950a020b6476786e90b4a2b5a280c62914dd13f63d084cb12e62ada147c28f243d11fe3168a2088b7169c37483e90bd60bf478d4459800604c40a5912a873f43e40ab905a8087000c0218c4900d2311c52a9353070b1acc3fc821d8f3e)) (q (ReplayFast.packedGroup 6 0xdce3168e8886bf18a456d4359871214da1a1d13d1ced098e131853485fb150482942d982ae055485f42cba16a05fc8b142bda24e3954807426984d20af420f842120b50af682b842323f10ad60a890108563476c4e087888543379470685731bdd0a369c28ba084e3416c0aa912a84d3478c8ef8425208d094e02a83da846b027c05988bc846718b451c421d8f02369c1508dbe8417086499c41f79c8a397c2b98e86817f02fc1be41e18c522e220e5c3c7090106e62bf852711f106d62648ebc820f26ac2de8584814b1a443498d5a80eb08d41ac40678586083c143827a8087041c03380a505b606e402181b500ea45b463c41bba04205f42ba41b980ce029464e81b90c5e3e8463641b980ce029464a81a918a506d6052806718da08cc0c580a500ce4c82052c0a500ce06d47d08496836b062c03380a51f4208ea0c3c7130e623b7408ec119023a15fa052c043066602940338187174e45b4639418780ce02940d48ba522da311a052c0a50422019c31486e1189d02960338497031608ec033c043066606e403382db05a2000c34a80a52682040c0c389f703a61cc443a8271036906e603382db030e16dc00181bb0372513c03382db05a2000c34a80a52682040c4fb81d3036a061c08a81e116d506d608381b483770294033931883731a5435a87f90e9e488c40187550ec6123c0fb41b580ce02940c382db0d2a000c35a82d12682040c3fc874f2446074c0da85290e6222d410541b5967645b46a887312335061e05280670d2a000c0c386b50ff2200c3b1875503722e4c0da8d108373029403381bb030e1a5400186b510061d543fb920d0c6237fc26681b9173d06ee0c380a500ce06ec31881a9171506d61ab920504a60e0a0c3c44b014b041c052824d00ce1a54021800305b60b440da85b7030e072c9a0853303ef1a5435a88030eaa1fe43b189f705a24d040208357240a1eb41c141cb8086019c05282db036a061c16886950006072a0dac06705b60b440528695000606d435a93410fee200c906875503ee087408a84cd037238c210ec2db05a21a5400181b526820454105c1a91c3907de34a80030d6a1fe43b182db05a24d0408189f703ee3e6c26d87ed0b7e202468841f785b60b4434a80030d6a1fe43b19341101206a468441b585b60b4434a80031af606d40e5c7211aa106d60da82d10d2a000c35a93410ff2040c3a78f9b2446136c75d41b5997e15a41688695000635cc35a93410fee040c9068ee11aba40346c440a5820e019c0da818b0d2a000c35a87f90e9e0b6c45a80a4836b07dc34a81b500061ad43fc874f00ce0b6c937810313ee074c1688e951f36136c0f0869500061ad43fc87630fda16fc68881cb1cb907de0c58067036a07dc03381b5035237da0fbc62f037706a473741b58316019c8af411f8e620f3450381f706e5019e34a806700061ad43fb920d0ff21d8c08f81bb1f4218b40d48b8f036a2c8a0ddc18b023e3e8400180670d2a1ad43fb920d0ff21d8c31481a91a0a39cc0dad2050c3642ea033c0430666019a0d7c90b1e7e115a033c11f00ce000c0da81af14121a5435987f90e9e09a20dac18b035f08740018067023e15a427481bb0a19047e08f81af0d2a000c35a88030eaa1fdc90692210fce42ea0d7c1b5023f062c14686950416000c35a87f7241a1fe43d8879f035e053408f862b0c5237ac70190bb0c321f24620411f80860a3403381af023e46ea146c69500061ad43fc874f056246ec3158629116a2fa2046c08d01120a32158c69500061ad43fc81af00ce115c1589325051d0a3642d82768417010c199820b00060a32105c1af00ce3ba408184570086047c001820b078e0f0479f845f051f004c21f8377007906be1478529031606bc14742b18e9e3a54081926f229d0a3e0da818b232506be0d491a880cf041c0d782b500ce02b6449818b04e1019e05681af00ce010c15a82bd05620b2c34a80030d6a1fe43cf862d24822bcc1478fa9249d0b2e316916d03522d9215ec18b035d0ad60d782bd015a06bc34a80030d6a1fe44fb81d30c5a18ac2ea818b075a17645a9428f8d2a000c35a87f70f4e1ffc395862d24822bec1478aec815b0ad47d081af015a0af60c591c2856b02b40d780670006010c15a82bd03522ffa15ec3cd1e2e1a5435a87f9057a06a46098c070b4e13847678bb4857b0f3438980650232047434142b5815a019c31581a917cd02b60d7869500061ad43fc874f13ee49bc0e98103015a07867cd867d0ba102b6033800313ee074c0d786950d6a1fe43a7926f02061cc431580ad03523772056c69500ce18ac00189f703a606bc7dc86b50ff21d3c93781030e621fdc05681a91bea37a42d384e1256d02b634a8067000627dc0e981af0d6a1fe43a7926f02061cc42b0945104f2059434a86b50ff21d8c056862b035233620d7c2b50d2a019c00186b510061d543fb920d035e0af431481e1099a0b2a15ec69500061ad440187550fee483431482bd099a06e447142cb8372308215ed1ad237504ce1af813306090ad60d780670d2a000c35a87f90e9e18a415a82bd1f42078215ed26f0dee4b5a15ac6290d2a000c35a87f7241a185c30f90bb102e34520d7c0670c52000c5aa86950d6a1fe43b1874f24de18a40d488091a09061e3898a07030e439203ac713035d019e08380670d2a) (q (ReplayFast.packedGroup 6 0x70c018431b82da3c220f0c3ad0b95063e021800301ca18a40c7831b03c214042b482db19564c8c68e86b513ee213c3fc81030b7e3b847678e5116c2138473445018d721fe40f082db06361d3c280926f06724e720f0d2c9031f18a407281e105b60c6c0c793930fee48343fc87630e9e0b1428088b513ee074c15f822d068a33ac5b08d09049633fa280c34f22da31e45b08297187a436c64641e1831e0c6c2668cfd0c6a14020c7c0e50a5215042db85330c6218a4921852d03c22e0c1b5818e8a834e4c3fc874f0fee14cc2db92430a5a22d439292ac8a6718c43148b268a530c6c2669237063614064c684ed8ad63a8a18dc0e5000640dc317815d03a618a44fb8c6c82bb057404884ed063634f482480e5012213b418d8be9063602442768e0302ba0244276831b1a7a14046348007272613f466d4501a1320d8408181150a02374c6ef8e951bd605f47314501820604547748dd2863703940488bd30d1e18ac18d8501000e13b404886b522e613f4688450189da05740488d7a89fb1fe43a78763037501de03b82b889db0394276862f1b0513b6317831b000e05749c987f90e9e1d8c31482db1a8206ec66f4427822a0bc42e4916e87cb1d643a785c524450c6e0ae8042850f304456688271921080e25a882082bb057404882870672080a143c003050e0c6c31783391552207c1928c6e86374e4c3fc874f0c5218bc19c80e5064a0c6a143c42701ca057448480e527261fdc3178287241a0b245f38b6107c9109e19c83250006109c072809109da3d6c7df850118e913b6314862f1a3e4e4c3fc874f0635109e072815d012240dc60881a314910576192815c850f18c43178aee82bb0a1c2138953226e0574a4d42878592109c15f904f25c60ce42be8286898f143403c850b111a048a255cbf724de31d2243c5b709f909e62b0827888cf00b426343a989560ea205dc4ed017511964e8926082f71af4925817a87f71a841fd443589d21fd2214c05d08690fe62d583f8884f02446ff42038f36109c0d18202884f068c56c438b81660e2a1f2cbe50497262c919855c820b18d47a640df81be5052005c6870d7a228427592f91fd6002a048cfb900e901de026824a80eb119410a881d000614a404880750a9e01dc1d681051bf6381c6cb83e920164be46f841058c5636240d48e7880ef3934359854f0ffe1c8c03b8dfb0352351203bc62b1d16373c8ff8e7880eb02442948465042a207426282fb01ca000c2ea8e4d0d661ffc39587230ff21d8c3a783ad020a382c6718bef1bce381c6a28d97272e15d416985a7084e0fa408680750bd601dc2144105a7ca0eb472686b30ffe1c8c3fc874f090e18ac7288e8b1b9e347421383e90aea12d42338103020a3a541f291e48123062c072881d000614a47268465042a515c2e886b30fee1e9c3ff872b0ff21d8c048856110ee05942a0944c81230ffc048856d0a650246048862b0c662ddca048b828adb18b45a9906516b514ce7028ded2812378a294c18b01ca131440e8465042a059c294945682cf15940b385328a9f38fc0d48d60855f0abc6ae454186b62d7c74b92130c360b6a26cc4e1221111960c5846489a304ec2e8446581ca1f1a022c20f00890e6e27483c109a206e61e983c1037105d62328e9525f20e6c0ba406589b2019229cc6870ba219dc364452b89d23b8403c852a8a673ba44bf84e90a57287c26881228a471d3c97f40ab894a02aa287c1150a033cdc79886b289b3287c0ba44c5903a010a18dc2db18da209c552419d8df225e2049c093033a0fa418d44c1960e22d4576424b89022d74059824a88bf2c443198c68887f157c2ab44198f820e920f0c1e11715102667084471a010fd626087b687d72b242238aa687a3350c6c384471ad50e960e183a4879737642238e2e8687040c2044335866a321c34e8ca4866b1a7c3508e4a863f39c40d48d7c81c3038426c405180a20ae2061c0c30ca5039618f80e486670f442e9429b898a08aa132c7a90a4108d69f98900815f02bc03e41f191ce3a1a008c3f5083a00420f5c8070f8216d207bc03101ee03c429a41dda13a3fe484690750ffa4282072c0e503d607c42e8867710be08d414d40e5866a0cbc02191e1065e0cd40f581f1008622cc2e885ad10be17541bb833303ba039407691db23a6106420e823d208107ae19781eb066a117a0f5c265065e0ddc19983350d1610fc1e581eb06a20b0c13d92e31ece0fac90a844c84cb0cbc19a8043068606a4197833504c90d5e1ab8833114513f68ce915887970cbc0218335013108d60f88cf70d160d447f18fe125ee0f2c33e8671057208d424044ef9b9a36542238db484cb010c13244b18c5e2aa216cc4b10b190ad616c82b5200d138e74884a10c9d105620a903b083a473220ac423082a40f2262c04b047a21ea257c4af06d60d8465844af985e0d6c622437386e62e6a254c6291d1110668e991d70832476a247c6291ccd0d5e6868d7706ae3262049c48f0125125e34d86cf149a2042247cb5706d630cc65a4217842e1942240ca0f04e5117e02188b288b7338c04a8b2a88b321843b844558086026221fc32f008510ce0d181a11ae9109656981a9150d08c635e823081bb037413d442184da3c6220fc62f153d0f6e2618a82846708cc57143a795c618ac5534385a75a39821bec62f1bf5) (ReplayFast.packedGroup 6 0x186c072800302ab143c5da411f8ad2047a051c0a31a1609bc66580e5176a055461b86950336341c30586b30ff21d3c8c192ff0b4d066e07282f91769055613781551f8e09bc4a6843c82ab028c685800704de332c683815519e215ec91d415584de028c68585b1120a51a423383be814709bc22980a302930cfc536414788ca114c30d925f19e102b60728bb4814733c42328ccb251a51a461b80a31a0e0fa40728bb5015a1d3441340ad99e230dc3ab87a707f60cec1ab40a384163ee2037d28d1a1501b6001837280970c946be4049928a29ba023c62914e100ce32684d709a626f403e804900360a7a008c0110abe3bf400880ad0096011c2af8033005a4052019c0110abe02b402580470aaa1604a0e8669080e00cc32b86510a0e0a8c0ba806f00da00649269465044e3c62036d2fd00da0c74018406f831602b41ff4047a0ce011a036c5d50b9e16b41df4005a3aa46dc82091d32316124c002404b89d60e72023c0110abe02b49ba91770b35004622d806d0c8a06cc036928d00da066c2e880a30b1a02b40e4814900de4c9414a814707ae0e34023801108a61ac4025845b0b6e0394234821702aa183c3ea877f037a107480090050f223fea0dec3e1037a0fcc62e813106cd05562ee83e903f63ffc0aa81bc842f02bc20e90011ffe1774150414980da066c2e886450292072694682168293163403680a3009601bc22980ad264a051c0a48645008e0044057841d0392184455f85dd205107262c6806d014602b41228147a49a114c0a34149802202b4036806f0c8a05241f481c9048b040c0258fa48293163408180ad00de012c7d281bc808f00440cd8295015a028c992806d08a601bc025858d08b61a1c1d5864505ae018c0a482b5008e0c3412282d523ed0c361f481c885ab146c8924149a49a114c0a486a7061d011e15a8ac10c562a72008c06d08a61634008864509c647b2008c06d0c8a01b4051845300de012c2c6845b015a138c16b806305aa49340728599008e0c341c292b500210b5e037845b01ca11a216ac06d08a6163427190ec8543392471a84471bc109165488a97088e2a2a0cdd25500d9028e750806d88b6167419a80ad054212a403783eb01ca012c093806d1f4a0684965847307a209143c280a280db116c2c6806f054212a405683eb01ca049c13085830b1e14540cd82d500da43da16ac3cb05aa111c5f6832b08110b5616d832b1a3501b624a805b010e37bc7338c0d1b6a17fc70b8579088a01b428987bb05aa0b5a2c1c06f0542039413081270096400a254c0ad0b7a0a84072806f0096116c25481b3024e098480044a9815a116c03780e5054216f41d381570366049c87843eb87d62b8a150c0ad012207bc072806f08b60a84234c1b3024d0cd622d81b28543000c037845b0b3215942c190f880df01bc14a845b0b1a00742d5826d2136166400c8565009602b415085d5290a11a2150c1f300dd0a56a1a85d080df0a542e780ad08b616642b2858d008e027c02580e500de058c9658244852b116c2cc80ad0aca1634a32804b0b4219c42d685ab0b9a49841368f192136039419c8329008631846d18db517be0cd4254404b8b1a116c0568687044e17442ea86770cfe19c402581b305290a3614680950541163622d84d30b39160e07282a688b7116c31080b90b19116e0568453031647842c186510cae135c31985030c6a02b40c580a325fa09242b5800302f2263422d4633815a062c22c4583815a062c2c1845900650b6616c93d70ca9116e85a91b308b518869ea93d709f111fe2d685d286c7021c249842e817702ec1b1412ba88e04aa0fdd0bf0bba42e20f3c2db03ce0b6c0c5847e805f00bc00e81fa8c3f0aa431a8f788c3b05b49c4452786b6149a30dd37f16ca062c70d42178fca0a8c10b442f8f2610bc3a14613a70e195a308d3511571181e07281228bf718442fd8612899f103c32943db9df63be43644385899e27820cec38507b5054e0a9819c8953137c08a909e86e70dcc0c584a91cfd18167ad818f04c117fe70b8def075e36d2205c5710f562c2215ec0e505b5030625180c0816b104405a93e5081612840168149057917f60729036894f006c25345fb800e063a2fcc53d0b0d15062a08afe8bef4d0c02145ef8d360c0c9ff927a841716ac351820a8bd31e7c3a78426815f02bc5a18fc3031636aa057c62d1b59005e00b80ae83771d143a581ba8b971ad49c985ca8bb33744698835b19a5172e3488dca8b873b5458a45bda2ee110489745bb9b92374431b8dcc89871b1c8414385829e130c0d18d7080a3015c02842ad870a0ab4723426d9ec209b43274421884209a22dcc65d080d103620086a91e3d0016067828100090e161568384816702cc48840b5881a102c05a89228a6714cc205407599ee01d22d8c03f00e9169e39880748b4b4d2c178410982ba0422293c00724250e8674381f10742344a170c52700620b84966810083b716bc0ed45978cfa286c27b457d943e3d92080c2e502010476763811d13d10e6e31b82da8637045475c831a80171af497c800b0735061e0c380908af72d649f285ce8adb308408a8e288a9f04547174541822a2db2299ca1f1fa1056e50f815a809f013c998452989ba1a7437641cd839a1202080c4f5020106d6279803080b303941e1875f13e228340da80588a03))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab4274868900a2144435f805511f2026c026801d016622f42404055820e04b2028c18b0026201c028809e809b062c04486ad002613a434488f903d601341c4809a809b022447c818b0d5a004c2748689082601f400e809a8017013403b8089001623e4009818b00aa02da083c15d0679015602a8089001623e403b85b3028102de03385b480ef022400580550d5a1a2410b400b80aa002c27486bf0a15002e0098f210316022435684e90a6e3cec1cc84ad284a0f6400586bd02f650ac139829d07ea1622005c4e90d12002c0834055816e015406e401b803601da05bc18b25124be409580b70ad20812095c1430c0d037607280bb8016048a04dc5b5074a006e00d81cc811319fc0448fe925120ca404d409f858601f41b4409b813e0b7417282e302460bcc04d80b782ba113204fceff01130b9406e82e30a9a19fc356837b0176037417182e5016e02240188399077a13a404f86ad097614c205dc0dd05c60b9405b808900620ee41cc899b077a19ec0dc82dd02dd02de06e82e505ba02dc7748329024502de1718013057207bc171801305720b7417280b7011a00d416183b9038209da05bc01309d215a405d8713057202dc79440dd85c6004c028409b802613a404d860300a60ae2026c04d00262c1203ecf6701ba01f2084c3b91dfd04061758148815309140d18dbc805b050c17284e90d5a1efc28586bf11f200b42f68466805b13a428586bf02861a240b883de80331ab40a1801909ea14d40058101005a1efc21581090d121b0c0548c2709063d440954109828613d40b880190016040496683de805710b43df401982860064012802b0d0e042421683928213002c084832902860f140ae928d1f4a0e9a084c00b005a0064012802b0d0e1734170400b836a002c19480e5024e0f0c01281cb08a600ac97188dd021106d6107800b06521ab40a187bf01ca049c1e3802b11ba10ac89b83290d5a0b940a184f5001605c410780e5024e1a240128019005606d401684510749083e072800b0652049c1e1815d064a4a34061c4330849002e1078223064a083c005814305ca1ab4a39400b82861ab43df846700321f4c0728025005a13d401580f7095a0b9400589ef08a2133a005c6ad005a009400c802b01ee050c3df84ad08ce083c19482e5024e030c00580110b11030e00c87d309ea00b4012802b11ba2234228801304ee103c14e80c2841f0ca427a814305ca00b400c802500561ab407281270d1214243df80f70a5612b41928451081e083c11e8fce841f0394093852b02861ab43df802d004a006401580f7095a083c38642d5800e1ae20dac3fd0f7e06d429b4269895a1e32131c269143e049ca1284e904c509a616a8126827304e49f2826886a70f743ee4341829e04c41f480b52236122c87643358c52392218ec1151c590c3e72283a11cbd0bd600882f4861b074c03a42f98aea01ba16bc0e50291087e16b821f05f218b41e742f9a7962df216bcb7b0c5a51c210fc5710ade29cc10f42d589d23c7a11ac70709a6191411482350b390a860728340808f0a840238a6e8547001c35a42a1831628943168a70837b13ac3af8174806700cc2298645146a4a3419d8a3b144e288c517869d06c206f426688ec806700cc2b285b7053e0ba47db84c680670ba419d829f251a0b0c0b4865708a616dc1ea824507621a1441f837723a200cc25284b9082a12842f985b8853f0b0c7a54245848a2a5a137c6290259097e01f8090848b18b43148a29046f062c09640759f7201d208fc713023d085e2798358842b115c21a41338d4204ca09ec4a50279082e008812c81f3072407c812c83f750e432840f9a51a062c07c8f170baa074c0fd8215169907ee00185cb0ff21d3c9cb8cd10c5a2c6a07cc18b07fe03e42e681d3075a4a340c5931503f6082c10a800327f218b46684215a51a110a07cd28d03160ba47dc881d06a60ffc1e681fb01f20aa432b84770a71082e58d8a05168107ee6e8916d1b4903e60fd80f919a645b466340f981f21a5c1ad84fd1ef206dc2dd41fb9a6245b469141c9825a062c25f41b7800e4e4a096cccd036e04b40e48d2b03422a541968c5b087237140e48d2b0376205423a90ba83930cec096c2e912be258c6e28dc3025a1a3c00386b527f2429440081d302061cf40ae8f9108c615a47708fa1015e36e49968ca30ae20a44248836d21224b920dec64f0c3e195a0dbc0e517b106ce12f86510156195a0cdc50f0c3505560f787b482933d140c58147868e2bda056c183216901be137806f01ca2ed49fd80a3015a342c0a38148815b028c056807503de06f2056c06f033630da037c06f015a186c0728bb502aa34140d985e90ff105560aa80a3212608da0aac0071a0e1a4435a87f90e9e02b430d80e5176a05540e9811505e105560728bb5015a186c051815519ee17a4682415599b202444e240ad815a055413741b3800e4e4c686415581464a34685800701ca2ed499582151a0e074c34885a4815b03945da80a3120a02b4682811d036d02b608180a313e2271a051c1c90146342c30d8ccb015a341c30580e502a902b605181b30c3609bc78b83ad1fb202b20e4c33f04de06cc051861b14da03945da81111fae0eb47f181bd964618b468441b3815a028c30d811503a606cc68580a30c3609bc2ea83ad25864a349fd41b38146) (ReplayFast.packedGroup 6 0x21c04080030122175423887d72161015e009805500ae06dc07288c5007a020c04289211f9641ac3b281d30ea22074a448077133a075c5b0888a80af00f402b8087010202140c592a925fa02341249097121a46ba046c0030025015e009818f00aa015a03bc01300aa06dc4fe405791be1a5400186b50025015601e80550ff21d8c072807700ad01f6315897c80ef1d8c314804c80af3f4c45840558ff21ec438b8083010e020402b801100de03944488055069e248476088ff132a23ea02bc0e50ff21d8c7e58083010a0d241aa878510ba18b4026405590c618b448a404d85b63f2c48a403d81ca225c0428083007a41ac479403d83a600f449f8629128d00f604d80e5112e004c8b6803f1259004e009803d00ae20ac0728897009a015438c8751104e4a344664055802600f402b882b01ca225c040810d01060612009c055002601340d0833f1031015e19f804c80ab013419f81a10c5a213200ec7612745004e02b804d007a020c043808100aa27544a88013133a31043dc871d03423a7442c83371189004e026801300aa27b402b89d500ce020c04380810aca00744db84e10a921ee438e81850206023202ac01300ae013401e8083010e015449d89bb00ee186c03e87190e2a1d6c3d7854b0a8e15247de89a30ad6196c33186a5001614d446d812f1dd501f600980550106020402b8185020601dc30d807d13b618a44f1407d823e25dc31589e280ef00f427d807680ab015c041808700fa1f7c39c80b5002201542a3856b0c5218ac751897c80ab015c02a407d809a015c04f807d016b020c04389c91882151c09b899080fb021c03e409f809a021c04287b90e96027c01e8083010a251c74b891480fb021404f4013807a004c0d48950802703940d4801300ae00f404180870102225c49a8ec10f721c7474e892d128e0134033803d0c561e544934057816a248405a806700fa02dc4f68e950206015c462837502e902de05a80830102267405d87690e363a7405b407d835201f205dcfcb016a02de07288c480fb00f4041808101ca02da009c351002606a4026803d112e23cc4988fcb0e9620540d18a15201a20ac196807c816f225c7e587690e363a7449692f1030902d6126804d007a02d44a381a913c600442af814d1dfa27cc16d81a1067e00ca05ac04d007a020c04280b5016e02ec479889706920d14191807c8177020c0428e97112218ac4ff88f6816f02d47e580b70c52241a05bc0b51f9600f44798011035201ba05ac04d010e02143b3872f013f418432282668137251c3158926809b00f44a5804d0352279a046c565291e0de47cd89ef03f216640bb83e68113044430d407d919a0d6c46340778106021c042893b137601bc30d90a71d2d00f619d803c80cf4b3429d4051821e079a01ec03d009b01343148a10809b00444fc403d86762874028803d0676019c4298331117e273c04180871d821ee43a5804c80cf068c01e40579db63f2a02ac629137d014619d805101ca22fa028c051110e18b4508405180a22d844cb40518106020474e871526b201367e5891a807b0cec4f340358c5e34da018c0e5178500b61f1878e8057048405a911a804f079c2ba8046804b0be40a4401b8022115c00d81af1d4628b4005828e803b004c14b80171d5e051200bc0170016114c150801d1216002c01288c1002e05cc274840d1d2a12ec590930b08020b3c8274025804a242c00982c50e8244dc0738f02804b114c005801d078e242c012401d802e00740058026803b08fc1618eff003a005c00582c7226e03a40d980a0803b0b0c4858eff0016005c00e802788a60a8200ec01304f60e2c5ae40178672005c19f8fe31216006e0058024802f242c00e801b078e13a45f5801700261a240e6815d0d4a113200ec3b9078e004c00e8c03011a086a00ec01b0772142400e813f1f390096021844c8037002c00b801b077213a45f58689004a070c01885f1027e00ac0b14025837a009409f811902f251ba012c00b002e006c1dc803480370ee41e384e9004e00940c08171003600b41178042803713a4344801a805b1a944fd401b874a039417340179216002c35e86bf047e4c9401e83770672002c48586bd0d7e08fc992803d06ee02fc33784e90cf619dc22e840d2852526a005c4e90d5a02240c5800b0652005c00d8057005a19dc06e845c805b002c344808903160ca400b801b0d5a13a40e1841902e2050c2ca801301ca023200dc23f1dfe1afc02988f9009a13a40958170802f005c194800b03164a2404486ad09d21a24192801b074a106422b80e502b60b0c0fd401b81ca059c00c80070185006611383aa802f002c0f6801700260a5c27480890d12005c4d5818b07b20ca400580190c0e088c016401989d2022434480171356062c1ec8efe802f002c00b86770d5a086430040178d7e13a420184050a160ca400c8029002e0eaa00cc0e50d7a00642c484e900161afc976867701121ab422e81e301ed0066274800b0d7e4bb419480bb1dd1002e194800b003213a400d850b00f2037200dc00b0032242c356801309d21a2435f801a809b039468c40199216062c04486ad002613a43448ee102123bfc1c386bf079200647908365013500760098eff07923c84018400b8016004c033400b801613a400e86030026027a00ec0130112002c774818b2512)) (q (ReplayFast.packedGroup 6 0x50612d8152825b019c32b412b8d0e1a1434489e51c4d01f6033807d1d923afc1278ec4820317741b940f99de6177477340c39f6602be2118fde80cf1a1c34286890d1602bc11480f90186049c0338ef681871b0c36286890d163acc0ab80c281f33f7c3428055000e0b243f940ed8b8a0c7a036c5dd00d9030e09383da815f0b2419482c30d0a1a1c22a409b815e191404d40af815e04b406186291b8d030e061833b0135030e04d8005025a17f407c810101da026c0028169025a18d43148c5f12d2030c69741019b9e02bc13740f9a51a026a076c09b000a10e2061c36105a21a5c2d18e9b15e2203c40881d903aa17143a787ed0eb61dec2f3926f01d6508c1ca81510a32062408040b78a2e030a057c005013703b4057820b0136063a057c0b7015e04ac17d80e5028218b407c8aec828303e416d412b81da04b40018043065e072434a86b507fe1fe43a7812b0c5a0b6c09bc82513ed04ae57684c1244649bc5a081d302063f1c2d340b7846e02be076818f01ca0b543fc87f71002483439e835d08c60fb431489691b76373c16d85e91b42002c0578ca30ae22c240cf859309220a440d380b681db1bbc0c580ec820f07cc08340f5848203d2091c33900a900be01783528243209c61c4109800605740e989f704763272002c0050022114c0849383287a13e2002c00504461ed2002c6570c8a498433885cf24361ed41138453067e4a34328814b133e1104252942902aa1f5c10c86b10b6e077400282b10242104430a903920a20d8c825412188a60cfc94686510c8a052c00894170f6a195c11392610ce2173c220921b01ca19cca0a847721ca15540938fa5048a2734a3a4005800a476a08fc74f2911042605c858a81934e5c0644091866a39040c5809081bb42ec3c1849d06c20b443aa87450dca0e0c911925101a6063406e409196ea18b4724407ba56601ec7e281ef1a9901ee08f861b1aaa01ec2b88d470ade35242b581211aa604247e280431a9a1ab40488cf70ac63aa42a88f1c80f704841618d530212353c6aa8697023e186c03d839682433f146a68d5102aa4ac208fc0111fa904266a892b10c52064206fc5d10022089406f8612820f0ccc0484013802610ba080c0130fc503de00986fe81ab004c06a40f3802610a2074c01325c1039e00983f081bb004c7b540c3802607d205fc013143102f60098e9e8177004c4ef40b78026071a05ac0130e0902a60099326813f004c987409b81ca40dc17a809b03ae1dbc77a83251f2618a431a8cd10a4e34ba04dc0e501361fe416a409b8e9e40dc314939719a1023626e85711095021e3168c8c810b02140d181a11ac5021653e81a91589020e8b68e1481031ad43fc874f01060bc41a1808081071ad43fc874f272e45b4672408180061ad43fc874f272e33fc3158cd680ff07bc03a402b808a39ac0158db700fe11947308bcd010901fe0408e18808b020c03f8b87008a18c47304045805636dc4eb916d1c320114086811d15950116043800313ee323c0158db705e21d1440186b50d223fcc0228e64810f00ac1868db680ff01fc8b68e1880ff01fc73080871be218ac7344087805636dc4eb83c703b6165c3af405980b2057203fc6b1005636dc03f8e190c5e37c43cb8087159500ae015808d067e39aa046c09b011a2e1a04dc62d1cd102360728c0f005645b470c882d03de061a015c02b1cd603945658c0f010f043440f8c8f000e11ac681402b9596114c71c802b1c320394607928d0642323a015c02b1cb6068c565402b88a619149468e391cca0fa45658c8f026200aa040c08100ff01fc73540858c5e37c203fc4fb0d62039403f40818102020e0728c0e8103114c946833f1c72323c1908aca80ff38646078115211639aa03ec07d04aa096c7b6407d9e6a094479c40778bae17ea033c261000e181202bc14927f6040202ac23315c6062c1af404d95c600441af403d844e0bdc50f84890022005409382110b9e4be401e85ab0ce208543ee403d963216ac1138421028208742c391fb23e6000c2774015844e08e417b81270a121734253801100a6048c079868909121d2450f93fd007a0f1c2e683cd03de089c111821909ee02f434482790b0e013418c82a1002a3c0c99b82cb03ba000c1469475015101362c380bd0d1214cc35782fb064a09fc15881dd283e000c14694750bb100f61e383cd0d121aa423382a1053212f2009c0130c5200f43fc8054807b03943b1804c802700f400989f3002206a44f140138026000c02b87db0ff61ae202bc05704ce019c03e8013007a0dfc02185ab1f72084c0098003010e0214913918f235d019e009803d06fe010c02b826700fe020c043808500ee168432c865f0cc20a8c3fc874f0ec61ec404086871f72019c0e98295037e15242c2834b05d602340f48890811b03944534081807a02144fe9405120d01de009803d06fe010c02b8267010e0214313863500ee27f404087f9036d020601e8083010a1d8c74b890680ef004c01e837f0bed015e01e8087010a41844fe8011035227b202ac01300061ae201ec01300aa00f4001807700ae42cc46f4077802601540c78629036e285a02bc01300aa06dc4fe803d8026000c01e92a9031601dc7818081010a015c1498cef212d015e01e8f032552129497e818b00ae021c04281bf08c209248d740778026) (q (ReplayFast.packedGroup 6 0x1f404287f90e9e0a1c1688695031e02143fb87570dae200439e920d0ff21ec4041856f28f6262c2ae930706de124406a81d102fa3b042a2861909ce113a040c18f00da02143fc874f010215d47df8c388103063c04280810ff1021694288a8810301b40c783390e9e020c04087f72509020604082070e4a020a040c121008d01f60c78fbf194204a461c407780da026c03b808102ba074c0c7807d02ba074c0c792850ff21d3c8c29223192231a463a84b716c215740154081831e01dc036832f0672020c94280810ff21d3c14340839942207c56e4081810600ac1a78b61031e3d6c47192850ff21d3c3cf84ab136602040154083a50a1fdc906855d0406262a040c00d087501f689d8ca080ef0d3c036818f065e000c03e8ca105a21a544fb934103a6040c2b6807702b901f60068003069e01b40c7832f00fa485c118802b01024e4c47087f90e9e1d8c30e81031f3603d2040c00d00da0d3c03e82310056159c91f92cd031e000c61c816d1e5d01f60c7810880db0cbc0c78af9065e063c610800305b64e4c3fb920d00da052400682c9069e3084125862b005610ec5f4406d865e000c0c78c2117520b148b99391020a2eda02cd39310061d543fb920d0ff21d8c81090ad1f2e4e8c29381930516034c24e8f5e809b095c1a2402b805601f419f802b00b20204026806d000a2b1a036c63100b203940f3802b0102013451892e3006501161d9809a80570114043808500da0b5401584fd013e020c16a87f90bd23392036c007010a0114036850f00f5021e0408011010d021604080e5010a03940368bc5005602040c782d50fee18bc9068be5099a159c5d993d31f2d01160728081008a063c16a80070ff202940ae81d327a21d3c3e683f705d6040c33081e106f102960408097899a523a022c08101ca02140408011010e0b54401806d1aca33ec0dd8044810b004460440598342021404b809b01ca02040368bc5021a027c0438d6505aa18c43fc8b350bd20fdc03d81d300b1025e0368097034202940028d64814b01b407281a1178a04340528b35010a026c040809703ae0bc43a984530e66355c4d7847d00f50296042809b25c6020204bc06d0149021604b806d010a02960d08d6a810b02140d0808100da00446b240858d1a0214086806d0c1a06c40d08cb6813f0044040409783420214086806d0c8a359c229928d1aae0d04625408581ca01b40d08bc48103020403680848117034c04f4081867e01b40458d6b00da03945e2916d00f6010c6b480030c5618b43148d39166a35940058fc70b6202940e98080811701b407281a90292396402182d5005613f4037408780da00dc0c78c8a80db0c94036407d80fa402203bd2171f3501b603b806d010e063c6458003005627dc9c9809703a61fe415f8763045a022a04bcb7f005627dc9c987f904ae1d8c045c34519f5021e03b833b1cbe0cec247407780ee0cec03ec18b170901de036818b000604dc0438b0e80db039419d8c0d031e30240c5834715e9019e67b84cb21260f140df80c702d5016e5e98d831c0500de17d8042805f039461040298e3e1c0c05a80bf00be0c02009c0d3031a027a006c0e7001a00a40098067044203147b18fdf0cd6199c3428fc10c020402006c02f0026016c03386c5006e09ec19c822101ae3ca4126815f029e00a436186870d0a3e3c7a38fdf1e1a3d8c0068fa30a061664076405b844e004a01bc01326f2004c01781610052016c03e806d1e8e004c0178161005204ac02d86850d16075c1948339179e259c01b406d80ce3b8c776825b20d9016e34286890d16150477b402f8052004c03386850d121a2c1138f6704c200bc110829b00ce1b1413d86c30d0e1a141ed8ee31dda3bc483685c704b62e5201bc0671f460e047c7402f80261a243458161024d00a60018fde802700a402d80670d8619b432b87eb00260bbc2ad401380ce016c38386512616004a014c01300ce00bc2a982d9002600bc01486670cda082429b402f805219ac33380770c021a140178ea51d3201b4759402f8d8a016c01480770026022c20880670d861a1c344868b012e04b426a84cb018209f411580cb049a112401784e5006e3b9c1ed80f90581025e0338657005219ac33380770c0202bc0338685012e3e1c7ca806d1e9d025e02d84d3002650f428a802900ee033c04b8f591eaa0c9c7ae40af806e00ec2248ef0812f016c26584110d0e09d41268dfe80ef016c09684d309aa004c25180670d8617d412340299d5a016c096842b00ce194402d84d500263ecc7c78fdf012e00a437885030285016e756801300ce1a1c344805b00ee3e3c7d983d510aa0e641db84631dae094c96e8f0d1dee05047a34077815e026a02dcfc100ee026a009cead0026026c02d8fc100ef10747ef405b8026026c75680c3002604b4343868907aa11e41cc82531dae060c77b402f80ce3e3a009c077005e3ab402d80671fba3e3c7d18fc10932004a073c0670ca101de7ef8077025900be096802f1fbe01de0338651054a00a4189402f9f4604b42158fb31fbe019c7c78ead007604b40a28fdd0332199c33685350996134c20886c30d0e1a2434580cf0506025c15980e70de2093424a870100ee00bc1888f410aaa171c1564145825a3ab426a80670ca210ac7d980671f1e3f7c0148097071e1bc40a1c8a51f45) (ReplayFast.packedGroup 6 0xbc96a8049001a039401b8c7500b60b52024c00d008200bc07280951eb64a143fc8049278a05740e9806c80930c9401e4041818e02bc0c5804106520122020c339015e01fc0068d4d029e0ca400680af00fe38a4017804118e902be061802f015e0bec26281d32275030e06480c7064a01ec06181a90c35032625980c7a2da00ba061c011015f0394236402f805a00bc0729242805f0394006802d005e030c5e48043015e45ca061c309005d02be05784cd01862eda057c00d01ca2d52016c18b01ca00b40088325015e0522016c0e5005a470a017c0e505b64c24006818b005d031603f803c816b003415d405b801a38a403d805b17ed02be16d862d015d02a6210809a8147003c01e405b89fa33a202cc003001a45cc02d93f9022500b6033803c801b18bc016800d208500b62fe800d031e05742ac82d4801b18a401685630d7a17f40c782d50ff2200c0548059001617a40068e3080b317f431480a3005a063c16a87f90e9e001c054824d19ea26b428793971c1e07545b0803100b23942051c18f05aa1fe43cf80c50136415401685630d7a17f43fb87a70e9e200c05480b50c520034063810307ee15d417681d30cc62d8458e8cbf1a2e06a494884ed0145003667581bb001a01ea063ce95005902d605a86291a3902d6314818f05aa1fe4062809b0f3e41540c782d50ff21d3c2fe8575020600b474a8e30805b17f40c782d50ff21d3c3fb802b005a4e5c06385bf0169031e01680c7031e02a400585fd05aa200c06481bb0c520c946ae40c9831e02a40058674818f063c16a87f90e9e17f401685750f3e031404d802b271e04340638329156d031e0c782d50ff217f4016802b0e9e15d4086879f018a026c9c788030b6e06ec03d833901c500b6054818f05aa031c005802b018a026c231862919ea00b468e40c7831e0b543fc879f018a026c015938f0c5233aa062c4cb1ea202a2061c2d510061d549d192e70a4d02a60548325031d03062aa802a817f065401540b58d261362057c1a915d502a62db818f05aa200c07292430c5218c42db844b173e06ec593402d8fee1e9c90687f90f624cf42b9802d05224a82016c4e1086e4a440168542813f0bec25785e4812b238c610404b8092003c22f401d875e026a00dc01d003635f404a83390095007600e80a900a9007600d83391af9006e04a837f063e344c00d802b06fe3a1c04f816d172a007412e8fe680e312344cc401b86fe3a1c68981f10036391418f869901ca307c0dd88150da215ac057843f02ca01c2057cc1f0376205436782d309b6199430b8e828037006c9dd4071813a106ca408e2680370dfc68981f1012a0dfc00d841b02ca516418f401b86fe040c08a8e27035239c400d8e95061d012e56d80af0096344c015810d0aea05b43a6875303421ebc38d8d7d00e239140fb9276809702bc56d810d1d0e344c2ba874d0e4a327c0d0804a815f2b6c0868e27015e1af42af8d130aea3ccc3a687531c8a4d6438d9459034205946be8cf91d3a003412c8b94815f2b6c0158d131c4e043419540a9834639c2052c41b0aea05943a686e70aad027e015830f1afa0d6c00d8e2702da025404ec1150835007600e9020812b039460f40879952346c1b58e8e806b18bc55e40318f160014157878b010e357c01a803d05aa1fe43a780e5178600c453d818703a60d0c178408781ca2f0c0438d5e806b357c04a8d5901ca2f0c0c782d50ff21d3c3cf8035001e109c03d4035812a00d46ac409581ca2f0c6af803114f624cc08e8087a2da01ea018c0871ac24a143fc874f00f6043c3cf84ff0cc60bb40184087810e00f407280071786043488181d304be1e2a043c00f02ba010c0e982d50ff21d3c072932917850036006923e810b00343644083883601ba040c6a1060d01f601b8a5a80db0834885404f801a04fc2978500807b0124021881d009200f4072818b03a6013c00186b90ff21d3c0649286809f01f40e980490022000c35c87f90e9e039402b806d0b56010c02785cd031607cc9548f030592027425a84a510e250a4a0a92e5090a15ac1d48551044e0ac203ec1d30092004400186b90ff21d3c072805700da16ac021804f0fee48341649415049601de2b1802a80db0124008803d00061ae43fb920d0ff21e7c02180e50316041c2e885cf03ca4aa478181d3075a18d403b806d005612d400186b910021cf42c9856b08820eb403e913b1e1e470c18a84770aa901f600186b90ff21e7c02184b30a0a0ce415340778336051a036c47b0c36262c07e404f859a50ea01ec049007a25340f785b0807b010c024821100920ce440e81d301ca00f4036804f0346079a036d2a9096a3c0c31a834d072e15749cf918f0ad600ac36380fe809f44ec0e7403d903a074c954804f00221ac40a4806d15aa37ec5c7810d012a00f4836406d9d2601ba024c0490085010604287f7100648343ab8fbf2276010416886950dae1d54144836125563c4c06e93dd24a21274142818d0bbe07fc06980a901e64b5a024c32f00da0ce4024818f010a1fe43a78f5b211612aa024c33900da01240c78082809301f4040802b031e0ce403b806d250a1fe43fb874f0ec61e9c0438fbf2446040c774809f1fe215cc024409f96e6013467940878e9e063c103912c80fb063c19c806d00fa081c04d832f031e01b419c80810056)))) (q (q (ReplayFast.packedGroup 6 0xb456a81a11aed013e19f800a8087005c00393e507450016002802d0c3606a403d400580160cfc0218515000a00ce11a800a800b002c002804f00a62abc318803280a700b40d0807a809f00b4072807b009306840f340438016114c016800b00f6068419f8aaa807f114c005403da51a002a01bc089029100be312809a805b0cec0054023a39e474c04b90408037005c24580fb0a19005e00b856900ca002a00bc00b24c219cc00b800b24c21a8c7a889ef058605a405580a0802f002c003850b0486039419f857d002e4984351805b137a130a00bc00b044e4984351805a802b0014005c03d006e00bc0054011808202a2006c4dd0d321b72005c00b005a0034005c0370316021c174800b00ce02b40088077003618b402c8049014a047c407801501323ee495e8f16802b18dc2eb807d25b23a6c2b580a324fe0302008c01100ea0122008c0ad010e004403a80590636015a005c011002a006c31680e5031600fc02c80430016015a00ac32f003618b401e80490086016401f80a50269002e08a8135035201fa003c00708a600da003c0151dfe0f4ca3480151e0a3ba40058453000e3b8401580170046173402986a922a6020c00580151dd251a4770802b00461afc27480070a6a14c40c0804e80a70054770800b1e0a3ba4a3483d30056001c22980170046173406f816300160054774946907a63b84015800708a63c1400b8023027e014c83d80b301c2280a029d46901720efa011cfb90ba209b42d783f9213607140414017854220742e680df00aa00aca348f03255212940018023010601ac15a94330109005622984e9002e014c04e80150a15027600b823f078204645048053031611641df405380a6002c2684053800e06040788317047e005e00580070a12005c02985d308fe19c42d785ab030217c408d826280a7005c0788509000e014c2e781810afd005e005813b0a12173a005c453001e005c0164007a51a001c504800b0059001e944800b000d021e072803e810b417c17e901a8007000c3228086800702740428003010e253401640a98056030204ec3cd006d021e054809d078e003c043409d815202741e6818b005902a605480c51f6e031c19d80c90196033c06a81a90676035419d84cb0c5e068c19f8a7681ab0354072833f029229fc16882fb104e1d343ab83571331035626580e5067e052420f82d106c2126c4cc802b0eb2148c28640cf8192031c26580a906fa0cfc06480c70996068c25840cb8152114c19d803101960cfc39f40cb88a60cec19f886a81930cec0548005067e0aea063c453000a031417d80a901ca0cfc11e833b018e032455e8add003e079c5408acd05a215c42f793991ef607f47ba40c9834606846b740c780320672062d28d067602a4062833f018e00140648c4f035a296a064c0a9018a0cfc0638019099618bc62281ad14ad031e0028c910032132c4b640c581524a34649833f14ba0cec0d68c508187040c05ac04100561432057c0e5179502a626980a9067e02a47db80e50aca004426684c68153004404ec0990032000a011c49f0045026e20885fa812f105c04d409587d2026a041c53d0b1100ae2b0802a80fb13c4015406b80d60e7a01fc01b0c5a18a401f818b000501d6316801a80db04e404d4035806a2a72032c0051bfd016e3ee80a88097020c0a44037806e006a01ec01b031600de3148002803700f4025807d0036025c01b404b8c5e000a01ec011006f02bc032401b806e01d400d81a900c9006e02582bd007a00dc03a835b003600ac0368095037602743d2816528b24a4c02d40af806e06a403a401b809601b401e803700ea0d6c0b6809d0579000e001801a815b000c94c405580060152052c0030a81028e00185c28133000c1b940958006153a043c00308990216001848680ff000c660407d8006382203ac0031b0d01b60018e2e80cb000c73b405b8006393a02cc00316d9015e0018b8c8097000c68d404980062ca2021c00316f100fe0018afe807b000c7474037800600dc19782db1a3600f4015803f021a048a01fc16d17f2106a006c003001900f600186bd006e0d3c0c580850ac6113201bc0030132000c8f080110006039416d802f0a9e38bc68d8e8f1cee00dc72783251952021c34d81a5005613c42b180a4806f000c09a8d1a805f0844016c00323c10066304809a801b062c22640078132000e017800702ba00fc02c800305be001c0ae802f0ad2015c26680d9005e001c0ae80e502b6000c755813d00ae3eec1b84007801a00b400380e500ae000c017801906e100b6017847d0079003602b8003005e00340168037009600b4194805a805b015c024923100860b543fc874f000e074c01680ad05e1016619480438006010a02bc05702ba07bc0e980e500b1016e006805a80af015c017856900ca0124001859f016901962668049001a015c02dc0030575015e017832901450126108802e808313ac0154003864a00bc01e8003014608bc02081cb1bfd000e117803d0092000c01783c71e0227441dd80f10429000e1178049005e00f408e8391005e00f402480030d661fe43a7807503a60f1c051804101ca4aa40328057096a488410f92e48093010401780a31bfd0106192802f018a028c072815d03a60162017c02f031602ba017c041005e0034024805b155e01f4003850e80b7) (q (ReplayFast.packedGroup 6 0x13c0058019007e007c01180210035008e723801300610086088869f05a2137409880d10e221d643d481591332020428f8521019a0fbc05e936100e600e401d93b121ad007e000869f05a22abc56e80831082007c55e8011266642ec24b80c109ba203c40881ff27821d3c3ad87790b52178493781330a3a045c08580d30aee03a200cc0190002002c00b8015009e2b7404180112176203c3a780688033000400b80150016006400dc07b002638a200cc00b002e005400c801b007e391a00dc00b002e004c00480198d3e0b4426e8131012a03441324017807a005404b8065009e0492009c0110041002e005804f0091003e01f80328017002c02d80150c6201da005c00b029206ac0b480750c6a102c004400b8002005403b81ab00a2003c00592e300320154016400f800201ec02283b50992021a005c0010b6e013c0f3807b25c60a7c09383d5021e43aa003c36124de1d343a7920d0eae1dd485d878328460e0c008849d050a065c06980290c85000e0028001807a000c0118007000600042c7800b0bf202d4477800f01661b540278013002e020c3178084802f005c020802f0a15004e00081ad0002002c003858f0bf202d4009804f0206011c07280270e9a483471b80a88027000c0038001001e02cc01881ad009e00d2005c00300021b540038013029e006c012859100161c22012c0030047003c015401380021b54009804b0b21002e00b843100a5000e00380a3013a000c03682290cad000e051809d0086005c339850b0daa001c00191db012647b2000c001018a523c01180070aca166400580a30ce6027423780790126000c06d826b215605fc8ab402380020314a4780070146018c33988ef08de000c21882710027013c055400180aa0164003804d00261b5404884a10002018c012802280030394018806f18fe38fc0a480011d3606ec40a4059800e004ca4780151c7618c47a88b70809b001c00980b3001e0134a4789ca80a7029428540138026013636a804b802e028c339850b004b000c8ed40238df6008a005c0070fde02c40054013a91e0b5ca4786d505d2009400980530ae64762009d48f017e02d40b281030025009600385f90ad60ba402986990da2203c3a780c3004900be384822704520884216802e805702cc04f862f0159004e2c8804a802318d40b48015007a14b4000c00101ca0e6a000c01300c2178c2ed80010b460b4417d86970bae013436582ff00221fb43d485250011004602c84db000e00c400884e1005602bc02e911e809b004c1688697009a1d644078305007e00c402f85170da1017e0098001009a203c34b82d1007e00c42d189eb0e9a49bc17581030b9249ec2b986ed016a01ea026c00100261a5c16885a30fda1d3c937810300b2001c01884e10169004e030805f009a00042d182d10c7e190434b83610026508c09780d5011615ac3ba87ed09b6145c06480a10a690186026800105a218fc320807124a20f94030407180020b44038808900f6002402285a30a51022600080710032168c16886970bae001c01880950bd61f3c3f684db09c200ac05791ec80e3000431b8635248e18bc04440118062138426e807b016a004447791ed0a3244aa02ec8ef0169016603d84dd0011013631880018c6e000400a8098801300fc0184001802a0d841688635000249443ad877725290006168863f0c821a5c2ef80010eca1d443ad94230ee60022000c6970c8218fc000805f0bbe0164027805d009a011a02ec6970c8218fc000805f0bbe01641b082d10c6a013402e937300e1017601f8cf280b30b44175862327321fa43a6818d05564d6436e80ef0a2e02ec0d680f70a7e137c9c48ce9000e33ca004c36105a21d943a587630ea21df440a877524de03ac3c180b70705000631a8001002a05a402c400185a2190434b8361019601740008009014e1b5c311875b03be1ddc39489750705032e31a80cf019602841b082d10c7e190434b801324a2508c2ef812f01aa15ac04587750fda136c29a408b81160e0a067c2d10c7e190434b8635019d03560458f7a819f00541b0804f02d228cc43c80131331032e00a816916e5032631a80c9034200c2045c1890115004e372875b102a1ddc3688013070501862d182d106c21a5c18185ef031a1d743ad872b0eee17ac1c180610115032600a8031009e03940b481e7157a28bc0eb865105521fa2017d18b23b645d48db802f23a5025e01e80970b6e14b204bc04f007a18a43178a5f18da025c14f81ad192903061008285092d01fe2d1803100fe01ec26e87ed0f8902e65178ff7153902be31d89810181027e04f80b918dd00b601680ae813f00b404f4093805a024a063c02d0339002e134800a803f00b400f40c5805a0d5a05cc02d095d018e031800a8167119400540ad805a235a055c02d107d02a6016870a814b3edc00540a3a4c2002a050c6a500150276351800a813700b46b84099805a35ea04bc02d18a500c6016803080f700b403d4089805a3502043c02d177d02160168a76810700b4540407f805a29fa03ec02d151101de0168bc880eb00b45e8406b805a2a0a033c02d18a101960168c4e80b700b45754059805a2cda02bc02d144d0156322800a805f0a042ee802f06150146005833f000a049c02890f48023002c01580410a160ee4003864504d20c440084053809e) (ReplayFast.packedGroup 3 0xc72008c0011c590016000801300220f540058127000a01140008005022a43a2009c001002200140098001009e049c7ad801107aa43a2009c001001a007402a82b6802301547d0800d009e031a004c00100f600340058055009e00f4035806706420022006c003003200340058017008a0b44289400d8032005c00580130006000400d803f0b461a7c168804f002201f403f800d25c61d3491280568023006c26e85a30d3e004426e82d1009e1fc43768a3b076a3fdc554401180224f049ec401b807e013c561803100222bc40eb862f0171004e01f8017009e002c00180210062004c00780a88033000400b8015007a))) (q (ReplayFast.packedGroup 2 0x5a003c055001a00540278ad68003005404d8e6d00160004003401181ca002c0088013007e024426e84ff0f4a1d14937803d194d006e0278ace8033025c00282d106c21a6c318862f017215c4047808d0b824e62003c007012d005e0728008801b0394006400581ca005402780048003000401b40138002) (q (ReplayFast.packedGroup 1 0x394002800f00060044000801a80070034001804f01ca002402a8ae08007004c00b80e5001600fc0038003009e0062004c1ad0011001e0038013835a) (ReplayFast.packedGroup 0 0x55001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35644 : (runProg 6 (evenMask 217) (s35644,get4 s35644 0) p35644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h92 h93 h108 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s35644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,Z6742,(R u1 Z3 1)⟩,⟨Z935,(R Z4695 u117 117),Z935,Z935⟩,⟨Z1799,Z5384,Z1799,Z1799⟩,⟨(R Z2663 u116 116),Z5741,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,Z6950,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z4832,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u118 118),Z5475,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),(R Z5856 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4392 u93 93),(R (R Z7184 u44 44) u108 108),Z436⟩,⟨(R Z1362 u28 28),(R Z5207 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5564 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3386,Z6184,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z657 14),Z4535,Z7569,(R u14 Z657 14)⟩,⟨(R u16 Z1614 16),Z5287,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2429,(R Z5643 u117 117),Z2429,Z2429⟩,⟨Z3644,Z6492,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3990,Z6800,(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4768,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1831,(R Z5407 u127 127),Z1831,Z1831⟩,⟨(R u54 Z2729 54),(R Z5773 u127 127),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z296,Z4276,(R (R Z7005 u44 44) u108 108),Z296⟩,⟨(R u71 Z1172 71),Z4853,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z5498 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z5996,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z486,(R (R Z4419 u93 93) u127 127),(R (R Z7279 u44 44) u108 108),Z486⟩,⟨(R u92 Z1423 92),(R Z5227 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2213 u44 44),Z5587,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3471,Z6264,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4594,Z7653,(R u16 (R u14 Z770 14) 16)⟩,⟨(R u65 Z1698 65),(R Z5312 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z5668 u117 117),Z2507,Z2507⟩,⟨Z3710,Z6584,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R (R Z6852 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1050,Z4787,Z1050,Z1050⟩,⟨Z1874,(R (R Z5430 u93 93) u127 127),Z1874,Z1874⟩,⟨Z2843,Z5802,Z2843,Z2843⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4308,Z7054,(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1220 84),(R Z4872 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2058,(R Z5519 u93 93),Z2058,Z2058⟩,⟨(R u126 Z3199 126),Z6048,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z529,Z4448,Z7340,Z529⟩,⟨(R u92 Z1443 92),Z5248,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2310,(R Z5604 u117 117),Z2310,Z2310⟩,⟨Z3525,Z6378,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),Z4628,(R (R Z7719 u44 44) u108 108),(R u65 Z843 65)⟩,⟨Z1746,Z5342,Z1746,Z1746⟩,⟨Z2570,(R Z5694 u117 117),Z2570,Z2570⟩,⟨Z3757,(R (R Z6638 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,Z6885,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z4812 u127 127),Z1104,Z1104⟩,⟨(R Z1923 u117 117),Z5452,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),(R Z5827 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4351,(R (R Z7124 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z4897 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5540 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,Z6108,Z3333,Z3333⟩⟩,⟨⟨(R u92 Z586 92),Z4490,(R (R Z7392 u44 44) u108 108),(R u92 Z586 92)⟩,⟨Z1560,(R Z5267 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z5624 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,Z6432,Z3589,Z3589⟩⟩,⟨⟨(R Z888 u20 20),(R Z4658 u117 117),(R (R Z7812 u44 44) u108 108),(R Z888 u20 20)⟩,⟨Z1765,(R Z5362 u127 127),Z1765,Z1765⟩,⟨Z2629,Z5720,Z2629,Z2629⟩,⟨Z3818,(R (R (R Z6696 u44 44) u108 108) u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,Z6755,(R u1 Z10 1)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨Z1814,Z5391,Z1814,Z1814⟩,⟨Z2669,(R Z5748 u117 117),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,Z6964,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4837 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z5480 u127 127),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5864 u117 117),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4400 u93 93),(R (R Z7223 u44 44) u108 108),(R u14 Z447 14)⟩,⟨(R Z1366 u28 28),Z5211,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2180,(R (R Z5568 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3424,Z6212,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4554,Z7599,(R u16 (R u7 Z710 7) 16)⟩,⟨(R u92 Z1643 92),Z5292,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5649 u117 117) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3656,Z6508,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,Z6812,(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4772,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1842 u44 44),(R (R Z5414 u117 117) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5778 u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4286,(R (R Z7018 u44 44) u108 108),(R u7 Z315 7)⟩,⟨Z1182,(R Z4858 u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z5504 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z6008,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z490,Z4429,(R (R Z7287 u44 44) u108 108),Z490⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5233 u93 93),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2230,Z5591,Z2230,Z2230⟩,⟨Z3491,Z6276,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4602,Z7667,(R u16 (R u14 Z774 14) 16)⟩,⟨(R u65 Z1704 65),Z5321,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z5673,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3718,(R Z6596 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,Z6863,(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4793,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1885,Z5434,Z1885,Z1885⟩,⟨(R u120 Z2858 120),(R Z5807 u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),Z7059,(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4881,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2067,(R Z5524 u93 93),Z2067,Z2067⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6058,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z543,Z4462,Z7363,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),Z5253,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5609,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,Z6392,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z851 65),(R Z4635 u117 117),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u65 Z851 65)⟩,⟨Z1753,Z5346,Z1753,Z1753⟩,⟨(R u54 Z2579 54),Z5700,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3762,Z6652,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4208,Z6894,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R Z4816 u93 93),Z1110,Z1110⟩,⟨Z1928,Z5458,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R (R Z7148 u44 44) u108 108),(R u1 Z392 1)⟩,⟨Z1288,(R Z5194 u93 93),Z1288,Z1288⟩,⟨(R u121 Z2112 121),(R Z5545 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z6120,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z605 14),(R Z4497 u117 117),Z7495,(R u14 Z605 14)⟩,⟨Z1565,Z5272,Z1565,Z1565⟩,⟨(R u126 Z2391 126),(R Z5628 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3595,(R Z6444 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z899,Z4668,(R (R Z7823 u44 44) u108 108),Z899⟩,⟨Z1773,Z5367,Z1773,Z1773⟩,⟨Z2635,Z5725,Z2635,Z2635⟩,⟨Z3830,(R Z6712 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z6762 u116 116),(R u1 Z17 1)⟩,⟨Z958,(R Z4715 u117 117),Z958,Z958⟩,⟨Z1818,Z5397,Z1818,Z1818⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5760 u127 127),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z247,(R Z4259 u93 93),Z6975,Z247⟩,⟨(R u7 Z1149 7),Z4841,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z5956,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,(R (R Z4405 u93 93) u117 117),Z7258,Z456⟩,⟨(R u92 Z1372 92),Z5216,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2187,(R (R Z5573 u93 93) u117 117),Z2187,Z2187⟩,⟨Z3433,Z6224,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R Z4575 u117 117),Z7615,(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2463 16),Z5658,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3670,(R (R Z6520 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,Z6820,(R u65 Z34 65)⟩,⟨Z1028,Z4776,Z1028,Z1028⟩,⟨Z1857,(R Z5421 u93 93),Z1857,Z1857⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4291,(R Z7025 u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4863,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),(R Z5510 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6020,Z3071,Z3071⟩⟩,⟨⟨Z503,Z4435,(R (R Z7316 u44 44) u108 108),Z503⟩,⟨(R u92 Z1432 92),Z5237,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2236 u108 108),Z5596,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3503,Z6292,Z3503,Z3503⟩⟩,⟨⟨(R u16 Z783 16),Z4614,(R (R Z7678 u44 44) u108 108),(R u16 Z783 16)⟩,⟨Z1724,(R Z5330 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z5680,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z6612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R (R Z6870 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1079,(R Z4798 u127 127),Z1079,Z1079⟩,⟨Z1895,Z5438,Z1895,Z1895⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z5813 u117 117) u127 127),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,Z7089,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z4885 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),(R (R Z5528 u93 93) u117 117),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6076,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4467 u127 127),Z7371,(R u16 Z547 16)⟩,⟨(R u126 Z1544 126),Z5258,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,(R Z5613 u117 117),Z2334,Z2334⟩,⟨Z3566,Z6408,Z3566,Z3566⟩⟩,⟨⟨Z859,Z4644,(R Z7774 u116 116),Z859⟩,⟨Z1757,(R Z5351 u127 127),Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5707 u127 127),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3787,Z6664,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z163,Z4212,Z6910,Z163⟩,⟨Z1119,(R (R Z4822 u93 93) u117 117),Z1119,Z1119⟩,⟨Z1951,Z5464,Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z5841,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4370 u93 93),(R (R Z7159 u44 44) u108 108),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5198,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5552 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,Z6138,Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4510 u127 127),(R (R Z7518 u44 44) u108 108),Z615⟩,⟨Z1574,Z5278,Z1574,Z1574⟩,⟨Z2407,Z5633,Z2407,Z2407⟩,⟨Z3613,Z6460,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z905 84),Z4675,(R (R Z7833 u44 44) u108 108),(R u84 Z905 84)⟩,⟨Z1787,Z5373,Z1787,Z1787⟩,⟨Z2655,(R Z5731 u127 127),Z2655,Z2655⟩,⟨Z3840,Z6719,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R (R Z6775 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4720 u117 117) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1824,(R Z5402 u127 127),Z1824,Z1824⟩,⟨(R u54 Z2722 54),(R Z5767 u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z289,Z4264,Z6983,Z289⟩,⟨(R u71 Z1165 71),(R Z4848 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z5493 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z5978,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z470,(R Z4414 u93 93),Z7272,Z470⟩,⟨Z1381,(R Z5222 u93 93),Z1381,Z1381⟩,⟨Z2204,(R (R Z5580 u93 93) u127 127),Z2204,Z2204⟩,⟨Z3454,Z6244,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),Z4584,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5303 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z5664,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3689,Z6532,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4014,(R (R Z6835 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1044,Z4782,Z1044,Z1044⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5425 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2838,(R Z5795 u127 127),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R Z4298 u117 117),Z7040,(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),Z4868,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2052,(R Z5514 u93 93),Z2052,Z2052⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6032,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z518,Z4442,(R (R Z7328 u44 44) u108 108),Z518⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5242,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2240 u108 108),Z5600,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3519,Z6358,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4622,(R (R Z7708 u44 44) u108 108),(R u1 Z823 1)⟩,⟨Z1740,(R (R Z5336 u93 93) u117 117),Z1740,Z1740⟩,⟨(R u54 Z2561 54),Z5687,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3741,(R Z6624 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4047 u127 127),(R (R Z6878 u44 44) u108 108),Z88⟩,⟨(R u54 Z1086 54),Z4803,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1919,Z5447,Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z5821,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R (R Z7103 u44 44) u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z4890 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,(R Z5535 u93 93),Z2078,Z2078⟩,⟨Z3321,(R (R Z6088 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4478,Z7383,(R (R Z570 u28 28) u44 44)⟩,⟨Z1555,Z5262,Z1555,Z1555⟩,⟨Z2345,Z5619,Z2345,Z2345⟩,⟨Z3574,Z6422,Z3574,Z3574⟩⟩,⟨⟨Z884,Z4650,(R (R Z7791 u44 44) u108 108),Z884⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨Z2619,Z5715,Z2619,Z2619⟩,⟨Z3800,(R Z6684 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4229,Z6923,(R u84 Z186 84)⟩,⟨(R Z1127 u118 118),Z4828,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,(R Z5469 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2959 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4380 u93 93),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u65 Z424 65)⟩,⟨Z1339,Z5202,Z1339,Z1339⟩,⟨(R u121 Z2128 121),(R Z5559 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R Z6162 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4528,Z7546,(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5283,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2423,Z5638,Z2423,Z2423⟩,⟨Z3619,Z6476,Z3619,Z3619⟩⟩,⟨⟨Z910,Z4687,(R (R (R Z7844 u44 44) u108 108) u116 116),Z910⟩,⟨Z1793,(R Z5378 u117 117),Z1793,Z1793⟩,⟨Z2659,Z5736,Z2659,Z2659⟩,⟨Z3859,(R (R Z6727 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R (R Z6744 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z4696 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,(R Z5386 u117 117),Z1805,Z1805⟩,⟨(R Z2664 u116 116),(R Z5742 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),Z6953,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z4833,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u118 118),Z5476,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2964 121),(R Z5858 u117 117),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,(R Z4394 u93 93),Z7209,Z440⟩,⟨(R Z1363 u28 28),(R Z5208 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5565 u93 93) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,Z6188,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4540 u117 117),Z7572,(R u16 (R u14 Z663 14) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2432,Z5645,Z2432,Z2432⟩,⟨Z3645,Z6500,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3992,(R (R Z6802 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4769,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1834,(R Z5408 u117 117),Z1834,Z1834⟩,⟨Z2731,Z5774,Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),Z4278,Z7009,(R Z297 u78 78)⟩,⟨(R u71 Z1174 71),Z4854,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R Z5499 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z6000,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4420 u93 93) u127 127),Z7280,(R Z487 u78 78)⟩,⟨(R u92 Z1424 92),(R Z5228 u93 93),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R Z2214 u44 44),Z5588,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3472,Z6268,Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4595,Z7654,(R u16 (R u14 Z771 14) 16)⟩,⟨(R u65 Z1700 65),(R Z5313 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5670,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R (R Z6586 u44 44) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,Z6855,(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),Z4789,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1876,Z5431,Z1876,Z1876⟩,⟨(R Z2848 u56 56),(R Z5803 u117 117),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z334,(R Z4310 u127 127),Z7055,Z334⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4875 u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 Z2059 120),(R (R Z5520 u93 93) u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3205 126),Z6052,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,Z4450,Z7346,Z535⟩,⟨Z1461,Z5249,Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z5606,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,Z6380,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),Z4630,Z7720,(R u65 Z845 65)⟩,⟨Z1749,Z5343,Z1749,Z1749⟩,⟨(R u54 Z2572 54),Z5696,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3758,(R (R Z6640 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4199 u93 93),Z6888,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z4813 u93 93),Z1105,Z1105⟩,⟨Z1924,(R Z5453 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z5828 u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4352,Z7138,(R Z386 u80 80)⟩,⟨(R u121 Z1276 121),(R Z4899 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),(R (R Z5541 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,Z6114,Z3337,Z3337⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4491,(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R Z594 u80 80) u108 108)⟩,⟨Z1562,Z5268,Z1562,Z1562⟩,⟨(R u126 Z2382 126),Z5625,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R (R Z6434 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u84 Z891 84),(R Z4659 u117 117),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u84 Z891 84)⟩,⟨Z1767,Z5363,Z1767,Z1767⟩,⟨Z2632,(R Z5721 u117 117),Z2632,Z2632⟩,⟨Z3823,(R (R Z6700 u44 44) u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z6757,(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z4707 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1815,(R Z5393 u117 117),Z1815,Z1815⟩,⟨Z2674,(R (R Z5749 u117 117) u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4251 u127 127),Z6965,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z4838,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5482,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5865 u117 117) u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z450,(R Z4402 u93 93),Z7232,Z450⟩,⟨(R u92 Z1368 92),Z5212,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2183 u108 108),(R Z5570 u93 93),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3425,Z6216,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4562,(R (R Z7601 u44 44) u108 108),(R u16 (R u7 Z713 7) 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5294 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5652 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3658,Z6512,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3999,(R (R Z6814 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4773,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1845,(R Z5418 u93 93),Z1845,Z1845⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5779 u117 117),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4288,(R Z7020 u116 116),(R u7 Z316 7)⟩,⟨Z1196,Z4859,Z1196,Z1196⟩,⟨(R u71 Z2019 71),(R (R Z5505 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),Z6012,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4430,(R (R (R Z7288 u44 44) u108 108) u116 116),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5234 u93 93) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2232,Z5592,Z2232,Z2232⟩,⟨Z3498,(R (R Z6280 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u16 Z775 16),Z4603,(R Z7671 u116 116),(R u16 Z775 16)⟩,⟨Z1706,(R Z5323 u117 117),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z5674,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z6600,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4034 u117 117),(R (R Z6865 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4794,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1888,Z5435,Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),Z5809,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4318,Z7061,(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4882 u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2068 120),(R Z5525 u93 93),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3231,Z6060,Z3231,Z3231⟩⟩,⟨⟨(R Z544 u79 79),Z4463,Z7364,(R Z544 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5254 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5610,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3550,Z6400,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R Z4636 u117 117),(R (R Z7729 u44 44) u108 108),(R u65 Z853 65)⟩,⟨Z1754,Z5347,Z1754,Z1754⟩,⟨(R Z2584 u58 58),(R Z5701 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3763,Z6656,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4209,Z6895,Z141⟩,⟨Z1113,(R Z4817 u93 93),Z1113,Z1113⟩,⟨Z1931,Z5459,Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z5837 u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4366 u127 127),(R Z7150 u116 116),(R u1 Z396 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5195,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,Z6124,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z606 14),(R Z4498 u117 117),Z7503,(R u14 Z606 14)⟩,⟨Z1566,(R Z5273 u117 117),Z1566,Z1566⟩,⟨Z2401,Z5630,Z2401,Z2401⟩,⟨Z3596,Z6448,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z901 84),(R Z4670 u127 127),(R (R Z7827 u44 44) u108 108),(R u84 Z901 84)⟩,⟨Z1777,(R Z5369 u117 117),Z1777,Z1777⟩,⟨Z2637,Z5726,Z2637,Z2637⟩,⟨Z3833,Z6713,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z6770,(R u1 Z18 1)⟩,⟨Z961,(R Z4716 u117 117),Z961,Z961⟩,⟨Z1819,Z5398,Z1819,Z1819⟩,⟨(R (R Z2691 u20 20) u56 56),Z5761,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4260 u93 93),Z6976,(R u14 Z265 14)⟩,⟨(R u71 Z1158 71),Z4842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z5964,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z457 14),(R (R Z4406 u93 93) u117 117),(R (R Z7261 u44 44) u108 108),(R u14 Z457 14)⟩,⟨(R u92 Z1373 92),(R Z5218 u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2188 u108 108),(R Z5575 u93 93),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3443,(R Z6228 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4576 u117 117),(R (R Z7619 u44 44) u108 108),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5299 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5659 u117 117),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3672,Z6524,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,Z4008,Z6822,Z35⟩,⟨Z1032,Z4778,Z1032,Z1032⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5422 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5790,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4292,Z7026,(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4864 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2024,(R Z5511 u93 93),Z2024,Z2024⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6022 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z512,Z4436,Z7323,Z512⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5238,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2237 u108 108),(R Z5597 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3505,Z6352,Z3505,Z3505⟩⟩,⟨⟨Z811,Z4616,(R (R (R Z7683 u44 44) u108 108) u116 116),Z811⟩,⟨Z1726,(R Z5332 u93 93),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z5681,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R (R Z6614 u44 44) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R Z6872 u116 116),(R u65 Z69 65)⟩,⟨(R u54 Z1080 54),(R Z4799 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1897,(R Z5439 u117 117),Z1897,Z1897⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z5817,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4326,(R (R Z7091 u44 44) u108 108),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1242 57),Z4887,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2073 120),(R Z5530 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3317,Z6080,Z3317,Z3317⟩⟩,⟨⟨Z548,(R Z4468 u127 127),Z7377,Z548⟩,⟨(R (R Z1547 u78 78) u93 93),Z5259,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2336,Z5615,Z2336,Z2336⟩,⟨Z3569,Z6416,Z3569,Z3569⟩⟩,⟨⟨Z864,(R Z4646 u127 127),(R (R Z7778 u44 44) u108 108),Z864⟩,⟨Z1758,Z5353,Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z5711,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3789,(R Z6668 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4216,Z6911,(R Z164 u20 20)⟩,⟨(R Z1124 u118 118),(R (R Z4825 u93 93) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z5466,Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z5842 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R Z7161 u116 116),(R u65 Z418 65)⟩,⟨Z1322,Z5199,Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z5553 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z6142,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4524,Z7533,Z625⟩,⟨Z1578,Z5279,Z1578,Z1578⟩,⟨Z2413,(R Z5634 u117 117),Z2413,Z2413⟩,⟨Z3614,Z6464,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z906 84),(R Z4679 u117 117),(R (R Z7837 u44 44) u108 108),(R u84 Z906 84)⟩,⟨Z1788,Z5374,Z1788,Z1788⟩,⟨Z2656,Z5732,Z2656,Z2656⟩,⟨Z3841,Z6720,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R Z6777 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R Z4730 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨(R u54 Z2723 54),Z5768,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z292,Z4266,Z6986,Z292⟩,⟨(R u71 Z1167 71),Z4849,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z5980,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,(R Z4415 u93 93),(R (R Z7274 u44 44) u108 108),Z476⟩,⟨Z1384,(R Z5223 u93 93),Z1384,Z1384⟩,⟨Z2207,(R (R Z5582 u93 93) u117 117),Z2207,Z2207⟩,⟨Z3456,Z6248,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z4586 u127 127),Z7634,(R u16 (R u14 Z759 14) 16)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5665,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3696,Z6572,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,Z6848,(R u1 Z39 1)⟩,⟨Z1046,(R Z4783 u127 127),Z1046,Z1046⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5426 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2839,Z5796,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u117 117),Z7047,(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4869,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2053 u56 56),(R Z5515 u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6036,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z519,Z4443,Z7336,Z519⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5243 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2241,Z5601,Z2241,Z2241⟩,⟨Z3521,Z6360,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),Z4623,Z7712,(R u1 Z825 1)⟩,⟨Z1741,(R (R Z5339 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2564,(R Z5689 u117 117),Z2564,Z2564⟩,⟨Z3753,Z6628,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u127 127),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z4807,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z5448,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),(R Z5822 u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4343,Z7112,(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),Z4892,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R Z5536 u93 93),Z2083,Z2083⟩,⟨Z3322,Z6092,Z3322,Z3322⟩⟩,⟨⟨Z574,Z4484,(R (R Z7384 u44 44) u108 108),Z574⟩,⟨Z1557,Z5263,Z1557,Z1557⟩,⟨Z2346,Z5620,Z2346,Z2346⟩,⟨Z3575,Z6424,Z3575,Z3575⟩⟩,⟨⟨(R Z885 u20 20),Z4651,(R (R (R Z7792 u44 44) u108 108) u116 116),(R Z885 u20 20)⟩,⟨Z1762,Z5358,Z1762,Z1762⟩,⟨Z2620,(R Z5716 u127 127),Z2620,Z2620⟩,⟨Z3805,Z6688,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4230,Z6925,(R u84 Z187 84)⟩,⟨(R Z1128 u118 118),Z4829,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1965,(R Z5472 u127 127),Z1965,Z1965⟩,⟨(R u121 Z2960 121),(R Z5852 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4383 u93 93),(R (R Z7169 u44 44) u108 108),(R u65 Z428 65)⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨Z2136,(R Z5560 u93 93),Z2136,Z2136⟩,⟨Z3382,(R Z6164 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4530,(R (R Z7548 u44 44) u108 108),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5284 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2425,(R Z5639 u117 117),Z2425,Z2425⟩,⟨Z3620,(R (R Z6480 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z915,Z4688,(R (R (R Z7849 u44 44) u108 108) u116 116),Z915⟩,⟨Z1794,Z5380,Z1794,Z1794⟩,⟨(R Z2660 u116 116),(R Z5737 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,Z6731,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z6745,(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z4702,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,(R Z5389 u127 127),Z1808,Z1808⟩,⟨Z2665,(R Z5743 u117 117),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R (R Z6955 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4834 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),(R Z5477 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5859 u117 117) u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4396 u93 93),(R (R Z7211 u44 44) u108 108),(R u14 Z441 14)⟩,⟨(R Z1364 u28 28),Z5209,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5566 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3390,Z6200,Z3390,Z3390⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4546,Z7582,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u92 Z1633 92),Z5290,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2438,(R Z5646 u127 127),Z2438,Z2438⟩,⟨Z3647,Z6504,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3994 u93 93),Z6806,(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R Z4770 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1837,(R Z5411 u127 127),Z1837,Z1837⟩,⟨Z2735,(R Z5775 u117 117),Z2735,Z2735⟩⟩,⟨⟨(R Z298 u78 78),Z4282,Z7010,(R Z298 u78 78)⟩,⟨(R u71 Z1175 71),(R Z4855 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z5501,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),Z6002,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4422,(R Z7281 u116 116),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5229 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2215,Z5589,Z2215,Z2215⟩,⟨Z3488,Z6270,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z4597,(R (R Z7656 u44 44) u108 108),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u65 Z1701 65),Z5314,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z5671 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,(R (R Z6588 u44 44) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,Z6857,(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),Z4791,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1877,Z5432,Z1877,Z1877⟩,⟨(R Z2850 u56 56),Z5805,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4311 u127 127),Z7056,(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),Z4876,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2062 120),(R Z5521 u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3206 126),Z6054,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4451,Z7347,(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5251,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5607 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,Z6384,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),Z4631,(R Z7721 u116 116),(R u65 Z847 65)⟩,⟨Z1750,Z5344,Z1750,Z1750⟩,⟨(R u54 Z2573 54),(R Z5697 u127 127),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3759,Z6644,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4200 u93 93),Z6889,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R Z4814 u93 93),Z1107,Z1107⟩,⟨Z1925,Z5455,Z1925,Z1925⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5831 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R Z4356 u117 117),Z7139,Z387⟩,⟨(R u121 Z1277 121),(R (R Z4900 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),(R Z5543 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,Z6116,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4494,(R (R Z7394 u44 44) u108 108),Z599⟩,⟨Z1563,Z5270,Z1563,Z1563⟩,⟨(R u126 Z2386 126),Z5626,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3593,(R (R Z6436 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u84 Z894 84),Z4666,(R (R Z7819 u44 44) u108 108),(R u84 Z894 84)⟩,⟨Z1770,Z5365,Z1770,Z1770⟩,⟨Z2633,Z5723,Z2633,Z2633⟩,⟨Z3824,(R Z6704 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z6758,(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R Z4708 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1816,Z5395,Z1816,Z1816⟩,⟨Z2680,(R Z5752 u127 127),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4254,(R (R Z6967 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z4839,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z5484 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z5868 u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z452 14),(R Z4403 u93 93),Z7242,(R u14 Z452 14)⟩,⟨(R u92 Z1369 92),Z5213,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2185 u108 108),(R (R Z5571 u93 93) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3427,(R (R Z6218 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4570,Z7612,(R u16 (R u7 Z714 7) 16)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R (R Z2453 u79 79) u127 127),Z5654,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3663,Z6516,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4000,Z6817,(R u65 Z32 65)⟩,⟨Z1023,Z4774,Z1023,Z1023⟩,⟨Z1848,(R Z5419 u93 93),Z1848,Z1848⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5782 u127 127),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4289,Z7022,(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z4860,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),(R Z5508 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R (R Z6014 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4431,Z7313,(R Z492 u78 78)⟩,⟨(R u92 Z1430 92),Z5235,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2233,Z5593,Z2233,Z2233⟩,⟨Z3500,Z6284,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z777 16),(R Z4605 u117 117),(R (R Z7674 u44 44) u108 108),(R u16 Z777 16)⟩,⟨Z1712,(R Z5327 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z5676 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,Z6604,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4035 u117 117),Z6868,(R u65 Z66 65)⟩,⟨Z1076,(R Z4795 u117 117),Z1076,Z1076⟩,⟨Z1893,Z5436,Z1893,Z1893⟩,⟨(R u120 Z2914 120),(R Z5810 u127 127),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4319,Z7062,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u120 Z1228 120),Z4883,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2070 120),(R Z5526 u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6068,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4464,(R (R Z7366 u44 44) u108 108),(R Z545 u79 79)⟩,⟨(R u126 Z1539 126),Z5256,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2325,Z5611,Z2325,Z2325⟩,⟨Z3563,Z6404,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),Z4642,Z7769,(R u65 Z854 65)⟩,⟨Z1755,(R Z5348 u117 117),Z1755,Z1755⟩,⟨Z2596,(R Z5703 u117 117),Z2596,Z2596⟩,⟨Z3776,(R (R Z6658 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z156,Z4210,(R (R Z6897 u44 44) u108 108),Z156⟩,⟨Z1114,(R Z4819 u93 93),Z1114,Z1114⟩,⟨(R u54 Z1934 54),(R Z5460 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2952 121),Z5838,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4368 u127 127),(R (R Z7154 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5196,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z5550 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,Z6126,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z609 14),(R Z4500 u117 117),Z7506,(R u14 Z609 14)⟩,⟨Z1569,Z5275,Z1569,Z1569⟩,⟨Z2402,(R Z5631 u127 127),Z2402,Z2402⟩,⟨Z3608,Z6450,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z902 84),(R Z4671 u127 127),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u84 Z902 84)⟩,⟨Z1779,Z5371,Z1779,Z1779⟩,⟨Z2651,(R Z5728 u117 117),Z2651,Z2651⟩,⟨Z3835,Z6715,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z6772,(R u65 Z19 65)⟩,⟨Z969,(R (R Z4718 u117 117) u127 127),Z969,Z969⟩,⟨Z1821,(R Z5399 u117 117),Z1821,Z1821⟩,⟨(R (R Z2692 u20 20) u56 56),Z5762,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4262,(R (R Z6978 u44 44) u108 108),(R u14 Z267 14)⟩,⟨(R u71 Z1161 71),Z4843,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z5490 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z5968,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4407 u93 93) u117 117),(R Z7263 u116 116),(R u14 Z459 14)⟩,⟨(R u92 Z1374 92),Z5220,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2189,(R (R Z5576 u93 93) u127 127),Z2189,Z2189⟩,⟨Z3451,Z6232,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),Z4582,Z7622,(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z5301,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2482,Z5661,Z2482,Z2482⟩,⟨Z3674,(R Z6526 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R (R Z6825 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1038,Z4779,Z1038,Z1038⟩,⟨(R Z1867 u116 116),(R Z5423 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2825,Z5791,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),Z4294,(R (R (R Z7032 u44 44) u108 108) u116 116),(R u71 Z322 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z4866,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2030,(R Z5512 u93 93),Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6024 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4439,Z7325,Z514⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5239,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2238 u108 108),Z5598,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3506,Z6354,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4618 u127 127),Z7699,(R u1 Z814 1)⟩,⟨Z1729,(R Z5333 u93 93),Z1729,Z1729⟩,⟨(R Z2556 u117 117),Z5685,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,(R (R Z6616 u44 44) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,Z6873,(R u65 Z70 65)⟩,⟨Z1082,Z4800,Z1082,Z1082⟩,⟨Z1899,Z5441,Z1899,Z1899⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5818,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4328,Z7098,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u57 Z1244 57),(R Z4888 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2075 120),(R (R Z5531 u93 93) u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3318,Z6084,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z551 16),Z4470,(R (R Z7379 u44 44) u108 108),(R u16 Z551 16)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨Z2342,(R Z5616 u127 127),Z2342,Z2342⟩,⟨Z3570,Z6418,Z3570,Z3570⟩⟩,⟨⟨Z873,(R Z4647 u127 127),(R (R Z7783 u44 44) u108 108),Z873⟩,⟨Z1759,Z5354,Z1759,Z1759⟩,⟨(R (R Z2612 u116 116) u118 118),Z5712,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3793,Z6672,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4224,(R (R Z6913 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R Z1125 u118 118),Z4826,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,Z5467,Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z5845,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4372 u93 93),(R (R Z7163 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u92 Z1326 92),Z5200,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2125 121),(R (R Z5555 u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z6152,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4526,(R (R Z7535 u44 44) u108 108),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5280,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2415,Z5636,Z2415,Z2415⟩,⟨Z3615,Z6468,Z3615,Z3615⟩⟩,⟨⟨Z908,(R Z4680 u117 117),(R (R (R Z7838 u44 44) u108 108) u116 116),Z908⟩,⟨Z1790,Z5375,Z1790,Z1790⟩,⟨Z2657,Z5733,Z2657,Z2657⟩,⟨Z3854,Z6722,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,Z6794,(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4731 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1828,(R Z5404 u117 117),Z1828,Z1828⟩,⟨(R u54 Z2725 54),(R Z5770 u117 117),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R Z294 u78 78),Z4270,(R (R Z6988 u44 44) u108 108),(R Z294 u78 78)⟩,⟨(R u71 Z1169 71),Z4850,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z5495 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z5984,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z481,(R Z4416 u93 93),Z7275,Z481⟩,⟨Z1393,(R Z5224 u93 93),Z1393,Z1393⟩,⟨(R Z2210 u44 44),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3458,Z6252,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z4587 u127 127),Z7637,(R u16 (R u14 Z761 14) 16)⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z5666,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3707,Z6576,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4022,Z6849,(R u1 Z41 1)⟩,⟨Z1047,(R Z4785 u93 93),Z1047,Z1047⟩,⟨Z1871,(R (R Z5427 u93 93) u117 117),Z1871,Z1871⟩,⟨Z2840,(R Z5798 u117 117),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R (R Z7049 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),Z4870,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2054 u56 56),(R Z5516 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6040,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z522,Z4444,Z7337,Z522⟩,⟨(R u92 Z1439 92),(R Z5246 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2295,Z5602,Z2295,Z2295⟩,⟨Z3522,Z6368,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z827 1),Z4624,(R (R Z7714 u44 44) u108 108),(R u1 Z827 1)⟩,⟨Z1743,Z5340,Z1743,Z1743⟩,⟨(R u54 Z2566 54),Z5691,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3754,Z6632,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,(R (R Z6880 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u54 Z1089 54),Z4808,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1921 u117 117),Z5449,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2941 57),(R Z5824 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R (R Z7114 u44 44) u108 108),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z4893 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),(R Z5537 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z6096 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u92 Z575 92),Z4486,Z7385,(R u92 Z575 92)⟩,⟨Z1558,(R Z5264 u117 117),Z1558,Z1558⟩,⟨Z2347,(R Z5621 u117 117),Z2347,Z2347⟩,⟨Z3577,Z6426,Z3577,Z3577⟩⟩,⟨⟨(R Z886 u20 20),Z4654,(R (R Z7799 u44 44) u108 108),(R Z886 u20 20)⟩,⟨Z1763,(R Z5359 u117 117),Z1763,Z1763⟩,⟨Z2623,Z5718,Z2623,Z2623⟩,⟨Z3806,(R (R Z6690 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z189,Z4232,Z6926,Z189⟩,⟨Z1129,Z4830,Z1129,Z1129⟩,⟨Z1968,Z5473,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R Z5853 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4386 u93 93),Z7181,(R u65 Z430 65)⟩,⟨Z1355,(R Z5204 u117 117),Z1355,Z1355⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5561 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z6172,Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4531,(R (R Z7553 u44 44) u108 108),(R u16 (R u14 Z653 14) 16)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5285,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2427,Z5641,Z2427,Z2427⟩,⟨Z3633,Z6484,Z3633,Z3633⟩⟩,⟨⟨Z917,(R Z4691 u127 127),(R (R (R Z7851 u44 44) u108 108) u116 116),Z917⟩,⟨Z1796,(R Z5381 u127 127),Z1796,Z1796⟩,⟨(R Z2661 u116 116),Z5738,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,Z6732,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R Z6746 u116 116),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z4703,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1813,Z5390,Z1813,Z1813⟩,⟨Z2668,(R Z5746 u127 127),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,Z6962,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z4836,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u118 118),Z5479,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5862 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4399 u93 93),Z7218,(R u14 Z446 14)⟩,⟨(R Z1365 u28 28),Z5210,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,(R Z5567 u93 93),Z2171,Z2171⟩,⟨Z3422,Z6208,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4548,Z7598,(R u16 (R u7 Z707 7) 16)⟩,⟨(R u92 Z1637 92),(R Z5291 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5648 u117 117),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3649,Z6506,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u93 93),Z6811,(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4771,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1839 u44 44),(R Z5413 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2745 u61 61),Z5777,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z303 7),Z4283,Z7016,(R u7 Z303 7)⟩,⟨Z1177,Z4857,Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z5502 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6004,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4427,(R (R Z7283 u44 44) u108 108),(R Z489 u78 78)⟩,⟨(R u92 Z1426 92),(R (R Z5231 u93 93) u117 117),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2226,Z5590,Z2226,Z2226⟩,⟨Z3489,Z6272,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z4599,Z7661,(R u16 (R u14 Z773 14) 16)⟩,⟨(R u65 Z1703 65),Z5320,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z5672,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z6592,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R (R Z6859 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4792,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1879,Z5433,Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R Z5806 u127 127),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4315 u93 93),Z7057,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u120 Z1224 120),Z4877,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2064 120),(R Z5522 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3209 126),Z6056,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4455 u117 117),(R (R Z7349 u44 44) u108 108),(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5252,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5608,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R (R Z6386 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R (R Z7727 u44 44) u108 108),(R u65 Z849 65)⟩,⟨Z1752,Z5345,Z1752,Z1752⟩,⟨Z2576,(R Z5698 u117 117),Z2576,Z2576⟩,⟨Z3760,(R Z6648 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,Z6892,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z4815 u93 93),Z1108,Z1108⟩,⟨(R u54 Z1927 54),Z5457,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2949 121),(R Z5833 u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R (R Z7141 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),Z5193,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2100 57),(R Z5544 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,Z6118,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z602 14),Z4495,Z7492,(R u14 Z602 14)⟩,⟨Z1564,Z5271,Z1564,Z1564⟩,⟨(R u126 Z2388 126),Z5627,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,Z6440,Z3594,Z3594⟩⟩,⟨⟨Z897,Z4667,Z7822,Z897⟩,⟨Z1771,Z5366,Z1771,Z1771⟩,⟨Z2634,(R Z5724 u127 127),Z2634,Z2634⟩,⟨Z3825,Z6708,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R Z6760 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R Z4714 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,(R Z5396 u127 127),Z1817,Z1817⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z5757 u117 117),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4258 u93 93),Z6973,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z4840,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z5487 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4404 u93 93),(R (R Z7244 u44 44) u108 108),(R u14 Z453 14)⟩,⟨(R u92 Z1370 92),Z5214,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2186 u108 108),(R Z5572 u93 93),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3428,(R (R Z6220 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R (R Z7614 u44 44) u108 108),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5297 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5657,Z2454,Z2454⟩,⟨Z3668,(R (R Z6518 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4002,Z6818,(R u65 Z33 65)⟩,⟨Z1025,Z4775,Z1025,Z1025⟩,⟨Z1851,(R Z5420 u93 93),Z1851,Z1851⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5784 u117 117),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4290,(R (R Z7023 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z4862,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2022 71),(R Z5509 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3069 u127 127),(R (R Z6016 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,Z4434,Z7314,Z493⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5236,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2235,(R Z5594 u117 117),Z2235,Z2235⟩,⟨Z3501,(R Z6288 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z778 16),(R Z4608 u117 117),(R Z7676 u116 116),(R u16 Z778 16)⟩,⟨Z1723,(R Z5328 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z5679 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,Z6608,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4036 u117 117),Z6869,(R u65 Z67 65)⟩,⟨Z1077,Z4797,Z1077,Z1077⟩,⟨Z1894,Z5437,Z1894,Z1894⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z5812 u117 117),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4320,(R (R Z7064 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1235,Z4884,Z1235,Z1235⟩,⟨Z2071,(R Z5527 u93 93),Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),Z6074,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R Z4466 u127 127),Z7370,Z546⟩,⟨(R u126 Z1541 126),(R Z5257 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z5612,Z2332,Z2332⟩,⟨Z3564,Z6406,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),Z4643,(R (R Z7772 u44 44) u108 108),(R u65 Z856 65)⟩,⟨Z1756,Z5350,Z1756,Z1756⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z5704 u117 117) u127 127),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3786,(R (R Z6660 u44 44) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4211,Z6901,(R Z162 u20 20)⟩,⟨Z1116,(R Z4820 u93 93),Z1116,Z1116⟩,⟨(R Z1946 u46 46),(R Z5463 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2954 121),(R Z5839 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4369 u93 93),Z7158,(R u1 Z402 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5197,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5551 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,Z6128,Z3355,Z3355⟩⟩,⟨⟨Z612,Z4506,Z7513,Z612⟩,⟨Z1571,Z5277,Z1571,Z1571⟩,⟨Z2404,Z5632,Z2404,Z2404⟩,⟨Z3609,Z6452,Z3609,Z3609⟩⟩,⟨⟨(R u84 Z903 84),Z4674,(R (R Z7829 u44 44) u108 108),(R u84 Z903 84)⟩,⟨Z1782,(R Z5372 u127 127),Z1782,Z1782⟩,⟨Z2652,Z5730,Z2652,Z2652⟩,⟨Z3837,Z6717,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3966,Z6773,(R u65 Z20 65)⟩,⟨(R u84 Z997 84),(R (R Z4719 u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z5401,Z1822,Z1822⟩,⟨(R u54 Z2720 54),Z5766,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z270,Z4263,(R Z6980 u116 116),Z270⟩,⟨(R u71 Z1163 71),(R Z4845 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z5976,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z460,(R (R Z4408 u93 93) u117 117),(R (R Z7268 u44 44) u108 108),Z460⟩,⟨(R u92 Z1375 92),(R Z5221 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2202,(R (R Z5577 u93 93) u117 117),Z2202,Z2202⟩,⟨Z3452,Z6240,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4583,(R (R Z7627 u44 44) u108 108),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R Z5302 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5662 u127 127),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3675,(R Z6528 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,Z6830,(R u1 Z37 1)⟩,⟨Z1041,(R Z4780 u117 117),Z1041,Z1041⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5424 u93 93),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2836,(R Z5792 u117 117),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),Z4295,(R (R Z7033 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R Z4867 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2041,(R Z5513 u93 93),Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6028,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4441,Z7326,Z515⟩,⟨(R u92 Z1436 92),Z5241,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R Z2239 u108 108),Z5599,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3517,Z6356,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z817 1),(R Z4619 u127 127),(R (R Z7701 u44 44) u108 108),(R u1 Z817 1)⟩,⟨Z1738,(R Z5334 u93 93),Z1738,Z1738⟩,⟨Z2560,(R Z5686 u127 127),Z2560,Z2560⟩,⟨Z3739,Z6620,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u127 127),(R (R Z6874 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u54 Z1083 54),Z4802,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1902,Z5443,Z1902,Z1902⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z5819 u117 117),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,Z7101,(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z4889,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2076 120),(R Z5534 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3319,(R (R Z6086 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z557 16),Z4474,(R Z7381 u116 116),(R u16 Z557 16)⟩,⟨Z1554,Z5261,Z1554,Z1554⟩,⟨Z2344,Z5617,Z2344,Z2344⟩,⟨Z3572,Z6420,Z3572,Z3572⟩⟩,⟨⟨Z882,(R Z4648 u127 127),(R (R Z7787 u44 44) u108 108),Z882⟩,⟨Z1760,Z5356,Z1760,Z1760⟩,⟨Z2613,(R Z5713 u117 117),Z2613,Z2613⟩,⟨Z3799,Z6680,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4226,Z6920,(R Z166 u20 20)⟩,⟨(R Z1126 u118 118),Z4827,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1961,Z5468,Z1961,Z1961⟩,⟨(R u121 Z2958 121),(R Z5848 u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4379 u93 93),(R (R Z7167 u44 44) u108 108),(R u65 Z422 65)⟩,⟨(R u92 Z1328 92),Z5201,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2126 121),(R (R Z5558 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R (R Z6154 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4527,Z7540,(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5281 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2418,(R Z5637 u127 127),Z2418,Z2418⟩,⟨Z3616,Z6472,Z3616,Z3616⟩⟩,⟨⟨Z909,Z4686,(R Z7840 u116 116),Z909⟩,⟨Z1791,Z5376,Z1791,Z1791⟩,⟨Z2658,(R Z5734 u117 117),Z2658,Z2658⟩,⟨Z3858,Z6725,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3988,Z6795,(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z4732 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,Z5406,Z1830,Z1830⟩,⟨(R u54 Z2726 54),Z5772,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R Z295 u78 78),Z4274,Z7003,(R Z295 u78 78)⟩,⟨(R u71 Z1171 71),Z4852,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z5497,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z5988,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z482,(R (R Z4418 u93 93) u127 127),(R Z7276 u116 116),Z482⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5226 u93 93),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2212 u44 44),(R (R Z5586 u93 93) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3469,Z6260,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4590,(R (R Z7639 u44 44) u108 108),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u65 Z1695 65),(R (R Z5309 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z5667,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3708,Z6580,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4024,Z6850,(R u1 Z42 1)⟩,⟨Z1049,Z4786,Z1049,Z1049⟩,⟨Z1873,(R Z5429 u93 93),Z1873,Z1873⟩,⟨Z2842,(R Z5801 u127 127),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R Z7051 u116 116),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z4871,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2055 u56 56),(R (R Z5517 u93 93) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3198 126),Z6046,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z523,Z4447,(R (R Z7339 u44 44) u108 108),Z523⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5247,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2308,Z5603,Z2308,Z2308⟩,⟨Z3524,Z6376,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),Z4627,Z7718,(R u65 Z840 65)⟩,⟨Z1744,Z5341,Z1744,Z1744⟩,⟨(R u54 Z2567 54),(R Z5692 u127 127),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3756,Z6636,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4192,(R Z6881 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z4809 u117 117),Z1103,Z1103⟩,⟨(R Z1922 u117 117),(R Z5450 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),Z5826,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4347,Z7122,(R u71 Z367 71)⟩,⟨(R u121 Z1270 121),(R Z4894 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R (R Z5538 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6100,Z3326,Z3326⟩⟩,⟨⟨(R u92 Z580 92),Z4489,(R Z7386 u116 116),(R u92 Z580 92)⟩,⟨Z1559,Z5266,Z1559,Z1559⟩,⟨(R u126 Z2377 126),Z5623,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z6428,Z3579,Z3579⟩⟩,⟨⟨(R Z887 u20 20),Z4655,(R (R Z7808 u44 44) u108 108),(R Z887 u20 20)⟩,⟨Z1764,Z5361,Z1764,Z1764⟩,⟨Z2626,Z5719,Z2626,Z2626⟩,⟨Z3808,(R (R (R Z6694 u44 44) u108 108) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z194,Z4235,(R (R Z6928 u44 44) u108 108),Z194⟩,⟨(R u7 Z1132 7),Z4831,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u118 118),Z5474,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z5855,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4391 u93 93),Z7182,(R u65 Z431 65)⟩,⟨Z1358,Z5206,Z1358,Z1358⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5562 u93 93) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z6180,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4534,(R (R (R Z7562 u44 44) u108 108) u116 116),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1606,Z5286,Z1606,Z1606⟩,⟨Z2428,(R Z5642 u127 127),Z2428,Z2428⟩,⟨Z3642,(R Z6488 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z932,(R Z4692 u127 127),Z932,Z932⟩,⟨Z1797,Z5383,Z1797,Z1797⟩,⟨(R Z2662 u116 116),(R Z5739 u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3862,Z6735,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35644 ok35644)
