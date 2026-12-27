import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s19052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8634112146776456478760) (lf 57349) (lf 57349)) (node (lf 96768634470564) (lf 6125012661583527231496) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531272257522401300) (lf 8191291226307494019142) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506533)) (node (node (lf 112711552966797) (lf 8486322028001467220020) (lf 112711552966797) (lf 112711552966797)) (node (lf 434213) (lf 7305703363693911605260) (lf 434213) (lf 434213)) (lf 1859683) (lf 918833289090400308)) (node (node (lf 47832446984211) (lf 918834386253217846) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 7674728322658879438870) (lf 1581121) (lf 1581121)) (lf 131407411994799) (lf 128650914381835)) (node (node (lf 12013854883) (lf 116554944135252) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 1044931881713664038) (lf 120410282221763) (lf 120410282221763)) (lf 3293455) (lf 85769960734748))) (node (node (node (lf 1597579) (lf 7527091331768779194412) (lf 1597579) (lf 1597579)) (node (lf 16040468655) (lf 7674593206973476683784) (lf 16040468655) (lf 16040468655)) (node (lf 6510288981) (lf 1044957173300052048) (lf 6510288981) (lf 6510288981)) (lf 3391859)) (node (node (lf 1302663) (lf 8043699249423435006004) (lf 1302663) (lf 1302663)) (node (lf 34638307680279) (lf 8191327223218675843084) (lf 34638307680279) (lf 34638307680279)) (lf 61029808136231) (lf 864791188308672523)) (node (node (lf 1269787) (lf 8634085132875273601078) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1044925283838492698) (lf 13356277955) (lf 13356277955)) (lf 132507124957360) (lf 774704904525938716)) (node (node (lf 810742502202319010) (lf 1053958869091172436) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495239061920055308) (lf 7010555475006696325162) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3326241) (lf 6715425583125804515368))) (node (node (node (lf 13221666949) (lf 8633941012189639344172) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849705) (lf 7674755336560062316552) (lf 132503030849705) (lf 132503030849705)) (lf 1843419) (lf 3441023)) (node (node (lf 9731940489) (lf 98962758090804) (lf 9731940489) (lf 9731940489)) (node (lf 8120705079) (lf 8781442893991406600212) (lf 8120705079) (lf 8120705079)) (lf 9076843046387410583718) (lf 1035933476472012864)) (node (node (lf 86322065875085) (lf 981890277923536960) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778560517) (lf 882796790993436704) (lf 6778560517) (lf 6778560517)) (lf 991351) (lf 7084369465202851627036)) (node (node (lf 2751782949) (lf 119854821310554) (lf 2751782949) (lf 2751782949)) (node (lf 13893198023) (lf 7969876242132420296752) (lf 13893198023) (lf 13893198023)) (lf 3342663) (lf 8043600163634562908200))) (node (node (node (lf 221195) (lf 8634058105779951190060) (lf 221195) (lf 221195)) (node (lf 8855301943827363070096) (lf 6272586616372495335436) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123160269373646) (lf 864783496492089384)) (node (node (lf 12013723795) (lf 98964100382772) (lf 12013723795) (lf 12013723795)) (node (lf 532533) (lf 7674593214670058078230) (lf 532533) (lf 532533)) (lf 130857656139978) (lf 123154362794070)) (node (node (lf 14966579351) (lf 1053947873974894656) (lf 14966579351) (lf 14966579351)) (node (lf 5973270597) (lf 972886377069330464) (lf 5973270597) (lf 5973270597)) (lf 3260675) (lf 864776898415689756)) (node (node (lf 1400875) (lf 6124949611188743929864) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 1071984267414585406) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3490135) (lf 918826688732299304)))) (node (node (node (node (lf 548875) (lf 6715425585324827770924) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 127552475889672) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1044953874094030918) (lf 48934106488855) (lf 48934106488855)) (lf 3391851)) (node (node (lf 7527046286980775231620) (lf 7527136372163099492404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 99517816152213) (lf 7305793435686459179020) (lf 99517816152213) (lf 99517816152213)) (lf 6778806307) (lf 981883683873701940)) (node (node (lf 12282159251) (lf 8265096208204882935862) (lf 12282159251) (lf 12282159251)) (node (lf 4362592289) (lf 8191246163922941165590) (lf 4362592289) (lf 4362592289)) (lf 1080995317913600174) (lf 6715371533333206204444)) (node (node (lf 55528357437477) (lf 8265123246295321624660) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 7674728331454972461094) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3277077) (lf 8634085118581622439964))) (node (node (node (lf 7158066364012550996100) (lf 8264961094718503436332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 8781415865796572561416) (lf 12819226791) (lf 12819226791)) (lf 15101272277) (lf 3375481)) (node (node (lf 1695919) (lf 8633995059783214399540) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 7305586274501646270484) (lf 100617327796375) (lf 100617327796375)) (lf 128108608643239) (lf 1008906381149601846)) (node (node (lf 14698127515) (lf 1035927977907241014) (lf 14698127515) (lf 14698127515)) (node (lf 13624729795) (lf 1044926383350136858) (lf 13624729795) (lf 13624729795)) (lf 974947) (lf 774704905868115996)) (node (node (lf 810742502202318980) (lf 123152013983830) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436465227) (lf 1044943976610185258) (lf 5436465227) (lf 5436465227)) (lf 3309863) (lf 810740297675210792))) (node (node (node (lf 319495) (lf 954857684774584364) (lf 319495) (lf 319495)) (node (lf 132503030833321) (lf 1044949471886704648) (lf 132503030833321) (lf 132503030833321)) (lf 1843413) (lf 774704900767711243)) (node (node (lf 14027202705) (lf 8265123228703135580212) (lf 14027202705) (lf 14027202705)) (node (lf 8120606761) (lf 8781587009179482718228) (lf 8120606761) (lf 8120606761)) (lf 16108036326) (lf 105562176946240)) (node (node (lf 2214846487) (lf 1053947873035206720) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 1071950177184858144) (lf 954875284410613892) (lf 954875284410613892)) (lf 974951) (lf 8264961085922410414108)) (node (node (lf 3288670245) (lf 1035951067651424352) (lf 3288670245) (lf 3288670245)) (node (lf 16040845519) (lf 8781541988576371720240) (lf 16040845519) (lf 16040845519)) (lf 3195211) (lf 819747499211669544))) (node (node (node (lf 1269899) (lf 1053936877919043628) (lf 1269899) (lf 1269899)) (node (lf 11289650596080848748562) (lf 972854491231813644) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 122610177917086) (lf 92368037134376)) (node (node (lf 12147925139) (lf 1080962874669400116) (lf 12147925139) (lf 12147925139)) (node (lf 434205) (lf 6494019608349008805910) (lf 434205) (lf 434205)) (lf 1957999) (lf 9060679766)) (node (node (lf 53330676293661) (lf 981896874993303628) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270537) (lf 999917870841004064) (lf 5973270537) (lf 5973270537)) (lf 3178761) (lf 8633995046589074866204)) (node (node (lf 15772000427) (lf 1044912088490803208) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 8781541999571487998020) (lf 1728595) (lf 1728595)) (lf 3473755) (lf 8265096200508301541416)))) (node (node (node (node (lf 1106053) (lf 810742496698466348) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 7674584199774221926408) (lf 3154468903) (lf 3154468903)) (node (lf 103367511405016791359471638) (lf 1071984267951456326) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3285391)) (node (node (lf 1187979) (lf 8265006135112823734324) (lf 1187979) (lf 1187979)) (node (lf 12148048020) (lf 1044943974596919308) (lf 12148048020) (lf 12148048020)) (lf 15504007331) (lf 1035926879402246196)) (node (node (lf 14563860629) (lf 954863184614424630) (lf 14563860629) (lf 14563860629)) (node (lf 4362477601) (lf 8191291199919214952470) (lf 4362477601) (lf 4362477601)) (lf 62129856716849) (lf 756690507358601244)) (node (node (lf 95119098552483) (lf 8855446078252865290324) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679437) (lf 8191246172719034187814) (lf 1679437) (lf 1679437)) (lf 3293463) (lf 1080949679992897564))) (node (node (node (lf 2483200005) (lf 819749698234925100) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688745) (lf 7453367386077380771848) (lf 62125695688745) (lf 62125695688745)) (lf 1558297154224275530) (lf 3473785)) (node (node (lf 2214731789) (lf 8043735278220454035508) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 1044925283435839508) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 131407143526599) (lf 100063611633675)) (node (node (lf 18143888236565) (lf 918839882871832640) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 7969876230037792391194) (lf 15235375299) (lf 15235375299)) (lf 1666396739890462770) (lf 7822230220953321111580)) (node (node (lf 127005875314855) (lf 131948912345174) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214727) (lf 8781623050071129653290) (lf 5302214727) (lf 5302214727)) (lf 3309873) (lf 8486313014205142695976))) (node (node (node (lf 1368199) (lf 954857687056285740) (lf 1368199) (lf 1368199)) (node (lf 106114751733905) (lf 7969660049559096819724) (lf 106114751733905) (lf 106114751733905)) (lf 1745053) (lf 954848888546885639)) (node (node (lf 3422740499) (lf 1008905279289163828) (lf 3422740499) (lf 3422740499)) (node (lf 12819259563) (lf 891795194289324054) (lf 12819259563) (lf 12819259563)) (lf 1925227) (lf 116557292945492)) (node (node (lf 4228112411) (lf 1008911876358930496) (lf 4228112411) (lf 4228112411)) (node (lf 6912925767) (lf 127555160375328) (lf 6912925767) (lf 6912925767)) (lf 16577781943) (lf 7527136358968959959068)) (node (node (lf 92919941079177) (lf 128650914381924) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192781) (lf 8191327243009885143088) (lf 62128917192781) (lf 62128917192781)) (lf 3375445) (lf 8043645199630836695080))) (node (node (node (lf 42334217805837) (lf 1080958476622889004) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 7674593209172499939340) (lf 12148170899) (lf 12148170899)) (lf 53332287299617) (lf 94566053412875)) (node (node (lf 14295474325) (lf 8043645207327418089526) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 7969786155846221561878) (lf 4362592311) (lf 4362592311)) (lf 7449960551) (lf 123154362990688)) (node (node (lf 1335331) (lf 1008918474770874444) (lf 1335331) (lf 1335331)) (node (lf 5973352457) (lf 7674593222366639472676) (lf 5973352457) (lf 5973352457)) (lf 3178765) (lf 8265096193911231774748)) (node (node (lf 3288703019) (lf 6124994647185017716744) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 8781587035567761784900) (lf 14295916739) (lf 14295916739)) (lf 3408225) (lf 1008898681950879784)))) (node (node (node (node (lf 1597573) (lf 8633886968994110799916) (lf 1597573) (lf 1597573)) (node (lf 7449600047) (lf 6494001586253917896712) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 1044957172897398858) (lf 66526426882133) (lf 66526426882133)) (lf 3457393)) (node (node (lf 1695889) (lf 8855301945472603127860) (lf 1695889) (lf 1695889)) (node (lf 3691405335) (lf 8781559983183671934988) (lf 3691405335) (lf 3691405335)) (lf 195719848542244) (lf 98965107179572)) (node (node (lf 14496743572) (lf 981884781036519478) (lf 14496743572) (lf 14496743572)) (node (lf 12953567408) (lf 8781623039076013375510) (lf 12953567408) (lf 12953567408)) (lf 132507192074417) (lf 7527046286976412385308)) (node (node (lf 95119098552453) (lf 116556286427220) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 1044949473899970598) (lf 44535388872717) (lf 44535388872717)) (lf 3293467) (lf 6641602578033813061672))) (node (node (node (lf 10000375941) (lf 8043645201829859950636) (lf 10000375941) (lf 10000375941)) (node (lf 91882494649641645491191824) (lf 1044942874816839688) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14698504347) (lf 3416479)) (node (node (lf 3288473609) (lf 8855392017465150701620) (lf 3288473609) (lf 3288473609)) (node (lf 4362526773) (lf 7010555462912068419604) (lf 4362526773) (lf 4362526773)) (lf 135805189808295) (lf 1008911878707740736)) (node (node (lf 1946378261) (lf 8265096213702441074752) (lf 1946378261) (lf 1946378261)) (node (lf 55531042021443) (lf 7969930273233320935450) (lf 55531042021443) (lf 55531042021443)) (lf 1859763) (lf 8486313007608072929308)) (node (node (lf 8486322024707362447494) (lf 131949449314390) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7449862223) (lf 7969849220534656024624) (lf 7449862223) (lf 7449862223)) (lf 3277113) (lf 7084369471799921393704))) (node (node (node (lf 11342520453) (lf 1053936877918928940) (lf 11342520453) (lf 11342520453)) (node (lf 8855301943827497320616) (lf 7674521151578461880332) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 6510338139) (lf 85770967646236)) (node (node (lf 10403094675) (lf 1008905280631341108) (lf 10403094675) (lf 10403094675)) (node (lf 12752142506) (lf 1044925283570057238) (lf 12752142506) (lf 12752142506)) (lf 1630361895557480490) (lf 1080980467862077524)) (node (node (lf 10671579287) (lf 1053947873035321408) (lf 10671579287) (lf 10671579287)) (node (lf 126457193447558) (lf 936856480001851424) (lf 126457193447558) (lf 126457193447558)) (lf 210014640652350) (lf 864776897073512476)) (node (node (lf 128104447385737) (lf 1080992561483350122) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353743) (lf 7674737351848366751806) (lf 132506252353743) (lf 132506252353743)) (lf 3490133) (lf 8633941009990616088616))) (node (node (node (lf 95117487743109) (lf 819754093999734836) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466531) (lf 7453250294686092181516) (lf 1466531) (lf 1466531)) (lf 15101321433) (lf 864790093561856052)) (node (node (lf 99516339626117) (lf 8633941017687197483062) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691372703) (lf 7969849206241004863510) (lf 106115691372703) (lf 106115691372703)) (lf 132507192090831) (lf 9060679780)) (node (node (lf 11476967587) (lf 1053954471044661324) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1044942876695887908) (lf 1663051) (lf 1663051)) (lf 3162383) (lf 954848890963263516)) (node (node (lf 97318390292645) (lf 7674521149379438624776) (lf 97318390292645) (lf 97318390292645)) (node (lf 981901281160872082) (lf 7674755370644922777670) (lf 981901281160872082) (lf 981901281160872082)) (lf 3375461) (lf 981877085797302312))))) (node (node (node (node (node (lf 155653) (lf 1035920281325846568) (lf 155653) (lf 155653)) (node (lf 96768634470540) (lf 1044919785072312328) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112149942421) (lf 1044949476047454278) (lf 117112149942421) (lf 117112149942421)) (lf 3359079)) (node (node (lf 6346382602072256233604) (lf 8633895980591412068404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 434197) (lf 7969786150348663422988) (lf 434197) (lf 434197)) (lf 6913040483) (lf 918833285130780683)) (node (node (lf 10256632915856606773254) (lf 8633995060882726027318) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532543) (lf 7969876227838769135638) (lf 532543) (lf 532543)) (lf 1080995317913796814) (lf 131950456012912)) (node (node (lf 15235080355) (lf 1053958868151484500) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 1044939578295173158) (lf 129206375243971) (lf 129206375243971)) (lf 3326223) (lf 981870488727535644))) (node (node (node (lf 1335443) (lf 7822239236948668891180) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 1044926382142177288) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1044957173836922968) (lf 66526963769429) (lf 66526963769429)) (lf 3424627)) (node (node (lf 1695879) (lf 8265060178308352278580) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1044953870201716748) (lf 34638307581975) (lf 34638307581975)) (lf 13208400242012121219142) (lf 954863182198259719)) (node (node (lf 10404098780955983101962) (lf 1008906380142968886) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 7231871359099246788634) (lf 13624713411) (lf 13624713411)) (lf 132507124760752) (lf 8486276978811053899804)) (node (node (lf 774711505958748292) (lf 1080980466855444564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027432077) (lf 7305703380186586021930) (lf 14027432077) (lf 14027432077)) (lf 3195173) (lf 7084360464600666636328))) (node (node (node (lf 13221798021) (lf 8855301941074556616748) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 1044946173351772168) (lf 132504104607919) (lf 132504104607919)) (lf 1794261) (lf 3473791)) (node (node (lf 11879456909) (lf 1035926877187522612) (lf 11879456909) (lf 11879456909)) (node (lf 8120623145) (lf 7674737328758622568468) (lf 8120623145) (lf 8120623145)) (lf 9076870068535266164902) (lf 1053947874981527616)) (node (node (lf 10537361549) (lf 1008911876090413120) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 936839987327189024) (lf 55531042086981) (lf 55531042086981)) (lf 8121147495) (lf 7527091322972686172188)) (node (node (lf 3288670247) (lf 1053962167626055770) (lf 3288670247) (lf 3288670247)) (node (lf 16040714443) (lf 1044942877501194288) (lf 16040714443) (lf 16040714443)) (lf 3408201) (lf 8264961092519480180776))) (node (node (node (lf 352267) (lf 981879284820557868) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 7969687071156861091852) (lf 1466419) (lf 1466419)) (lf 1008928926708908190) (lf 864783491727163403)) (node (node (lf 14161240211) (lf 1035926878395613236) (lf 14161240211) (lf 14161240211)) (node (lf 532525) (lf 8191102048734865047574) (lf 532525) (lf 532525)) (lf 130857656139946) (lf 9060515926)) (node (node (lf 14966841503) (lf 1080969471739166784) (lf 14966841503) (lf 14966841503)) (node (lf 4765294601) (lf 1071965570347876384) (lf 4765294601) (lf 4765294601)) (lf 3318163) (lf 8265060165114212745244)) (node (node (lf 10994736874783047434250) (lf 7231754255613330292744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1080978823360118928) (lf 7674737355146901635140) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3359067) (lf 918826689671823400)))) (node (node (node (node (lf 286739) (lf 7084360466799689891884) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 1071931485487104008) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 8781623065464292442182) (lf 52232641372183) (lf 52232641372183)) (lf 3441003)) (node (node (lf 385055) (lf 7822284277342989189172) (lf 385055) (lf 385055)) (node (lf 12148162724) (lf 1044942875085275148) (lf 12148162724) (lf 12148162724)) (lf 7181492323) (lf 1008905281637974068)) (node (node (lf 12282224791) (lf 954863183272247350) (lf 12282224791) (lf 12282224791)) (node (lf 35738356162593) (lf 8781541974282720559126) (lf 35738356162593) (lf 35738356162593)) (lf 1080995317645164718) (lf 7084306414808068325404)) (node (node (lf 55528894308389) (lf 981901275053113428) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634004080183119200394) (lf 7969876236634862157862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162391) (lf 8855446047466539712540))) (node (node (node (lf 872488965) (lf 819749696892747820) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1044931879700398088) (lf 16040452263) (lf 16040452263)) (lf 15034163412) (lf 3408249)) (node (node (lf 7600842271574581133446) (lf 8855355988668131672116) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8781325800401094754324) (lf 105015642742935) (lf 105015642742935)) (lf 131407277777095) (lf 100062269456395)) (node (node (lf 14698143899) (lf 1053942376416755766) (lf 14698143899) (lf 14698143899)) (node (lf 14161600707) (lf 7969786158045244817434) (lf 14161600707) (lf 14161600707)) (lf 974931) (lf 6715425576528734748700)) (node (node (lf 56628540153895) (lf 1053965465221333078) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 8781541985277836836906) (lf 5436465223) (lf 5436465223)) (lf 3162411) (lf 8043591156435308150824))) (node (node (node (lf 581639) (lf 8265096202707324796972) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 1044953869933281288) (lf 106114751766673) (lf 106114751766673)) (lf 1843405) (lf 819740903148535836)) (node (node (lf 1543675923) (lf 981883681524891700) (lf 1543675923) (lf 1543675923)) (node (lf 8120705065) (lf 1044953870738587668) (lf 8120705065) (lf 8120705065)) (lf 131957033582760) (lf 105561169854475)) (node (node (lf 4228128799) (lf 105561170034752) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 855780690384781344) (lf 116561454579844) (lf 116561454579844)) (lf 974935) (lf 819740900799725596)) (node (node (lf 2751766537) (lf 1053965466160939104) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 7969903263730184568880) (lf 1712209) (lf 1712209)) (lf 3391821) (lf 7527136365566029725736))) (node (node (node (lf 1400971) (lf 94566053871660) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 127552744325132) (lf 12282405043) (lf 12282405043)) (lf 1843297) (lf 92368037412904)) (node (node (lf 14295408787) (lf 7527136373262611120182) (lf 14295408787) (lf 14295408787)) (node (lf 368669) (lf 8781415873493153955862) (lf 368669) (lf 368669)) (lf 7584211051) (lf 8053768203)) (node (node (lf 10625612834976808796176) (lf 112156897624140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352517) (lf 127557845057568) (lf 5973352517) (lf 5973352517)) (lf 3227913) (lf 8855355975473992138780)) (node (node (lf 15771984035) (lf 1044916486537379848) (lf 15771984035) (lf 15771984035)) (node (lf 5839167571) (lf 1044946177378304068) (lf 5839167571) (lf 5839167571)) (lf 3490139) (lf 954855486690852904)))) (node (node (node (node (lf 1138821) (lf 8043591158634331406380) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 7969732104954111623176) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 8191291228506517274698) (lf 1777753) (lf 1777753)) (lf 3375473)) (node (node (lf 1187975) (lf 864790091213045812) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 8781541968785162420236) (lf 1499191) (lf 1499191)) (lf 15772442819) (lf 1053941275965161479)) (node (node (lf 14563860617) (lf 1008906378532274230) (lf 14563860617) (lf 14563860617)) (node (lf 12953567408) (lf 8781587010278994346006) (lf 12953567408) (lf 12953567408)) (lf 202317723713616) (lf 6641602571436743295004)) (node (node (lf 99517145063587) (lf 1008922872817385556) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921925) (lf 1044943976341749798) (lf 44535388921925) (lf 44535388921925)) (lf 3326231) (lf 85769960849436))) (node (node (node (lf 9463472261) (lf 7527136367765052981292) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 7674728314962298044424) (lf 62126769446953) (lf 62126769446953)) (lf 1558297154224275482) (lf 3506553)) (node (node (lf 3288473613) (lf 8265096207105371308084) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 1044926382947483668) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 131407143526567) (lf 954868683179196480)) (node (node (lf 18143888236557) (lf 8486421113790339317824) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1044942876024799258) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023651) (lf 810733700605444124)) (node (node (lf 127005875298467) (lf 8053882966) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1044957170749915178) (lf 6375989323) (lf 6375989323)) (lf 3309875) (lf 8633886966795087544360))) (node (node (node (lf 1630343) (lf 981879282807259180) (lf 1630343) (lf 1630343)) (node (lf 132504104607913) (lf 7231799293808627335180) (lf 132504104607913) (lf 132504104607913)) (lf 1679517) (lf 954848888546885643)) (node (node (lf 5570224147) (lf 8486511179185817124916) (lf 5570224147) (lf 5570224147)) (node (lf 12819259547) (lf 972859988789952534) (lf 12819259547) (lf 12819259547)) (lf 61030076604459) (lf 1008922873824018516)) (node (node (lf 4228112407) (lf 8634085138372831739968) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1071953475719790624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577773750) (lf 7822284264148849655836)) (node (node (lf 128104447402149) (lf 131949449314404) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395921) (lf 1044953872617635888) (lf 53331750395921) (lf 53331750395921)) (lf 3391829) (lf 8265006128515753967656))) (node (node (node (lf 80999653353768227677749252) (lf 7084369478396991160372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 1044926382410612748) (lf 1499315) (lf 1499315)) (lf 1585320401457315920) (lf 819754097288069172)) (node (node (lf 12147925125) (lf 8265006136212335362102) (lf 12147925125) (lf 12147925125)) (node (lf 12953575607) (lf 1044931880639922198) (lf 12953575607) (lf 12953575607)) (lf 7449960527) (lf 123153356161035)) (node (node (lf 2617548835) (lf 1080976068271964236) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061658427460) (lf 1044926384021225508) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 3195149) (lf 954848889621086236)) (node (node (lf 3020251173) (lf 7231799291609604079624) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 1044953873959813188) (lf 14295916691) (lf 14295916691)) (lf 3440993) (lf 92365688324136)))) (node (node (node (node (lf 1204359) (lf 8855247897879028072492) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 7231871349203642138632) (lf 11879702699) (lf 11879702699)) (node (lf 6510288983) (lf 8191327260602071187536) (lf 6510288983) (lf 6510288983)) (lf 3482023)) (node (node (lf 1302667) (lf 864790092555223092) (lf 1302667) (lf 1302667)) (node (lf 4228309031) (lf 7969930265536739541004) (lf 4228309031) (lf 4228309031)) (lf 1603336999258325028) (lf 98964099989515)) (node (node (lf 118757323341960) (lf 8634058111277509328950) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581232) (lf 1071984264730230806) (lf 1581232) (lf 1581232)) (lf 132507191877809) (lf 7822194192156302082076)) (node (node (lf 99517145063557) (lf 8634112170965712289876) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495239061920104516) (lf 8191327237512327004198) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3178785) (lf 6715389554328785485864))) (node (node (node (lf 11074117765) (lf 8265006130714777223212) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 7674737322161552801800) (lf 106114751783085) (lf 106114751783085)) (lf 122610245066907) (lf 3359103)) (node (node (lf 3288604689) (lf 954862085102796852) (lf 3288604689) (lf 3288604689)) (node (lf 3691421737) (lf 7305703368091958116372) (lf 3691421737) (lf 3691421737)) (lf 9076870068535266394310) (lf 105559827677191)) (node (node (lf 18143888187405) (lf 954868680830386240) (lf 18143888187405) (lf 18143888187405)) (node (lf 5704884293) (lf 8191327230915257237530) (lf 5704884293) (lf 5704884293)) (lf 1728691) (lf 8633886960198017777692)) (node (node (lf 8486322024707295297670) (lf 1008926170010091610) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 1044939578966261808) (lf 14027448523) (lf 14027448523)) (lf 3309885) (lf 7527091329569755938856))) (node (node (node (lf 11342585993) (lf 94566053756972) (lf 11342585993) (lf 11342585993)) (node (lf 8855234388183685070992) (lf 7969669056758351577100) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6510338135) (lf 85769960259595)) (node (node (lf 12013707411) (lf 1035926877187637300) (lf 12013707411) (lf 12013707411)) (node (lf 12752142490) (lf 6272640665065582018582) (lf 12752142490) (lf 12752142490)) (lf 131407411962059) (lf 116557293224020)) (node (node (lf 12819095707) (lf 1080969471202197568) (lf 12819095707) (lf 12819095707)) (node (lf 126457663250566) (lf 972885277557686304) (lf 126457663250566) (lf 126457663250566)) (lf 210014640521278) (lf 8486367050803601473564)) (node (node (lf 1044931881915957412) (lf 5534653800828964536328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132506252353741) (lf 7969885257028256448574) (lf 132506252353741) (lf 132506252353741)) (lf 3359063) (lf 8855301938875533361192))) (node (node (node (lf 95118293082253) (lf 8043600170231632674868) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 7674611223571009454092) (lf 1466515) (lf 1466515)) (lf 123710025179345) (lf 864790088797028363)) (node (node (lf 117110136348821) (lf 8855301946572114755638) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292335) (lf 1044939577221431318) (lf 12819292335) (lf 12819292335)) (lf 132507192090799) (lf 8053882891)) (node (node (lf 12013838499) (lf 1080976068808933452) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1044953871812329508) (lf 58829979623499) (lf 58829979623499)) (lf 3211535) (lf 1008892084881113116)) (node (node (lf 97318390292621) (lf 8191029983444245594120) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 1044946177512521798) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3391845) (lf 1008898683561574440))))) (node (node (node (node (node (lf 286725) (lf 1053934679835361320) (lf 286725) (lf 286725)) (node (lf 95119165653132) (lf 747672307484590088) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307415701) (lf 8781587036667273412678) (lf 119311307415701) (lf 119311307415701)) (lf 3424615)) (node (node (lf 7526974222789667537028) (lf 8855256909476329340980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557072917) (lf 1044931879968833548) (lf 3557072917) (lf 3557072917)) (lf 7181475939) (lf 954862086109429812)) (node (node (lf 10256777031044682629126) (lf 8855355989767643299894) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592289) (lf 7674737329858134196246) (lf 4362592289) (lf 4362592289)) (lf 1080995317913796782) (lf 6346436651858344083484)) (node (node (lf 1351717) (lf 1080980466318360660) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 7305793449980110340134) (lf 129207314784459) (lf 129207314784459)) (lf 3195157) (lf 1008892085149630492))) (node (node (node (lf 1597587) (lf 819749695953223724) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 8781397851398063046664) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 1071984269159415896) (lf 8120901717) (lf 8120901717)) (lf 3506547)) (node (node (lf 1433759) (lf 918833286741590068) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 8781623033578455236620) (lf 105015642841255) (lf 105015642841255)) (lf 13208400242012121219110) (lf 954863185621057590)) (node (node (lf 10671595675) (lf 1053942375477182518) (lf 10671595675) (lf 10671595675)) (node (lf 14161584323) (lf 7453232287984164061210) (lf 14161584323) (lf 14161584323)) (lf 1085498367650955440) (lf 8633850931400998748188)) (node (node (lf 810740302977712260) (lf 119853479051350) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 936861435992506508) (lf 7969786166841337839658) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211559) (lf 7527082322370501181480))) (node (node (node (lf 73735) (lf 864785694508711980) (lf 73735) (lf 73735)) (node (lf 106114751766697) (lf 7969930263337716285448) (lf 106114751766697) (lf 106114751766697)) (lf 1794253) (lf 3506559)) (node (node (lf 11879456905) (lf 1053941275965440052) (lf 11879456905) (lf 11879456905)) (node (lf 4362510377) (lf 7969885233938512265236) (lf 4362510377) (lf 4362510377)) (lf 9076870067985174806694) (lf 1053947875249963072)) (node (node (lf 1302559) (lf 105559827857472) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 127554489204768) (lf 55531042021381) (lf 55531042021381)) (lf 8121147479) (lf 7822239228152575868956)) (node (node (lf 26940786663433) (lf 1080987063388242016) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 7674737344151785357360) (lf 14966972615) (lf 14966972615)) (lf 3457353) (lf 819747497869492264))) (node (node (node (lf 614411) (lf 1008900881242652716) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 891789696731185164) (lf 3691421747) (lf 3691421747)) (lf 123160269373598) (lf 918826692020633640)) (node (node (lf 1220629) (lf 8855491096656953032756) (lf 1220629) (lf 1220629)) (node (lf 532509) (lf 1044926383081701398) (lf 532509) (lf 532509)) (lf 130857655943338) (lf 126452897726550)) (node (node (lf 53328528793629) (lf 8855392030659290234956) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352519) (lf 972891874627551264) (lf 5973352519) (lf 5973352519)) (lf 3350935) (lf 918820092602056732)) (node (node (lf 11745468587) (lf 7453115184498247565320) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670224) (lf 7969885260326791331908) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3391835) (lf 8633995053186144632872)))) (node (node (node (node (lf 548899) (lf 7527082324569524437036) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 6125057697579801018376) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 1044957172628963398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457387)) (node (node (lf 647215) (lf 864790090273521716) (lf 647215) (lf 647215)) (node (lf 12148162708) (lf 7674737324360576057356) (lf 12148162708) (lf 12148162708)) (lf 15772475619) (lf 98962757812231)) (node (node (lf 819742003734659206) (lf 8634031089679745056822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532529) (lf 7674755344256643710998) (lf 532529) (lf 532529)) (lf 1076488969238724782) (lf 8264898035527627112476)) (node (node (lf 55528894341157) (lf 1008922871475208276) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 7674737338654227218470) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227927) (lf 1008892086491807772))) (node (node (node (lf 1409392645) (lf 8633895976193365557292) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 1044939576281907208) (lf 16040583343) (lf 16040583343)) (lf 1794139) (lf 3424633)) (node (node (lf 1187857) (lf 918833288083767348) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 7969687075554907602964) (lf 135802505322647) (lf 135802505322647)) (lf 131407277777063) (lf 1080963975187660854)) (node (node (lf 8043492070650799079562) (lf 1080963974181027894) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 1044931880908357658) (lf 15235342531) (lf 15235342531)) (lf 811091) (lf 7084360458003596869660)) (node (node (lf 88858040197222780681601030) (lf 1080987063388209238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 7674755355251759988778) (lf 6376005711) (lf 6376005711)) (lf 3178801) (lf 8264952085320225423400))) (node (node (node (lf 1122439) (lf 954857685714108460) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 1044957168468213768) (lf 132504104607917) (lf 132504104607917)) (lf 1843357) (lf 918820090991050759)) (node (node (lf 1812111379) (lf 8634058110177997701172) (lf 1812111379) (lf 1812111379)) (node (lf 1405158271735988264) (lf 6125012669280108625942) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 15638249640) (lf 112159246712908)) (node (node (lf 6375612447) (lf 981890278594658368) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366468) (lf 891809487940616224) (lf 116561924366468) (lf 116561924366468)) (lf 974903) (lf 8633895967397272535068)) (node (node (lf 3288670217) (lf 1080987063925211232) (lf 3288670217) (lf 3288670217)) (node (lf 6510223437) (lf 7969930285327948841008) (lf 6510223437) (lf 6510223437)) (lf 3490125) (lf 7822284270745919422504))) (node (node (node (lf 1663115) (lf 1035922480349102124) (lf 1663115) (lf 1663115)) (node (lf 1482931) (lf 1044925282898968588) (lf 1482931) (lf 1482931)) (lf 53332690018337) (lf 92367030124555)) (node (node (lf 117110136283283) (lf 7822284278442500816950) (lf 117110136283283) (lf 117110136283283)) (node (lf 1423172670111186972) (lf 7305703369191469744150) (lf 1423172670111186972) (lf 1423172670111186972)) (lf 7584211047) (lf 119855828107354)) (node (node (lf 10625756950164884652048) (lf 112158239801420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436383241) (lf 130857453862944) (lf 5436383241) (lf 5436383241)) (lf 3260681) (lf 918820093944234012)) (node (node (lf 8633859947400709554314) (lf 5682272789415183171592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 7969930296323065118788) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 8634031081983163662376)))) (node (node (node (node (lf 1204357) (lf 8264952087519248678956) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 1044925282630533128) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348821) (lf 8781587038866296668234) (lf 53332287348821) (lf 53332287348821)) (lf 3408241)) (node (node (lf 1302673) (lf 8486367063997741006900) (lf 1302673) (lf 1302673)) (node (lf 4228309043) (lf 7674755338759085572108) (lf 4228309043) (lf 4228309043)) (lf 15772442787) (lf 1053941275965161483)) (node (node (lf 14563844233) (lf 1053942375477067830) (lf 14563844233) (lf 14563844233)) (node (lf 12953567408) (lf 8191327228716233981974) (lf 12953567408) (lf 12953567408)) (lf 202317723713584) (lf 6715389547731715719196)) (node (node (lf 99517413499043) (lf 1053958868151599188) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921869) (lf 1044946175365038118) (lf 44535388921869) (lf 44535388921869)) (lf 3244315) (lf 1053928082765594652))) (node (node (node (lf 10000343173) (lf 7822284272944942678060) (lf 10000343173) (lf 10000343173)) (node (lf 62125695639569) (lf 7969876220142187741192) (lf 62125695639569) (lf 62125695639569)) (lf 1558297154224209946) (lf 3187075)) (node (node (lf 5435957261) (lf 954862083760619572) (lf 5435957261) (lf 5435957261)) (node (lf 1107986125593821334) (lf 6494019607249497178132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 127008828350631) (lf 105562176667712)) (node (node (lf 2214830107) (lf 918839885153534016) (lf 2214830107) (lf 2214830107)) (node (lf 1613893) (lf 7674737332057157451802) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 8264952078723155656732)) (node (node (lf 6715398561535624495238) (lf 126451891093590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731147) (lf 1071984266072408106) (lf 7449731147) (lf 7449731147)) (lf 3178809) (lf 8855247895680004816936))) (node (node (node (lf 1122313) (lf 1008900880974135340) (lf 1122313) (lf 1122313)) (node (lf 132504104607889) (lf 7305586270103599759372) (lf 132504104607889) (lf 132504104607889)) (lf 1008926177527169180) (lf 1008892087498440732)) (node (node (lf 3422773267) (lf 8634085131775761973300) (lf 3422773267) (lf 3422773267)) (node (lf 12819194011) (lf 127553415413782) (lf 12819194011) (lf 12819194011)) (lf 1630363545429098570) (lf 116557293060180)) (node (node (lf 6375596055) (lf 1008911877701107776) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 972881979022753824) (lf 127007486173379) (lf 127007486173379)) (lf 206716307161176) (lf 864776896133988380)) (node (node (lf 97318121808009) (lf 1053968764695822438) (lf 97318121808009) (lf 97318121808009)) (node (lf 7584096337) (lf 8781623053369664536624) (lf 7584096337) (lf 7584096337)) (lf 3424597) (lf 864783494143279144))) (node (node (node (lf 81000833945388945089052676) (lf 7527091336166825705524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 6494019602851450667020) (lf 12282388643) (lf 12282388643)) (lf 1585320401457315872) (lf 819754091852234763)) (node (node (lf 14295408773) (lf 864791190724673590) (lf 14295408773) (lf 14295408773)) (node (lf 12953575599) (lf 8781442895090918227990) (lf 12953575599) (lf 12953575599)) (lf 7449960495) (lf 131950455947364)) (node (node (lf 2886000675) (lf 112158239916108) (lf 2886000675) (lf 2886000675)) (node (lf 1477229060987322376) (lf 1044931881579446308) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 3244301) (lf 8634031075386093895708)) (node (node (lf 3288703013) (lf 7305586267904576503816) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 8781623064364780814404) (lf 14698569923) (lf 14698569923)) (lf 3490145) (lf 1053934678895673384)))) (node (node (node (node (lf 1335431) (lf 810742498980167724) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 7305658325498614562824) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 1044953874765119568) (lf 66526963769431) (lf 66526963769431)) (lf 3506545)) (node (node (lf 1433739) (lf 7822338320538517733428) (lf 1433739) (lf 1433739)) (node (lf 4228309015) (lf 1044949472155140108) (lf 4228309015) (lf 4228309015)) (lf 195719848296484) (lf 98965375615028)) (node (node (lf 14496743560) (lf 981884782378696758) (lf 14496743560) (lf 14496743560)) (node (lf 1597507) (lf 747682203089240090) (lf 1597507) (lf 1597507)) (lf 132506789224625) (lf 774704903586414620)) (node (node (lf 99517413499013) (lf 1035944470581657684) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495239061920104460) (lf 1044953871946547238) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3211553) (lf 7084324435803647606824))) (node (node (node (lf 13221601413) (lf 864785693166534700) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 7969885227341442498568) (lf 132503030849709) (lf 132503030849709)) (lf 122610245001371) (lf 3383707)) (node (node (lf 5436088337) (lf 981883680853770292) (lf 5436088337) (lf 5436088337)) (node (lf 8120623157) (lf 7969786154746709934100) (lf 8120623157) (lf 8120623157)) (lf 9076870068535266394278) (lf 105562176782400)) (node (node (lf 2214830101) (lf 8634031095177303195712) (lf 2214830101) (lf 2214830101)) (node (lf 6778626117) (lf 8781650062872800903194) (lf 6778626117) (lf 6778626117)) (lf 135255098540210) (lf 8855247889082935050268)) (node (node (lf 1384489) (lf 1008926171352268890) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 7305793455477668479024) (lf 14027448519) (lf 14027448519)) (lf 3350935) (lf 7822239234749645635624))) (node (node (node (lf 756683911430455428) (lf 8265123224305089069100) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497320592) (lf 1044917586317459468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6510338079) (lf 819747500218302504)) (node (node (lf 14161191059) (lf 1053941275965554740) (lf 14161191059) (lf 14161191059)) (node (lf 12752076954) (lf 7305658333195195957270) (lf 12752076954) (lf 12752076954)) (lf 131407411962027) (lf 116556286296075)) (node (node (lf 14966579355) (lf 105561170149440) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 127556502716448) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 210014103650366) (lf 8633941003393546321948)) (node (node (lf 1044928033423917192) (lf 5682227753418909384712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353681) (lf 1044953873557159998) (lf 132506252353681) (lf 132506252353681)) (lf 3408215) (lf 864783495485456424))) (node (node (node (lf 95118293049477) (lf 8264961099116549947444) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8781415867995595816972) (lf 1482805) (lf 1482805)) (lf 15101272273) (lf 864790093830291508)) (node (node (lf 7822230220957683957892) (lf 864791192066850870) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292319) (lf 7305793441184017317910) (lf 12819292319) (lf 12819292319)) (lf 132507192058031) (lf 1080990363466727526)) (node (node (lf 15235063971) (lf 981901273039814740) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1044957170347261988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3244303) (lf 85768618557468)) (node (node (lf 95119232770189) (lf 1044917586049024008) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522515988) (lf 8781560015069509140550) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3424613) (lf 1053934678895788072))))) (node (node (node (node (node (lf 548871) (lf 1080956277599633448) (lf 548871) (lf 548871)) (node (lf 96768634421388) (lf 936823494652723208) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232775721031) (lf 8191327255104513048646) (lf 52232775721031) (lf 52232775721031)) (lf 3359083)) (node (node (lf 7527046280383705464964) (lf 819754096281436212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557072917) (lf 8781442889593360089100) (lf 3557072917) (lf 3557072917)) (lf 6778806339) (lf 98965106901044)) (node (node (lf 10256777044239291965446) (lf 918834387595395126) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592305) (lf 7969885235038023893014) (lf 4362592305) (lf 4362592305)) (lf 8855513644349823500462) (lf 6641584557038233780252)) (node (node (lf 29140078370853) (lf 116556286312532) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 7453367402570055188518) (lf 129207314768067) (lf 129207314768067)) (lf 3227925) (lf 8486511165991677591580))) (node (node (node (lf 1597603) (lf 8043600165833586163756) (lf 1597603) (lf 1597603)) (node (lf 16040452267) (lf 1044928581165465608) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 1071984269562069086) (lf 8120967257) (lf 8120967257)) (lf 3252619)) (node (node (lf 1695903) (lf 8486421107193269551156) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 1071984264059142156) (lf 105015642841239) (lf 105015642841239)) (lf 13208400238163494748198) (lf 100064618528822)) (node (node (lf 10537361555) (lf 100063612010550) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 7674593216869081333786) (lf 15235326147) (lf 15235326147)) (lf 132506722107568) (lf 8855211860285916020764)) (node (node (lf 810742502000967812) (lf 119854821228630) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1695823) (lf 1044942877098541098) (lf 1695823) (lf 1695823)) (lf 3260711) (lf 7822230227550390878248))) (node (node (node (lf 188423) (lf 918828890037256236) (lf 188423) (lf 188423)) (node (lf 97318390276241) (lf 8191291192222633558024) (lf 97318390276241) (lf 97318390276241)) (lf 1794205) (lf 774704900767711239)) (node (node (lf 14026940553) (lf 98964100268084) (lf 14026940553) (lf 14026940553)) (node (lf 8120705077) (lf 8781541973183208931348) (lf 8120705077) (lf 8120705077)) (lf 132506789404841) (lf 1080969472745799744)) (node (node (lf 2214846491) (lf 1035933474257289280) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366530) (lf 792726996127137824) (lf 116561924366530) (lf 116561924366530)) (lf 8121147447) (lf 819740899860201500)) (node (node (lf 2751782921) (lf 123153356193888) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 7969885249331675054128) (lf 16040714439) (lf 16040714439)) (lf 3162443) (lf 8855256902879259574312))) (node (node (node (lf 1155211) (lf 1008900882584829996) (lf 1155211) (lf 1155211)) (node (lf 3691405347) (lf 936825693675978764) (lf 3691405347) (lf 3691405347)) (lf 123160269275294) (lf 954855489039663144)) (node (node (lf 10182836931262867980292) (lf 1053941276905127988) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 434221) (lf 8781397859094644441110) (lf 434221) (lf 434221)) (lf 129207784521898) (lf 131950455947350)) (node (node (lf 53328528777233) (lf 954875279242330188) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436399625) (lf 1071971067906097184) (lf 5436399625) (lf 5436399625)) (lf 3482023) (lf 8486421093999130017820)) (node (node (lf 129204361732267) (lf 7674476113383164837896) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898653840) (lf 1044943978355015748) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3440987) (lf 918826691014000680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822230229749414133804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 6493992579054663139336) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 8781650087062056714310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3506539)) (node (node (lf 81605370723245044590002182) (lf 8043645206227906461748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 99517749035156) (lf 7969885229540465754124) (lf 99517749035156) (lf 99517749035156)) (lf 15504007363) (lf 98962757812235)) (node (node (lf 10134659209) (lf 8855392018564662329398) (lf 10134659209) (lf 10134659209)) (node (lf 532513) (lf 7969930271034297679894) (lf 532513) (lf 532513)) (lf 1974385) (lf 756690506016423964)) (node (node (lf 88253503491431971867082756) (lf 8634085149367948017748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478159274122) (lf 7969885243834116915238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3277079) (lf 1053928081826021404))) (node (node (node (lf 4630618117) (lf 8855256905078282829868) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 7305793433487435923464) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3449251)) (node (node (lf 1140957193) (lf 954862082821095476) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 972858889278324756) (lf 855784546461073558) (lf 855784546461073558)) (lf 135805324288199) (lf 100064618807350)) (node (node (lf 1286173) (lf 7822338327135587500096) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 7674728324857902694426) (lf 14161633475) (lf 14161633475)) (lf 679987) (lf 7527082315773431414812)) (node (node (lf 88859811120682653817520134) (lf 123153356161110) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 1044953872214982698) (lf 7449747535) (lf 7449747535)) (lf 3211569) (lf 810740298614734888))) (node (node (node (lf 1237127) (lf 8634031084182186917932) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 1071984263790706696) (lf 132503030833297) (lf 132503030833297)) (lf 1745101) (lf 918820090991050763)) (node (node (lf 1812127763) (lf 981883682867068980) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058732654632) (lf 747680004065984534) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 16108036264) (lf 112158239719435)) (node (node (lf 2080595991) (lf 981890279936835648) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 972874282441244704) (lf 1630279) (lf 1630279)) (lf 7986667575) (lf 819740902141902876)) (node (node (lf 97318121824421) (lf 126451891093604) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965261) (lf 8781587024572645507120) (lf 7583965261) (lf 7583965261)) (lf 3342673) (lf 864783493203755048))) (node (node (node (lf 1155085) (lf 1053936878858616876) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7231871351402665394188) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 94567060668460)) (node (node (lf 12147990677) (lf 864791189785149494) (lf 12147990677) (lf 12147990677)) (node (lf 1564735) (lf 7674638250666331865110) (lf 1564735) (lf 1564735)) (lf 7584211023) (lf 119854821228555)) (node (node (lf 10625756967207516225552) (lf 1008918473428697164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973254153) (lf 6494001601647080685604) (lf 5973254153) (lf 5973254153)) (lf 3293449) (lf 954848888681562140)) (node (node (lf 1417261) (lf 675614713043927048) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1044949475913236548) (lf 6107619411) (lf 6107619411)) (lf 3375457) (lf 981877083784003624)))) (node (node (node (node (lf 1335429) (lf 810742497637990444) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 6272640657369000624136) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 1044953874362466378) (lf 5973401685) (lf 5973401685)) (lf 3441009)) (node (node (lf 1433745) (lf 8633941016587685855284) (lf 1433745) (lf 1433745)) (node (lf 3691405351) (lf 7969903243938975268876) (lf 3691405351) (lf 3691405351)) (lf 195719848542276) (lf 98964099989511)) (node (node (lf 10067542152) (lf 100063611895862) (lf 10067542152) (lf 10067542152)) (node (lf 1581246) (lf 1044953870872805398) (lf 1581246) (lf 1581246)) (lf 202317723467824) (lf 7084324429206577840156)) (node (node (lf 99517413531813) (lf 1080980466318475348) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 8191291208715307974694) (lf 42336231399437) (lf 42336231399437)) (lf 3277083) (lf 1080949680529866780))) (node (node (node (lf 11074084997) (lf 864785692227010604) (lf 11074084997) (lf 11074084997)) (node (lf 91880723694654925561987088) (lf 8191237149027105013768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1558295504352788506) (lf 3219847)) (node (node (lf 2214731785) (lf 8634031088580233429044) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 8781415872393642328084) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 135805726941383) (lf 981890280943468608)) (node (node (lf 15944730714125) (lf 954868679890862144) (lf 15944730714125) (lf 15944730714125)) (node (lf 6778560579) (lf 8781541976481743814682) (lf 6778560579) (lf 6778560579)) (lf 2023603) (lf 810733701544968220)) (node (node (lf 8486285992611741450374) (lf 128650914381910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731143) (lf 7674701315354766327856) (lf 7449731143) (lf 7449731143)) (lf 3227961) (lf 810740299956912168))) (node (node (node (lf 9740061023700435124228) (lf 94564711579692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7084346957107568115856) (lf 7453160222693544607756) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53332690034775) (lf 1008892087766876188)) (node (node (lf 10134659219) (lf 8855446060660679245876) (lf 10134659219) (lf 10134659219)) (node (lf 12013887643) (lf 1071939182068498454) (lf 12013887643) (lf 12013887643)) (lf 1630363545429098538) (lf 1035944471588290644)) (node (node (lf 6375858207) (lf 1035933474257403968) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 891820483057057824) (lf 113263053914246) (lf 113263053914246)) (lf 210014640652382) (lf 8265006121918684200988)) (node (node (lf 128104984289445) (lf 1080990362460094566) (lf 128104984289445) (lf 128104984289445)) (node (lf 101553901350691461298487312) (lf 1071984266475061296) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3473749) (lf 8486367057400671240232))) (node (node (node (lf 81000834017446539126980612) (lf 7822239241346715402292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 7231889365801174908940) (lf 12282388627) (lf 12282388627)) (lf 1585320401054597152) (lf 864790088797028359)) (node (node (lf 14295670933) (lf 8486367065097252634678) (lf 14295670933) (lf 14295670933)) (node (lf 12953575583) (lf 7674701301061115166742) (lf 12953575583) (lf 12953575583)) (lf 132507192090855) (lf 131948912345099)) (node (node (lf 11208532131) (lf 1035940072535146572) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061658411016) (lf 1044939578160955428) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 3293453) (lf 8855392004271011168284)) (node (node (lf 3020201997) (lf 7453160220494521352200) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 1071984267817238596) (lf 14698569875) (lf 14698569875)) (lf 3514795) (lf 92367030501416)))) (node (node (node (node (lf 1597575) (lf 7084369473998944649260) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 7453232278088559411208) (lf 12819243183) (lf 12819243183)) (node (lf 8120901719) (lf 8781623070961850581072) (lf 8120901719) (lf 8120901719)) (lf 3359091)) (node (node (lf 1695883) (lf 918833285802065972) (lf 1695883) (lf 1695883)) (node (lf 3691307031) (lf 8781587004781436207116) (lf 3691307031) (lf 3691307031)) (lf 1892455) (lf 864791193073483830)) (node (node (lf 14496727176) (lf 1008906378800791606) (lf 14496727176) (lf 14496727176)) (node (lf 5033746499) (lf 972862187813208090) (lf 5033746499) (lf 5033746499)) (lf 132507124957392) (lf 8264916049926136627228)) (node (node (lf 6641602578041397330052) (lf 8855491114249139077204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495237412451287052) (lf 1071984265803972646) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244321) (lf 774711502937882664))) (node (node (node (lf 11074183301) (lf 8486367059599694495788) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783081) (lf 1044943974328483848) (lf 106114751783081) (lf 106114751783081)) (lf 999919527894007962) (lf 3408255)) (node (node (lf 5436219409) (lf 1008905279020646452) (lf 5436219409) (lf 5436219409)) (node (lf 4362526761) (lf 1044931880505704468) (lf 4362526761) (lf 4362526761)) (lf 8781695141208057757862) (lf 105559827677195)) (node (node (lf 2214830093) (lf 954868682172563520) (lf 2214830093) (lf 2214830093)) (node (lf 6778691653) (lf 127554354970656) (lf 6778691653) (lf 6778691653)) (lf 2023543) (lf 810733702887145500)) (node (node (lf 26940786663461) (lf 1053962166686482522) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 7674728336952530599984) (lf 16040730831) (lf 16040730831)) (lf 3211591) (lf 819747496929968168))) (node (node (node (lf 106507) (lf 8486484153190006341676) (lf 106507) (lf 106507)) (node (lf 8855301943827497287824) (lf 8781325796003048243212) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6376087639) (lf 819747494782369803)) (node (node (lf 10403111059) (lf 1080962874132430900) (lf 10403111059) (lf 10403111059)) (node (lf 11946770586) (lf 7453232285785140805654) (lf 11946770586) (lf 11946770586)) (lf 131407411765419) (lf 119855827861590)) (node (node (lf 12819095703) (lf 1035933475465379904) (lf 12819095703) (lf 12819095703)) (node (lf 5436399685) (lf 936857579513495584) (lf 5436399685) (lf 5436399685)) (lf 3195139) (lf 8855301932278463594524)) (node (node (lf 1044931881915957384) (lf 630578716770140168) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1080987069898670284) (lf 8781623061066245931070) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3424599) (lf 7822338313941447966760))) (node (node (node (lf 112711552835717) (lf 819754094939258932) (lf 112711552835717) (lf 112711552835717)) (node (lf 434227) (lf 7010555458514021908492) (lf 434227) (lf 434227)) (lf 123709958062288) (lf 918833285130780679)) (node (node (lf 1237015) (lf 7822338321638029361206) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 7453367393773962166294) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407411994831) (lf 126452897874022)) (node (node (lf 11476983971) (lf 1008922871206690900) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1044928583178731558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3260687) (lf 1053928081825906716)) (node (node (lf 97318390243469) (lf 693629111553441800) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 7969930297422576746566) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457381) (lf 92367030616104))))))
set_option maxRecDepth 524288 in
private def p19052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33262ec86330aa9331e2e9845b198b17c42394cc388b210d2660c62b0aa90e3e11e838e997f093418d4cbd849a0c6265dc1e909c532e60f482d8996f07a465ac26d05b132ce0bc81ec9963019402f839c995f01940318cac873b0f441ce4cad890a136221bc3ed086d188e00a819e80e705ac311807294ff083c10c8a7e995700b402380b1193e040c651c58b0ae1327e09d807298971234270458381660e5c01785828a0f00cc042443b8442146c1df850681c710ec0714c4380e6188c0b64077816a00bc1cc807686bb12541ae44b1896212dc29e408788a6021a196c32d065614f2620c5ff0bce10c261fc3ed086130ae135828a95330ebc54c4843875a023a31ec04f02be02aa31cc151024518de17b80aa8c6b142c284862f891a139a27cc4f90155189e06b810c8c4b0ef41ad46238ae6167230fc03700b9186e193834a8b4f00ac0998c40878b0f141ad457580e6039c2c3857482eb169c0ba461186420d22306c22d0a1516262c4800e8b4f169c2d982cc8c0f030402e4327864e0c9429e42b78bea11ca157c2af0a6e0ada2c7c05f0b1d160e02f858280830104621460581e630fa301c9431855040e0a481028b53014c2d4405786e2312a022c04500ad048e030812280ef017c03b407380be01ca1bec06506f90d4e0258352835f01240d74105808e0412083c047020d01d602f807483c7018c0f1437f80ca0dfa1f9c84307e517fe31786228bfb18bc30245df8c5e177a2fbc62f0bf9172e31c85ca8b6f189c2db45878c4e161a047c635011d171e31a85c68beb17dc2fa45eb8bee17aa2f0c5f70bc117662fb85d88b9b17dc2e645ed8c3618322e2c61b0b89173e30d85fe8ac318f42b045bd8c7a181a2ddc63d0c0516e62de85ce85db17b417642698bda09a22d9c6110b71168e31b85a28a63189429845618c3e14c2176c5bb05d909a62d98268801f15840074c41816e01146204175809205d2646c0cf008e32324b4c14712d1324e0288c9e98b701ac62d438980da0e22044c0670111021e0338086836b01440da438b80da0e2a0ddc051037506de02881b6837301440dc41ed80d607b2086c04f0219021603380848107019c04140e380d2038a096c06902590d66029835886b7014c1ad4c478652311a619c05118653106649805692d30184066813102450d762498028838b014c1ae4005838a001241cc45b10a5040e065810280bb013402e4621806e3102304c2c7107117260bb81a28b7f025404c84688b6304cc3b445a981920ef40554591881625a22c1c58300ed162630885888af3328c0b74175842205d22b7c5bf0ad318dc2e4438d80da0e321c7c24f015506b6036838e8173026412f408f8af2023a005c6390c4214c2002c0b9008a15bc2f685a9035a002c00285688adf01142b785910b6115ee047860902dd157e007808f0af6157a654c2210a1917062de85c08b07160c0474c93992605aa653c09504ad32961f784570865320e0288c82994716042cf4ca188b2315a647c067018607fc64745658aca173a64fc21d036932761778316990708746414c9b87ce11d264cc433192f18fc2f2c6390bc918b6317862c992b17842fb86448ba718e42e94c878a96116c2ad463b8c7a18ec63b409b812a026c64345ab8c6a16aa649c59f0ad7189c2b545738c6e15ca648c9ad0bf10a1629882850bf1323e01d80828b0715e431a85708acb023c2b285828aff011c2bf45b180ae000c08145638ac6023a2c7c073046e15cc31b85ae8b1b033c2bf43bb80da0eec055457d8afa023a2bfc57f011d1606313858c8afb1634313857c8aff15fc2c781028ac7160411cc2390ac616c22c5c6350b15165e3088596991b053c081457b8c6e15ea645c0bb191305ac04786099912166a2b4c10300ae162c31a85688b0b05ac073859d0c6e1612142c63d0c3d063e023810280630a14018818e835318fc0d0c6390c11005e0d08017035105d60ba81ac8b5b08dc04785ad191318d42bc4c878072020a642c0510452320e0bb81b48c33190c28a85678ace1862640c5410ab230d661a855498ff031412d4c57884e0f5462b41838302060c29e4c7d84a60c6a63dc05b023931e62a1855498ef15042ad4c7581de31ce135828c98cf319c23a4c718a821552637c2e50e4131b623a83eb0be617541fe4c6b8a9a156a634c47318cf174c31c85f098cb09b4631c0f70519188e31185308bab18bc2ea4c618ba2178e31e85e298bf103462ec5d10bb718f42ed4c5b844607b262cc5570a2618ec31e861298af155462ac47307cf18b431785f287bf0f7c04c83e698a7105c628c3eb07f5313e16d82df189b01ac0bc822503d91196194846498970d9451f435780a60d5a2c7c6110b1d3126136828a82fb027c051802882f705ec0be853c988f014c1e08356988b0ea41eb4c43804a0c9419380fd051214f2620c04d018a075402e4c3f81d206540144c3d8442142a232c06d07820e22230c465014e118261dc62b0bf718e42fd4c398a7614d40ac815b056530de1bd8436986b18a44d6c63d0c75038e071812c932330d44c88419135930d620e84231309210e17282eb10850fce3af82e30e4d0fc61f883f3005130ce0bf8223037530c622b83ef0861250e20f84271285244e20f8427122530be3e1841d0f7d30b616082cb0f8d30ae4a5841b12a930a61e783d512e1) (ReplayFast.packedGroup 6 0x1b2415e869e998b17946624df185961e9a6f7c2c7057a23b26c2c2c71b0937b615e88f09bd70b0444a4de98a9a0bc42ac4de791160b0443b4d999b32224a6ebcdd711213796160887a9bc7117c45f4de18a5215526efc5eb0c8a155a48dc2bd123512960e084a49bbb0ffc6edc5d90c011ce639c82e5112937662768c8081bf056406f812c9baf0b0443e4d9f85c21d823afc75f1b3d37561798c889b4f369c1fe4dd3878614226e8c2e90f29373e1778d8d82420b6a6c4cd8d1b11373630a85129b9715242768556837f33b428a81bf0949372617e82b28ebf0ba4170875e9b8f116422d897c9b8b0fb46944dc387f610341af84729b830bc466f4c6187da318421b4dbf858621f2630cc6107f536f62788c349b770cfc669862a9387270c4e5463d8c7a045a4e1c459138536e617487409b6f0b1416388049b6b178c2f74db3884610026b3cd67023936c612582069b5f0b1c15c86ae9b5b13ac61a4dab88b611d26d4c33f18a5369e2ec863318e136962758c809aff0b1c6bf4da3858e25126d0c2c71291367e39e82e51131367620c85549b37013408b4d99858221fa6cbc2c713a536562768cfc9b27272c163895292a30b1c4a8491f857a247a6c8c9cb057a24822bec0470af90d361a684989b1f0b243ec4d8d85d20b843ae4d8b9b160ba417087529b171cc4172888a9b131cec17288969b0f106c4c14d85857a23d26c1c2c10e55243615e890c9b03226444282c111d1195634582e90ca935fe15e88f892b30b1c4ac4227844e14226a9c423082a231a677c6790d320b043394c438162310a2c7c0b30b1d10462a28410894715242514be78a9633ba002c20b00090f2e1e58be69aa335446a944d589d6135264fc02d193d298e0ae8a628b2b00b42ca460785e231aa081c047020500ce019860681c705740714d7d85de0c626bdc3d108e535e611783189aef09cc1584d758a2e35ce117831a9ae3120c6984d6f890a34c26b6c21d037135ae29c84c09ad309b416d4c83839e320a6b3c627023d317601f80fc88230fac208841918b935962e983fc963f0d0c54c441188320fac2084a6985d20bac40e4131826229a458f4d63819211fa5f3c36717cd353e0ea84c3818a097a02bc4c31492015c52544c39a9e130a6b0c49d0a0f349c28a40c18182141a6afc179034535762488028986b150461a855698b705fc62d4045816e0112282c49307061382281c503015214126adc1e90401157e03080cf029e157a6accd590da610743684d598846106437040878126004404380829aaf0fb41fd4a63887a04b2039c0b100e504c609d813114c504160aa840b02092f9e5f3836d1805165609d80b100e9161e2c385948693007c0088449069135561af89f88acb006c008842901f90f5e2b283d6894713b42514d5397ce0dbc6044d5186c60da45f94d4f86d20d9c60e434988960d226a6ca3f06c228e2520c14902dd0e5e520839713cd352e0948c888987300c1b88c08897f130c29984be963b052458e400980120d4a37ec5410aad1bd61c284e08dcf028400d845302591b6600f80110696014c028804f0db21bd437e86e7067e0d4457e829f170935166a286a89a9333ac6a3c0e5022d350e1b3836d1a862e126a2c3d50d59350e00f801106952e461b38a4c9613014c028804f16120a7c5c84d418ab60ade15b864484af07e412b4d3f849a068a69ec051009e09ac15a4d3b9a5e331269cc5db0bdd322613982da8717052c1848c888307060c0da43318786136c198838a9a6f17b42f44d35867e34ce24284969a630cf424b44d588b234c4296852b09aa06a42ab4d3188b209846944d2f884234b619f8cd29a5717343004d2988b210c2040c081040500f601e80888c5f01b4035862e9a4f17dc30b4d25848a0c6a691c5db081d34860c4849c94b30f3c2894a539a4229641c98a529a430e541cb8b008b4f051c2d34d1f879a11ca68ec9ad0ab1346e1a184969a3314c468bc5d907f534561fe85d90a61344e1f683fc98bb31741fe4d1186f61362687c02b008918d631a84e49a1b121424c4d0b8c420c6a684c4590865341e2ff864094d304dc5344d05843a05dc0e781b69a071fac19e87de9a0317942f884748adf0ec418f83530ade0dfa591cb25072e2c8a67fc0f3052133f62a4855886b70f1c1ad4a2b99fa28ac0e38b8099fb070c0e68a228c7718ec3144a99890a126a54accfd015601a416f45c78a2a16ae2b3863086fb0df454f83b515290df61d48a9883c7053c0678122801b0ed42698213016a0e5403a85710b56171c1be800d03c533f60358225015533ee021802899f3123c2a8853c99ef026404b85088783056406f810c838b0f040e2457d829215f40834cf589ae33ce17781e105b109862f586450bd217b427584d50a52155a12cc261012e0962678c2f304e60b62671c30f19c533be675845b0ba226b42ab4c5987aa3162636c41518d933b6241849899d70fac20a83fc99d3120c2768499094a16ec2fc4cdf87d6337a633c3eb082a116c63383fc99cf18fc2418ce58bf61262671c41508b6321c23a8ce18bea191266fc415190e0ff42ea864099bb03bc1464cdb89d6156266cc22505fd071619481c4869b17dc3054347868e00641a64cd78252335613682de99a7174c2fd84970a5a0fea668c26d0519333e1298520999b07a416f4ccb87fa)) (q (ReplayFast.packedGroup 6 0x25464a888d09bcb388446c488f911e0b1c6f2488f9bda223a701ce17115936be70188ce83e739a431541f183e218542fd81a11a1a07cc77543399b5e3baa133c267090a39d2133c2e71d463bc44184101918e233c34d869711ce221c6a983eb08ae3294242854f1d963a3c2f38339068a04042ea85ff04ce33aa778cef10bcd30ee2aa8c3b1a190d362fd85d31a1a0d341fe4ef586f639da58fcddb163d3a3e74784329a3b3474309485d90ba2322779c54b07de117c64c855a9cc30dec6fb483b90763982778c2650a9e17fa69dc4211a753bbe46088dd18620dec22988a4914322f445888a10abb105470541a99dd606a42ae4eed990e0c1423a434d81ca06141474233807e17220fac2330a2907c6242851503e207d41a68eea9dd33ba444982e3102d20e622c88389dd7121426b4ee985c20b9c41e4ee788420cfc6ab4ed59a4e145a69dc3d51a753b3e0948ed49d1f3a3c207481387fe376c69941f7867e108440988a1079a11cc2f885fb0b962c7c0fb83a09d973b3c7654e51830a3122630c37b0686355c63085d7024217b472882de9dcb10841fd4ee39bb61272770c41307f93b7e1e7839a845708ac0c14edd814e0f8276dc61d08e53b660f08cb49daf09b466e4ed388b20fb413684231da6179c3208d0918ee04841778d689da7175476983fc9dab313c6244cc78842331c6294ed381ca0a32768c33b079a1084634cc691aad3b3e2f385d51aad18762fa861c99b30b7c66c82da9cdf17ac7374ecd89d615342ab4e9b8a8a332462945898676314a133c2670b12039a72ac2b9129533160bc8e9a8b2f078472a412388b23314694400f8246165c0074ecb87da10ca684c3ed1a11398e7328e6311351e8e76582c10f453b2e3d082cb10e53b2621089228f870af43e14939884e24e2763cec711b2108445d4ec7884e10944594ec5884a2422761c7b91d3b3a7415c82bb0fb91ee616382c9057a1ee2760cc8718d6245a75fc2c705921f3275cc04d009e047275bceb90842109c75b446f983a2dac2378c229d7b3a8416c4eb99d7a109475c4ebd92fe107c4c94ebb86ae12fa75cc417135d3ade20d89869d6b109c20d88c69d67329422b8cc49d632044171888c9d5f151c2a288789b6b11cc6da84349d5b233422b88c49d5709b407dc0fb05193a5e1bd8e969d53116c22c88bc9c03380444d4e3d86f638f2753c21b0186096a752c06900d60b72231c09908c53a8e4318ca510b53a8613c827b00513a7e2a3854511dd3a763e482c511f93a6e10d81ec90770b8441d4e9989d61bf226ac37b09a933d622b8cc518611636023858c8917122c2788cf519f90ade22d841d056e1bf274bc3cd182535de1798d769d2b388415e82c711e50f1e1e383569d27116c20e8c349c7b0fbc22f8261086137de1f78df68947154471e4407890633b42fc85cf135a16ec3188dcb0946101c63c4e9185e60c5a747c5df0bcd3a3640c82e3112d269622c89a49d171544248853c9c4338844aa4e8988be11644d74e039c06253a743c2cb0f513a1616f82db044a07b2712c2e705d23892390c2e90e413a0e15e82c90f893a0621384991cff30ec2aa4e7d88be26a273dc53905b11c5e534873e8e271c5c3894dcf9b9e31da62acc5518e139de20e8e7687f70cfc1fd4d179a2e1802716c44d1c5939e61f589a69c5b04b416f47139c5a1c4c171872c8e2f0b8417487169cef115c61885e70bbe17fc14c840e90c3218417388cc9ceb0b9c437495992b2237238bc2e70e2d39961708e649ce70b8c3b04e7185c6226a737c6451cd9398673088909cdb13c42a4855690530af4414485d85ce2172735c2bd104d39a61a18cd29ccf0bcc703c1b11c0d37161f684850a82371422c85e70bd217ac2ff85ed0c8a098c6568cf318ed38ee3d782c310fd0fee71d85d707f53996173884490770b9c41d4e6385c62072730c2e31029397e44782e3102539764a782c50ff1396e170895c9cb3218c6e288669caf0b1c3ea4e5584c60b7a729c80f05d61cc2725c2c71c9539460f08cac9c3338643004e4f85d61cda70ec4191c39393622d85569c970af440f4e49883e260a723c427131939161798dc384a60c52654cca90a4d17862fa85e10bb2152c1f5845b1b85390e13985510569390614e840e9c37386c69a4e3d99e20bcc71e4e3f89e2238a71ecc5b1aed0e7e1cf8d2b093538ee2e78d329c730b044494e3790120b044054e3589d2148a719c2e70e5138c61638758905b0af44164e2f80e20e7a716c2eb05ca202a715c5f7092d38a6173871a9c4f0b8417388349c4b0af438a472185ce1c82711c2f31c0f15446bb4def807602126f3cde71176381c49f4de79bde379a710c2b91245387e16487d29c0b0b1c7024d9f9c3e367c39f4e1f85ca0ba444d4e1d892e386e61d8c709c3317642004e178572241a3d1c2c30f45385644482c110e9363e1638d8e9c270b143f34933858e24ca3e5c2c90f95384616587a49c1f0af43a14d7d9afa1562706c9c7082a26ca705c34318a136763158d9c9c1309cc67c4e0785722442702c2c50ff5380e15c891c9c031edc15f88869b070b946c14dff85b2056c0964d9b809e366a6fec07f040537ee15e82c90f8d37e663884590c7537de22f84309beb029c17f4db79b6e25821f3c47507ce15524d2c45b134936be30585f71a6533be6778daf1be7) (ReplayFast.packedGroup 6 0x62c3cf4693899e12ea1eec3d907ba2a52304cdbb0aa917fe10f82fe8bbb177416082c7110517766bf88968b8f33cc77545998aa212f22c3ce3f051514c627585c718e113662fd8dcc868b0cfc6b042ed8a96153448b42699ae614520f8c54b08be0fbc64c855682030cf469040fb87da0fbc4c3400f801e03ec4e3810104da09cc48f88d08203003c07d886505ce337446840fb801e03ec43481f11d56003c07d89d1132a21a408089bf1da607c617388dc8203040413980fb001e27440948ecf1baa2562080c00f01f627444ca8925088e26fc76982bd11b903ee00781f101f6111c2cc827304da269408041f181f63a4400784470b3233744d280fb020307c4080887f05861ebc63e88df1d9a18fc2f28eee83e324640a8c2bd1195040615e82e7105503ee2cc800f020203ec0078c751dd103ee2cc800f01aa03ec007859901aa003c2cc8ecf02a20b044858ed31231054649d8ed312990406139826d01ab36146cc400f81aa09b4139800f0202364446a410188a2054417380d502a20404007827310510546080800f01aa09cc136881510fa0b0c3d681f111ae31f441d400f88a209a406a827304da04040078423121a22da007c0d504d20404007827305ce20b2007c0d5020209a42a0826d04c604bc34a8693116e111c4668ead07da31c431586290ba617940058cd3135a0ff4684848709120d1463b80cd02a2003a0f9c1f318e109a62cc80d504e6098c223826905da0b9c26c84850a820af4412844f07de20842ff837b0bce30c226cc853083a1362176c26901aa2044223859904e6161c4378e6b08b236b416482bd05d909a622880d5088e1664139826d04c618247548eaf0a62114c757826910ee21d41bd8dc484d3121413483ed1b8a002c1bd85dd0c7e20bc44f4531890a22c445e83eb0a62114c2ec88a0905f390463548118b320354139881105ce392a408c59901aa09cc1368e37088e166406a827304da2184447479b89d631622ccc4510201035622880d484ff150461d40e7891e357206ac0e701aa040413f8599057a3a44490427f9d6e111c08080e701aa1504242879b04fa09fc141885d07da34523cdc5411aa6212a31cce8b0051039e06a80e719ba2352073c0e701aa337440a859903e2235c63e87ad05863a4443e459999ba035441d417188be05c2133c41f117d039e06a80e711b107de01381a283c7325420740e781f6040206ac267084e03540fb826703c6116417380e710b1078e06a81f703c6099a2c3c5411071078e16484591b5a078c17382bd1d220bb64178c7d0f35078e163845905ce20dc073c3ef02e231c206accdd1d6a07dc1338cdd01aa039a0b8c62b0c5217944d68dcf0865039e216812f118a3ab40738451116d039e1f78c710c5618cc2e985e519a617d41fe8ca5068a11d406680e70b0e25a206ac17103ee099c66e81e310221214180812f08ae0fbc2a285550c5618a417685e5001626b42cc8ca501aa18e463b41e388a205c4748826703ee11646d6817119ba37b40f1888518fa1e820f1ccdd04ce07dc6f6817108b236b42a0848508a6078c1348c7d18c21e92134c8af113a0fbc77a41e391723184455417182e2337475a417199ba3a340fb826719ba246c1498485085a3aa42a08eb107de05c417782d905b6316c0908e8f01fe0aba0b8c3ef025e3bcc64381210c7e1904742800b0bbe05c406a840f04d216640f1491b83ee099c66e8e3710c321847578485058222341f78e7706f6114c70a486185c621ca42fc20d017e16b241cc485031a3a020fbc45103ed136648d85411aa639aa0fbc4d904ce337422381f71cb233c462d8d770aa2218469185411aa620e46de885e9cb3246c7358d230a82354e0c68c3a83ef3aa422988cd03ee22c2304c41d1aa622ba26cc26709b2111c17386089a471074211897c90df1074211884890b7348c31444d999ba111c72f42679cb210b466e8e6504ce33c46ea8c5b024235dc2a8845909b2216c2f582e71d45216e32282e710de39b443644d988b2239c46388e31cde3292133ce590202337473a812109b2099c173885a89b3231c7798ca505de17a416c85ed03c2136273ac45905b60b7c17781e11d8218fc32081a109b20b9c437883110b612141f78e2289b3239c24284d906f639c2133c42d07de099a738c44f1159399666e8e629cb33374223886390c60b9c4674a9995320dec2fc85e3086938fe0c9819b00511f463e882c10f8138863e682c10f7937b617381891d5e30ea251c2ff045a08a425f4101820221ac251826d0861128e080886b19ba10c617388e0820304044338ed705ce2362080ced71bda3884080881d10de121421882731062111c43183ed1c46179c72c837b08a6211a218c86f088e218c1f684590862048468485e70bd217ac2f68645091621b471184a31061388e132854d0bfd10c66ea82db10620bbc132854d1a0e31aa080cded1dae0404139826305ce239c44384850a9a111c46783ed08b217fc2f3843106f6114c45641019c4237b476b84471cca12140808cf118b60b9c6ea812119e207844678d090bd217b426b8e231c7d0406173812f110e233c7388121020139c622c82db05de31ac31f85d31dcd399617388e69c07380c49a4e219dae3884732881c9c433b5c7328e7083e313ac0f84e1788b2342464b8c6a9bdb214476b82e71175))) (q (q (ReplayFast.packedGroup 6 0x7ec10f82df02b602aa683c1e91ab6339e1028cd38186021258acc4919a200fc58a4ca3868634ca4d3cca3117526264d382c71311328e1a188ac98bf21dc16187a698b70b246df4c0d884e1fa2603c2c90f792e6e0f48cf0850b0a1424b4b979c1a26625c0c4251c8d2dd624684e2962b07a40f581a2830713140c182a50a79060e11481829623220c0144b0999a63302571c1cb039a3b5424e415d82ba3032557c14f028e27ba0f1c54b03c6156a556c441089a04b2530cd35084a39fa528cc5107d6317a26bc4eb09ad291e2468c5a946f13dc625485f83a205dc155822903691e363c681c103922e023c6cb7503862dca0c6ca51155a04cc55741898ffe1edc0c6879e830f061c0c488e08f1708b42844789885a04b23c3c0c907c51dee04a80a707c51dc615583128af3018c0308a608447031418d418f829215e40c7417f82fe088c0da4763802e17243abc26b007e0a3205cc221017230f2386c3b9075e11ca378c6f111d60b1c43a46f185820af4444467392b200a4074828c8caf0fac20c8da68ab3341c2ad4407879e0cf42898d27092d0eb607b8290845f1d5c1d684070e6a1c34117831a8a0f0cfc21283459cfe1272117c3450f0a061432b80f1045e075c12981cf0f161e342838787097e1564275878918960ca471f80e919a1156628387870a822e7c28a86150c2617ec4d684990ab2120414d84bd0aa21d22283c4ed0a0e33b21a2c4e90f0a06143c6854118fa1e2c339855905de35e41a28d610ee20cf42278762880f0eb4203870c8dbf123425e46d3891a312c62384c48ce718fc32086430bf618b42b3849d0aaa0dac28944078f1a1d5c0c282bd0e920bcc6e1878b1c0e1e1c3bd84070f090eb63ab870d075a091438f86730e9230ac35cc2e70e6919ce3c682bd18921cd21d6c31b0ead055e1d6815710bd19766738d94817f02fc1d685ac84d313ac2a0831705de336c321856704d116561d983ad07723052143c5fb0ba6127414383fe89bf24a44af82b911c512860a0812c820716546518102844f137c11342a380a2013c15144058ce6101475c80a30142119c00280f10cba116c250841308b618ea250c051009e128232ec051009e0b1c15e865d05461a7a32ec0f1057a0b242a2845b0d72197463e8c570d591ae622d84130da519ce20286730d0d1abe2468cba8ce70b1c15e86b5162a1a9a202c6e91d72028c0508467000a03c4028804f1b361bc420282a30d5d10162a580e50826013458486730db6101435c8d4106ce0d7c51b46738d72337a151c2730569054e1bc84e0800b054c36f867305460b2415e80a30142119c29f86d30aa61974002863a8da71b4c571415381e2109c151400580a6014400284bf09d230d2002c0a301260144027804d098e155435683e51a8a18c45888b97148e159c0a980050a2d2c561798ae380a2013c15740d381a6032c1fe46f188b603c236fc6df009e013408e844308551b861f5840c8da70bbc31d467381e21a1c22d80a30142119c151841d00a2013c31d84a185de1ae4157867285471a6407886d30dc2028c05084670db61ba46bf805300a2013c5718b9b162a301c378853f0ab6155c15184a10d5e154437f4ae38da610aa378c04f009a18fc2e98d488dbf03c422d84590dbd1b8622d86e88da7114417486588d730144027829d05362b8a078c0f10dc11aa62748c808d17014402785390a660ad232ac2630ac103c63788051009e03c434582bd058e1aa435c82f3055d03c6078804f009a046e08b80f7085503c63788545009e013408d80e501e2356436940f1809e013408d80f701e219526accd591b230fac6654d3d8aa234f20dfc4830c7e190432185fb0bfa159c0df4d85997607a473d4d7f9ab21b6c20a86f09aef31cc0d24ce98a9233a2002c29f000932662638c98993f02c464f423b849608ec0554d73832e0a2a6aec197189111d60b48474995332a428f463b8c7631c26a9c45918d5348e03d8db09a2b3544525410982120ad264cc24109fa14925aacc99127d0c1e1838bb906222d5267cce951bad329e29c8533056526fe016814b00e526f62a884c0919b26fc46648b19d1222c44de4c99882e252a64ace1311591f2e3e5888898ef09ac67c4837884a20da630c4270f59316e27b84e298b301a403582de981b058c16d4b91843608842714a95812a3b724f9c0a5194d188e011862293a3093410349bf884e3b12286c22d0a19262e07d8e791315269e3fb82c51295247e48f888d13130b243e7497f9d7e37c4445497d981a2e44610495984de09c4014427584ea25624b4c867084221420b0c1610239256613b8028927327f42058a3e924b050408f491f858e3a1a48dc3cd08ed22c622d89a690cb371c458486190ca2182486cec7058e22fa485c0ef052123367648910917f22f449f842112a922f62128938860f0c1c1848b4e916325fc22f89889143154c29e4891929e11644aa488381b6037429e42ed8a820bb2432ce051c3e2552430c8d90f5a0b2c448485d879a21723d1c6370f45217619d842117d91ee61788e168f473a7470046378f721e8a17ac2f50c6d216609282dc90a701ec12582028b8f171c66d4849883e231241dc425083e212241cc4251c9120de20f8936905f109420f897c905b32cc65a4829960227cc1b38afc9043025c04a82fe902336dc4734695831a) (ReplayFast.packedGroup 6 0x82631082090432083c109831f10be044c5dc431f83a200dc0bb81b50c420aa65788275822a35da109c209041e00dc0e8805d03de031c310821306ca2bba109c20f0432022c0e8803700ba031c310803310be043c53f8bb716962ae4238802d0276310a104c03703a205dc0da862104120c7c57a4209806e07440bb81b503de022c019820d04260c7c10481d1006e017406383651625084e089811515ae297c555802d02760c4403942099632217c5ef41ad83de074401b805d012e06dc0bb81b5052618840198b75035a082413a885f05520b62104c2090426083c5a38a75174a32ac08a8ab484132a1c1048bb114fa2d2408a8cab156d2a1e5ea8a8716a604546558ac084eb188413a8aea835b074401b805d012e06dc2548177036a154424f80c701320244310804d035a09d45748aeb95d6082457a4ae983a200dc0bb81b5063f043c6bb42758c420864109820f15d2217c5d041ad811a022c1498409020e164c2e08353063a0c7c1b282750faa06b460a821317592e8e5d58bc904262e8a5d5c209041e2eaa5e5cb2b03051636030858c865f01b429e832f0ae92a965e0836517ea0e645524bc197d20e645494b2b80d230e43ea8dcc8b07160c5f1442f978e2f045e88bcb179a2cac1c9842e969f0c440c74583808e2f145468bf916be083c1da81490b052af65ff8511178d29e64a5845f129d018e031805f00ca29e2541ca83169e32ac55e47cf9a1e34c44a582c30f9d34c616082bf0fed343e3df8917059623ba159c55104d60aca64ac12f14c531de0368a570ead1f5629e83f787ee0fd401447c58faa249c3e282cb11e91f563ea87ff057e25723eac2c305821f52586cb0d18ee1d04161876098ef0afc165874e961b1c2438882c10e1504de016813695ff00dc0d24a57865e31da529ca5315fe295c1cc8b0c957732ac55d4bfd992a24d23f8c41908461fc25fbc55102ee12ec0d2848f0ead0ea61d583af07522ff258ec36517912bde57b840906162f1257bcaf708122f62567c0cf031d2b3642183c319752abe55782e105d21d42557c88905ca1cba4c8c991139a26e420a89a2949b271422d89b0927324e4526414f955e051c0a78ace955f2c7456649ed955e27fc0a489ec974f07a41014b11832e0a4256acbf7174e134c5f54155829a055456a4afb808e012457241b580ba025c0da49f3853e2bea2bac04d006a2c42201c15f062e27ca09bc0cd026e15d206ec53d051a037467d40ed84d631cc29e84030c35010e0218177034a0144035817f04d631cc67d80ed0c3533f606483e4993714dc29c84bc98970e146254c3389d223925f2c54908b2156a584c3d10a2d29460c88199005129160578d0e947726b467e4a358ffe257416288e08f971f2c1638e1087b70f6c2934a338de2380a4adc95b1b2e237a517c42710f92766070810c881b0fbc20648e788b6347a206c45f08190c1631d830507cd178620b85e091cb152c72641fb83f63a9a46ac0371489089e1e182268af3017c2bc455f808e157a462c4411c5910d64478dae845308a451a836906ca0d845194229845210d41b7836b147510d65f18371145d08a621a8be4837308a40dc48978906387240cc34308462c22316c4271a3e17c42f985fb0c5a3784698473b91ce212446a88c5083a116c473873b1092235464d8c708e77231442488d508b6206439d889711ce0c2431d44a788b635020d5c54f06a2120c0d584a68e771cec47288e710922354462845b0a96315a46ec25106350b5e16b8dfd1d4122de1a8845b14a11cee4248cbf0e7506fe27681bf1b9522a646e8da89093239c224844b116e22a4212884891bb376c24b484983e6237240cc84911cd204621281f2886b10d45ff473b90320bac007873a837706ec61982d88f6720446c787b30596225a47dcd8113b223ec163892c93b30ae415e896293af37b44eb84f113b137b627584ed13a91d5e3ab86729baf05340a5863a89b313ac26c8d329a3b347428941bb845206ea681c15b05fd14ce29984bc92cb0cfc19e896494630fac2a28cca872b28cc1ca8a3095ff294c57f47e39bae340c3f14de5865a0d5a681c33b1a05375e19f8d02992332446994dd58686204a6e7cc1d17e60db4525463984d631dc31c4dcd81b204b2680c039010933e667c8de4886711646808432942b2dcc0e381c1142937260f48204947b0f4428940f981f228f26e3c10b04e6372227dc4f70d5d13e627d84f88eaf1d5c6154dc584d603cc1474a3d833a0a4221aca3506da28f2130c37b04c210d20b8c3ef02e136fe1e082da9b7b10647054dbb870a28da421c1e909cd16461c284e68a6714e429982b089430364250442f885e16423b1c0bd1085095e281850b0786139a10dc21b04ad12e63b18c82896b0f8c22583e483db12d425c853c82f305e40fc81ec821b057c08640c5809a03140554db7906e2d5267dc32719f506de0bb81d1036d29160e885c8946b291451a836717d929161af83631489216e42d8c709b63052420481069b5b395c3d74da7807203f2191c32306951b7e27b86de96e72dcc0e58a229b330b7c0ad82d89b2b0d9c1af8a389aff01b403584e688ef0f4423b418d87d610641fe4131826206326b5c5370a7212ea62cc5371ad528961398c58942f285c2698a2499ab01ac0348cd49af3065c4854d598a8a352673f8d329a8b)) (q (ReplayFast.packedGroup 6 0x3344632818501ca1acc35e8425067e120c70c849a803f007c151411b80a2013c08d8e430d3d046e00f86c900a6014402685470586198426384c103ba077c25f848d030a146c35e86c300ae104c61d401f8d92028c028804d003e14fc08d86c10aa21a7c35a82c3083e19842638ebb03ba1af427b818518761b0a08dc14b000a013c026811b0239052e35a86c900a2013c20f814b055e0bbc31d845f08821ada0a5c3510d92107c29f805300a2013c34f816b171e2b742148299029505ae3648351083e014c027829f052e2c1c214814b8d7a1acc241833f07d63462089c1eb05bd041e39081039c9e205a076c72705d2206a071c5450a8e2094175874681bb188408b40cf96fe071c51340cb81ee0a446318271063618846398117018f043418b408f8a7214dc29d84c1045635aa046ccbf099d022e19e834480ef01dc1e58d95147d01de5248bef06c6300a03ac86f10aa1064425404b916a0cec45240439d52378c4644037888211241fc402f875e0ee41da8c12801300dc0bb81d100ba06d404b81b700121544048804d15fe09ac1968756801305dc01b81d1036a017404b81b70aa2031c048804d001212b4259802f008609ac66880dd022a011e5f98c0906be3072021c03702ee07440d2402f83a200dc02e8009012e06dc2598177036a06942098551018e0244026826b0faa023429e400982ee00dc0e881b500ba025c0db8551018e02440268bf70952010c076804b15d200bc1b2800906c22d62004c49f052602b402384091b62164c2e08075076e00242be407586c22fc2023c361160100be01b81d100ba012c0638099012a00bc5af804708d611b42338c00808f074401b805d018e00bc6028b5f0c422f140268097036e02440bb81b517ee012c5748b05082612a414980ad0132025402383b9076a30045fc810717b211a4185843d031e033c59a4047809a00dc0e8805d012e06dc0488177036a2fdc0258ae9018e00bc5828b5f029200cc546805f008e010c2548551052602b4310857d011e15fc2c6859b01962cd40b68a41158604bc57b82a5179500be026803703a2017404b81b7012205dc0da8bf7009600cc2a884a901da00bc1b58a88805f013401b81d100ba025c0db809102ee06d45fb804b15d2154425480ed005e0dac57e402f809600dc0e88177036a017404b81b70aa201340488bf7095203b4017836b16ad00be023805f0096104c01b81d1006605dc0da862100ba025c0db8551009a02445fb84a901da010c14980ad029211c40818077154a2c745f48ac7005e220c1888b4f1482033c2ce859b166e15cc047876300ea0ea464a8c0e80ef074401b805d015a010c02584710292011c02f83af011e15c42cd8a41006e07440bb81b50c42017404b81b70aa201340488bf7095203b446a81ef00ee0c445de404b8086074401b805d018e02b431080330096011c04580e3022604545478bc716c2302c02f814906222af41d781830ac5044e01b81d102ee35dc0da41038292017c06581030afe0ebc5e040e38116012c0e8803700ba05dc0da8293018e00cc5468bff16be045456181831955022e0e8803700ba025c0db804d012205dc0da8bf70066188405680c705261544254804301da012c0458d77008e04545e68c1f16ca2a6c2ba8883076e0c440a4805f011e16342be859b1672102c0b58c1b025e298c071833281db05dc07681a481170d7c1d5804b01fe010c0e8803700ba025c0db804d012205dc0da8bf70952154414980ad034a35dc1358c75056604545e58b5b166205242c6404b806e07440bb81b50c422ba4154804d006e074402e8097036e02440bb81b517ee010c045827515d2012c0e8803700ba025c0db84a902ee06d42a880c7015a02440198a5b16322c3c569805f076e144408c85750622044c152832706be2c0a089c2b315f2067c0a581ef0ac5022e310808b15da044c5e3408b8116060e0f788d48117010c0e8803700ba031c056803301162c1c5858ad114aa2c1408a85111552327c18882390aed022e0e886210066217c0878113060e2b145478bdb16c204ec4df404383a200dc0bb81b505261884019808b11aa07bc02181ad0306217c0898bdb041a2f1a0d6c1ad041e2a4c6058b631956045456341ad978e2d3454081151575010e310808b03a200dc02e8097036e01340bb81b511aa031c01981ad02ee2e8c0f78551034a010c63b8209180a0dac5f44209841e160c1b58bbc835b022c01b81d102ee06d43108d77021e060e585820f15d9041e0bb803703a206d402e8097036e154442f82a5065e0462046c3f11d6e16fc23f408b91aa013401b81d100ba025c0db809102ee06d45fb849f0526031c310803303de08240c181ad041a022c0e88033006e01740638177036a0a4c0f7808d012e06dc2548551012201346bb811511062f7c1528cfb06be2fd2046cc1f16ce2a7c08a8cab1591022e046808b0526102408385930b820d4c18e8757034906b65e78365150d060e026803703a2017404b81b7012205dc0da8bf7035a15440638621041e060c1b2836100862efa0c1c20f0412013401b81d100ba025c0db809102ee06d45fb81ad03de12a42a88293018e026404a86210066084c15281830faa0c7c5418575065e0c941d282d508d210ba18fc1d1006e05dc13a81b48427083c10c8a7f16962ee465581151571) (q (ReplayFast.packedGroup 6 0x9fe6ae826d189233740c2856504fe0ee22c1c74105d6207a1a6c485069915de4a9893d19d625222bac775031a1dfa1a6c3eb0caa0d322b9c83505d61d4a2b8c5710ea20bac419457185c60b9438c45658aca2104175875c8acb0b8c17287248ac71da405087748a7f0ccc29a84c08a6f0cfc47f4533830a30ea134c269107108265d781751739013e104804e84270b0c109452b9c4e203c171888a856f0f4415b4525909a0bac3b9450989d62392109cdfb1109013e1098023009d01460288cd089ff0c5c27ccd6702be047225ec5470f7d12ee0cd8cfe89671dcc0c6877c856f13ac15b44ad8e720ba4170875a81af047c06b811c87f30efc2844397934a0e5a1d5c12b07550ee61dc83f90eb112a621f870b05c61c12251c4a3057a37aa251c8f7058e2202245c48b0e460b8c3ad448b85ca0bac41f4475817a0f5a238c525190612fa236c2c711dd11a61368c4908d2340c627446984da312465982d888cf0bdc65a43cb879608021fcc2eb107903b607683f905d61cf2231ccb5189e056c251443f85d60b943ce443d814a0bdc416442f8402080c2268dee8817107c212898088130af471c440581ce12f21fcc27d05ce03b21fbc27309150fc6052809504b50f763f88c0c855f2a8459d813316d1042e08582fd055d0f2e6f782028777116c23a43b985c631ba1dbc2491ab50eae159843e87530b1c46143979cfa26ea1cacca709750e3e04a8462856b219437e42b188fa147a0f1c45f07de0ac415a82ef01fe078a13bc551043e0884299410984ee04221b2cda311810d86718873686bb0b94174889286a7066c6e241ad84d631cc0d6828a8693255c16388da865f3b1c15e88cc864f0e1c421432589d628f20c7c26d01f23334093818e863f13dc667431d89fe1404055430b8bf216f4775430781ee31ca17ac1250455006e00d839707260e644f24005800a2caa16bc0050fa90ace00283f68553001463b42a5800a2942151c00505ad039e00280e68533001431c4297800a13e213ac0050775094e0028cfa847700146a24239800a3af2115c0050475084e0028672841b001417a4209800a25620e8c00507b906de0028ea0836700141c741ad800a1812055c005015500a60028028834f00141f8419f9ca234320c7c0531975060e1a1889682ef159c6ba41358a5a346a078c26b1bc9028e1a188190a5214ac68b8496814339a4660409383d239ec4214087830a03941484053800a0d72028c0e9009f00142c3404d800a064c71f84930fa9007e03d8ba6803b06cc2cc401b872a278a008c36317110016002801d01e2006c0088669083a15142aa862b0ba6366c0728093033d004600e8011010e075c0e8401d8022021c00e81d71892028475c401d803600146cd80e51d72104c0bb86691462199a002c087003619ac00282450cde007c17386988023013c0438005003619ac1228051009a0774008801d034e007e0438005003619ac122866f003e0bac32c404f9d72001418b8413014604d4027804d05de045c63280e50856014c02881830d5212fa0c1c1ad000a021c00d8c791bb218ac2e9818304a6112c33386690b1219920c1c6d90d5904d66398c2b1a7a039407b818e81471014050c2131b35024e07b8404810f0c6c002401b800a0c6c0de8093003614740db401b803603c40c1805300a202841e686cd089e021c0e38d42810f006c078818301420f3436684530cb211143738005012609340438051009a028c50089e102662812051c01b01e2060c05083cd0d9a113c36d8421009a0704051842b1425028e0028093049a06f4008801d034502860028093049a06f4028804d002200740508a210382068c50840a1837a0144008801d0396071c0d18b708127006c0788183037a028c049805107ca1c0c1ea80a1038e133c5cc40a183061c0c00d80f107aa06f404980a307ca01342678a488037060c1048703089a196405180a10126006c55684490692112c25a86db0d9a0f3c19d8b59026a2cba104c183089a196400282eb197e19ba0c1c00505860c5c0c182f30d4d060e10482c3009a013c08b80e5030615141068d910d4908361068eb9009a013c08b82131a7a0d2423e81bd00a601342668076842711342b2420d8412013c026842b023908260bb804f009a101407b811683a33124202401f809e013400f41b7800a01440268011003a28ac69f8a14836b0cfc24188a882ef10a475c416b885a0e2200fc0ef022d001600f800502d606d4160826d19ba05da0daceb9082600146248cd118ca061407286db0df20cfc771840082d7007c0028eb9036a31d40b541b599a203946248d3d082631940c7c18f035b1b9432b86d6831f31e431585fb0ba6063a0cfc669031a199a0c7c18519da1b8c0c686d48307109420f86d082ef0b94325416b85ca1962002ceb9009e014467782af05de1a2c00f84131c8609cc15a853f000a05dc16386ff0dd210a41a886db02d6060c2e885db081a1104376418387d63b820bbc4130d321a443438c79190218ec315842909d213c422f85d30d0a212434485890dea1a020b5c04f009a351a00fc6c902d619e46f986b5083e013c02882af05de007c3638dd91c861b020b6c1c3141d05ae6688c490d7a061407b86b3067e127430085d918a61ad20a5c29d05362b9208dc9f31705007e364811b0d82007c6f986791892) (ReplayFast.packedGroup 6 0x3adc52580cf1abe17245d78b9d038e05d4149829b021a2f72067c0d7023e0474067831305e613e2067c0b709823adc01f828903f22ebc1de834b0c360c8c1908c17019e134c02b843b1849033e2a880c6819302dc260831b062e087c1538289007e03a406781a304b6172401380c90d220d2c1ac8076819f10ac0ca844b08fa0c6c18b821f02f213043308d05068e140c03b8c47019d19861a3831b0cc2320c03b8c470cde12dc067c0cf0fc62b52330c3470aa203c403b44c18992038c26740b7816e31221abc69f0ca902de330819b0326065c344831b062e18840e782a7189a0a2405b83339d2213fa05bc301062e0a9c235827d037a0b3c2db859f0d0a044419989d70a062db458d8a4f016e2902199c317054e03a418d88dd01061a141ab868506650d5e0be83570f1612fa199c23f08d606f4180827d091e1304199868b88960d1a199c53500420b3c2d9856d0b6e167c345833307f2311c2d48655028a1a7e522816f14d51a2668586888667123c25f8dd30665130633784c08d1310ac3308685023a1a240ef83130ee213e2344c42b1d6e0c0413e8661037a0b3c2d9856d0d0a323c343ca4b148a2a8a330c685060209f468586890d0e0c6c18b8d05043e05e433084ff0526275c2818bb5173e293c0e381748cc305e464786851a0a0c0413e844b08fa0d1c03b8c4706b61982343c31b06021a146858eb70856292c13e8d050d0e2e7414981c704121a660fc8cc48d130c6c3428c8f043a320c343831709fe087c1538179051200fc074869108960d1c34446918346096c013809919ee3aea344c30104fa065423e86890d1701dc62384b70cc3198432a46898cde01da10ec21d02f233c21deceb708562fcc525836d183a35441de8cfc8d0b1a146244687885613fa342c64b099d1a0614880350cf3088c02e4673895e19be196817d1bc903c613580f1065a05f2335c11d0806359a067c0cf0ca90d9e0e38b9306ce2e62330c077188e033c3308658819f071c0678b9f09a62e52334c1cd0396071c5b746679442286c1af8a1c854f0a341538116802300441b68367170900460088b8c8ccb29c41b68a6e8bbb285c50f416f816e05ba1b1c36d06c62c12022c2cf0b6615b40228a450bb919862b685b3059d19665228a9d06da2a2a32aca43144e134c527464b83ae0c6a2eeca6706ce299228bc3d50a2d16ee6a88d4c8b27309c5d984d31831161e6088bfb09a62ea2288cc2517a6144460e45838fce0dec3fc45338b761742298c3cd12f5145e76d8516892f263c4c187ed1336265422d81be875b105c4db43998732108420b89aa8733361c4c74393867e3b8c6d4434d8a8615144a3430587260e6454b427f84fe0c1447c834d05ca1d321a6c44d060a09fc48a8921069a114c481434d8a8a10742aa834d0c650c162c18533060a160c1d6849704fe114c25185310c9623bc2c38d9c860b160c13f830511ea0b8c325882a860b09fc2c183ad060a113425185310c96334447788eb01ca0fac6ea4583875a379c06a854114c10eb6224830584fe160c1d6830504fe164c32588f308461772325c2e51dae357458645dd9c3623d22c9c8ed05ca0b2c3a28d790f790eb6182827f092e244c1d68583801e128a182c30504fe114c1ff453191da0b943a244978a8a164a1ffc5311b7221ca182c30504fe0ffc63284968947128c2c14497892e0b943a487430e96028c3a2449791e623ac47a80a311d90ffe76b8304869b17d44734305869a09fc2a082e110f221f420e845b06090d3613f88eb11ea23cc4778e9f083a158a13fc2c104fd0a1e2fd85d3092e14b41ff427f869a1774161827f0fb104d609a82868bbb0d342ee414d87a228f423b8d7b0a2e1c34107814d1915106620c80a08c7301ac03382048c0b362c0508aae869b0b041a645c185ca0b8c25984190e391676212841f115d166e20f876e8b33107c4c2440989d629621a6c409069a14ce13f87c4869b0d3420485470a66161c31585550832164e13f87ce8a670b0c29945878bf6067a299c27f0f9910262a3834d081229846f3434d88920d32142c48505090d361a685470b0e0b0c29989430aaa18ac2fd85931aba0ee469a85728b271f1469a87cc8a6731942c343ad81ee2c441d685330f89161e2a389430812155431585fb1ade34d4519844f1bcd04f609e84768aeb0b7c6cc8dcc869b11341a64563867a35221a6c2c3069a33e413f87d2869b114c2a38451117a1554315834d0b0e25121a6c4510b26151c45e85550c56174c31482bd19d603942ba834d0ac5164e76b8de68b0f24c473489368aeb003c2048b110f89158e44688891b7a222a298c2e505c21caa292c8231a26209a0abc4eb0a62369474c81570a25137e2b1878e89730f544b744b385ca0b8c38d40e181c20a32251c2e505c61c5213bc44b0ae101461368050843b087413b418f99aa063a051c423014510362a5840c837f15240df4491849a128a00ec49100390a9e15389d88477019c11d44a383ae12e2243c41f1ab10cde25184de80eb01d44b442399d4a08e20eac337090e125a071c27f1cce038c209827f063613fc0ea8c4881c73b5c13f80cb1aba312466880e3030a03942aa862b0ba612cc61d857489671494259818d05d6215a2bac5d30aea161c1758d2d109d161e43482eb0f1d09fe13f8d5d18ca159641b82e31075))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c668804f022a013475b8046809b016c00e80cf19aa01440128c491aba09b425d8003152a0f84066855301520134234404f809231941a3842b009d012666a805104da00740678c651892076402480898aa60cb2024c3470856035c114401181e200440248089053e10042eb85d90b9e18cc638849d124d033e6248cd500a231946ae8003098e10ac067817506520d5451b8469012e0f8464c4175897e11c400480d7952a359a067c4f709fa11a2064c3cf17dd02260088049067e0cec06b401d87be3354028802704da03240dd8c651aba12ec0448cd1000605d4215801b021e007403a82e3117d00761a38047183a2fcc5ce81c5060a033c00e41758992032666a8051091e000c6ae84bb004a009c6248c6504da0d1c1ef842b1d6e05d41fa817b1b9e1884004817d188e12c428884e104fe03220bec48f04da14fc25f8387044e118a0bdc1d90ce608a20bacc6508a9031e27c80c682df339c1004155829e266419d833f12e9053e19e833f12cd04161dc857103e603c6259857281df0bac73940e380a613dc45040dd814a025412e40cd825a3362064c87105d61e5a063c26d05b60f0408e40b7892600340be850a816b0e0c27340919162309a010c0210696019c0368091013e12d41d240af8a820d1203bc34700ed020e054809904b5018e066858480af160c402401b80ae184400d404f8b76345200dcdcf00360dbc1b58a48803728e41b88bee8007000c00d8d0b0521000e07780028037000c077801a8007032c001404990520d8c6aa89f4808b024404e825a800731246858002806f01b41c1804e8007312401b8c7d06360ccc01b823f039e094402284bb000610ac225831700360d1c0748cd5009e014c024847d00ee311c1ad84e08093012403b8355041901261f1877b0b520efc25f40458c9600de071800319a209b458a8cb508ce0b7c67884f91b9a1104215402f84ae138a00ec5371201003627184e500da014a001c037005e003401b801b000603cc615828b04de0c0465f8c7d06360c5c05b825519260b4c2158083142a112c1a387e316ba2ccc54585a71471000e01b801b18fa000a00dc2a7062d000e14480e9007e003401b8301197e0c6c18b8c4d04aa090c001811d016e100c00d801d1d6e011421d850d079211fa022c51f0c4a064c13a858706d2195200ec27d0191006e15682ab0036146c0318056803712fc00e866e800700dc18d8c8f062e32fc626842b01d20444057801b0af201241ad84e9001a08cc23e841305de0c0413e847919520e9c0228c81000502be01b842b001a0ac2024c037001a10ac14482b10092018e1e384b70659012601b8cbf0856003401f847d009101165118a27141227a44fe8939042202c414f857c80070d9c02282cf000600ac2da858b12fa29740828a908093055403b400d806e0034017cd0b052200d463e8678801b00dc63e8c490636003463980dc801b03a410480c7001a006e18b811d032e10aa006c0370a321474248824d007e05540bd8c470412323c1a780e5048632cc287830104fa018c1d2811d085611ac23c8441001a012405789ed01e2006c0a789df1416281c01780b507ad053e07889ed0092018c0a7829f13ee27e44fd83b308e9053e03181f70e860df4017859502662cf2057c3a5038e05d414f8a530fce1f7c20887e0801b0e940a7800d015e177450289e11402006c2d840af874a19940d180af02de167c2d0856b0b7229140cd82c302661e543bc876d0f060cec1bd8b86841300dc1268243196633c20fbc04913da03c40fb817913de27fc50380b50b1907de4f689df13ba276c4f380bd0b1905d60e38175059a16cc2b68a4514ee0db453d400d801a28144f089f1140202c4567400d829e199400681a396820db45a1400d815e00ac0b7859f0b4216042dc819b191a04cc56d8ae115ce003456f419b964a2c9c5918c4482f700dc126803f02aa0a24074851d045210ac18b817b032f056c556417b849a313a0bcc0b10af503c610882171451035e14f8900806f035c01b40e39a161a0201bcc49006e038c18b82a701d234946268289087a231201bcc49006e0e6421580e301e205e40cb843d1acd05e60cb84bb037a0c0413e8293059a16cc2b686870106323c63d877103bd0046008866681e3312432580e28193032452540e381e2038c61584fe81c705e40788037099e047c072817b08960d1c071819390720eb44d0417b8a06133c1cc8c2513ae15042aa862b0ba6038c19a8401092e267a0bcc0f109fe133c10e831a81e303c4624415583ee0d2a078c42b062e0a9c07482890636087c0bc82f7118903761468271062e043406e40e397e6292c68a836d0c4a307201bc03701af342c62440cf853e2c5a01bc037189103261498c4d05562e740e38208816f13e43358312806f0ccc01b81970326066c05b842b06360c5c64782a7189a0a24345842b062e0a9c074831b047e237407181bd098203242a9866f08fa01da064c42b062e0a9c08884c1060209f414982f90a06032403b82cd188e16cc32a856d0cb1032616685b30ada16dc2cf846b08f609d42c9815506ad00de05b80c9023a047c06b80e5051200fc067831709fe0ab430d80f10346009c01b817a81e313fc2608195089603c42208d15081609a4417859912ca0fb440940cf8192047c01f80d7023a02dc260830104fa) (ReplayFast.packedGroup 6 0xba4117413d81da05ec004817881db00740de817b060231c431886290ace26b409e82e905ce08bc0dd80ed02fa1dac327864d02ae0a9c3b440ed98e218cc2fa86310ace002407686470c92053438c41bb827a0ba40dd8e451c1d06ee0bd81bd060204f4174822f02fb31c431985f50c62171431585cb0bf6097209ecc710c5226b43188567003a00240de830118fa04f40dd867f0d0622ac0f78157054e1cea09ecc710c5600240bd8301027a09146ad8274827b31c431985f50c62171431585cb0bf600240de825d02f904d600488ab114e012e263831e803b04d40bd801d026a0bdc004817b00960ba40838765048a356c63885ab04d1012e09a82f702f6002446888df114a1cdc45a8c71009604f209ac271037a05ec180830504e205ec17b8009037a0c040e2824505d208bc0f7854118e218c43148567135a04d43b5864f0c9a356c0ab84de826b18cc2fa86310ace18ac09a87770ca619440a641c585d20b9c0e281f30e3109c600482f702f63b1c004817b04de06f41808c710c5618c431482cf0bf606842b389ad03de09146ad873b04e232bc33f8156860b0ba4213822e85ef0bdc7228cbf1c490bde00482f70e6e0bac65f881685ef05ec0048ec70a8215543158cbf04ad05ee748817a85eb0cfc12a42cf859e07120bdc44902f5033e17982f505920af406787bb0f7e10643de417b800605ec17b82c905f30ba415e870885ef05ec17982f598be20440e942f39d0638ea0e9c1d30f4905ee22480091a4a041c0e2820905e607cc2a3817b0e850bce104825719810b3e0f981ba859b31c412b862a85670b24161887510ee204443f40b5892602d2002c53b00090ac604a842e855b1f2c5fe42ab8a96129a151c069054508ee061823a82fb05f4117426f84de22aa13bcd5b1b92348c033807d04ee0834566853900a6049c66642a783d2341c00a801908860a6429c8dff19990a664218acd071104d62fd813484ef07a404982dd1b0a0f0c17a402f83d232ec6cc831d005d09d62fd8d6f0e7509c6651826f064a22ca137c8d7014622e2134c7850f220c943c7425d9ae20972133c4ed14b109762138d1f079a0cf46b7845908b60e6c2b78372826b0d0c09a42579a5a071212ac4251d3509462df8d6282a7296476f84e902a5090e3eb82c91129089e2aa862b0c5206844d682268483250c1638178847f368439d423d931e0eec3ba4233884a362a113cd8907ee12b210ec5450a860ea41a64217917a0b2c1ee421392fe3a6c48f4211980e21da09ec6330bea18ac2e98423027a36ca0e7c213039d082e17482e70e29082621281c483ef316c3e187ac83db07b416482bd185d07b663082c3145d074e1618874839f1f1c15e87b4838b394c1748e28837705ec39741a3884e235a0cdc4271145065e213817d0d721c7a0bec2eb02f9060e21388d282fb0ba440a417b85d60ba44064179884e099a0bac837058e16720b0c4251aad057671082cb058623b20a7c54510b5052615982988137026c148411580122c52088c30b1a1903be49a896106f6253a071c2bf1251037604b823d044a0f2c10180d78746148a067c545097903363f687fd0fca20040c187f48193264c1a18970818f24fc1728778801309b466e8008816f07a42ba40af879e12e2004c26d1ae600240018076815326d44ce8415139102662418098814f138c2728493071100266ae80088137341c01c8dc880a30a5c271400980120c1c0018565001231d4004826b06a63354668805101d2026c2a881b11c0e039c19682ef0d52131204dcc49000606142a085550c5617ec1dc8ced091501de077884501de01da04cc3431bba346a044c2d91b320bfa027c96105ca1e52026c35b0c4a147a00dc495003501260b08d668037014c00d806b0019002676b8008808f02a46fa4037812e0264285401b8a06014c26e809d016d004619f80ae8013000c6ae801119aa014400d8008803b2e045cb401b84da0cb402380a508d2141425b835a80130044225801b00223354028802719a231246328d5d04da12ec0018047014a0254053815d01360eac01b84690a0a031c31081d90012043c2748493004a09b466a8eb7003a14d407183e508de013a00eceb719a20394136853d07d2308c45885411d6e00744584047804a09b422280cc806f3194215401d8aaa30d43158d6510c9006e0088cd500a200946ae826d0976000c01b838108d2029406640119aba33540288c6504da000c008832906560cb400e801b0aa607b451b827f02aa09b46248c4f07820d1c0448b0317160a7c251401b98ca0044024801d04da3354028832d0656357425d80030aa607b41aa801b00b60f8c04483470099006e00d878703bd007600e8011009209b466a8051065a0cac1948cd11aba000c08a855303da077c0238a37048211a2023c02501ba011a026c3f3077215c4082814f019101261368cd500a20cb425785528023319400e8d5d00060044024804d011336dc2e082e300ef0b94394404d868e0132027cc1715f62dac58b8c09173a2f4c551806507620524105831102f1013613b80f106762fca024c011003a3344632811508fa01da008c01d18ca31240c28cd500a200946688d5d04da000c0ec81d300221104066811d02be36fa008c34701ca104c088847d0021011e5568cd8803b007466a805104da033c044804918ca)) (q (ReplayFast.packedGroup 6 0x7b622481a3834633540d18c7301d203dc63a826b051606540c2803f01ca03b40d681910aa2039c00182d703da07662a081d883db31d463980f704d60a2c0ca8551007e03a407382d708a9076610b8555187618ac31486330ba626b42fa818d056a13a42828577047a260a0c6cd13031a1fbc1658940819b15dc16580cc834703b409c81a3197e247c0d3c2f512fd068e076813902fb113c65f82ad123e05f4430419181da133209cc4cf01db04e422980ec82733494076844d0271060e1e781ba827300240c884c70362154412083df034e0d1c2158c710c5604e436984ab0452016c0ec81a28273174c2fd824103060b1c0f68d33027107b619f833d125d07660c881b10215071619e81ba832303b42268009034e07140ba821d03760cf40c841c5834e10ac26483b70992092407681d904e62e9c4928ccc834f114407641a38c5e0c7436940ed9a4a0024010c0ed02ea31c43158d2d1b15004e0098020832f05d40dd81f31b1506462aa8d490c561cec11f85d3058e314449e41398e7608fc1638da9127903b6076844f025f289400e8199032206c42a88109054a069c70440ed889e002422480cf848200740c2821d0aaa18ac2fd8ced0959028e004801d030a2abc6c5875f095a07b4051865c81770874486860481470c0c0e240a1870600a2021c0030003010c000831b048a112422580ce8003012c2288209008632fc0f7830101da091418982ef01461504197826f01da06f4025812f18e2320431586310c6613bc2e585670bea02ec0508001116502ee63881390c55028e0218209197e0c0419782bd0146150448780a11209028e15e80bb014607cc48440a3809604bc05185410d46068c2aa40bb857a23fc141854118e2332c31582810a5a3392021c04b089a012c228832f062e012c17784470a82155431489ad0c56156c0218283017503b60fb8197014603b2104c453009502ee2e982bd05ce1492003c853041900066bd8477161232c41928a3d08b2117405d820f046e16b42d78001000e15a42c7837f0739068e31985f50c62159c31585cb196205320c1c5fb0e7635bc09ccd2d1139012e0c1813904fe0454025417185de1972025c04b0272107c083404b830604e4447863704fe012c63881a3057a0b0433e872d05d6202c03381e9033202d40db8171020d068e1ff81398096113c0d181390412082a09cc1a30412000c638862b0bca174c0c1819703ee084416182bd0e0e04e43d542118bca174c10882c910f61cac09ccd1302723422108c2f90f41082e0018197084607da104c0090412068c19742098012349416641a38896012a0cdc1c319d1065e10882bd18bd060e222804a82a707a40338153016a09ec152406783d2356c6e480b500ce01fc0db8239008e08ea0bdc1e90111054e0f486af0a020222025c04b001200740a9827f02f606741368cb9199a07a466880d9011208b40064161867e05820bdcb0d09460b0c21f41538006012a012c26d03d2333414c8d99004a04b208accd1022a09b42ba413599da28ec2fc404b826a012c15e82e90e8504d602586f10096054c43a8547003a06140c1804b02a605ec24f887501da151c09a88a318ae116c44f41838e76066c61d417b914e120c45188750a8e00740c28e8082a7012c43a8547003a061422485071139012e02582c71b06012e025801d030a054c1198cf882a720442248de6809705ec174801d00961cec0a98541030a30ec68685fb0c2a10240cb8cbf0345054e00e81850a8230ec2248208809705ec174801d030a082c025823303ed012e105825d003a06142a0833d068a12740c186010bf6123402585cd0c2a054c0d1425d803a061467685cf0c6231c40cb801d030a33b42fd86150466099c65f88d6841711242a0801d030a0cf41a28209856620441048d250f4d05ee0bd82bd0e820af416487091a4a082a0bdc01d030a05ec22482330e69095622d8c548467150419e8427068908be1bc8d28803b312400e41798cae1faa00ec01d02f208bc1ae82e10e6d08be0bc801d06ba1d620e9c019053105e600e817903a630ac55741d382f230ac11782e105ca074c399422f803a074c0e241ed8a8a10620e9c01d0e260cf424382551b120a9c6c541c5911a0ba43aa41bb83760b1c49782f5126106ee44e82f5113d05ee408873082f3312400e827f02f21c4c1538d8b046607ca0bccaaf013615c209ec42d08c9041e08382bd08d9041e44682c110f100760bd801d02f206ec6158107027a32fc5cd81c50592229446f873b056e23020e2c7af05d21c3a0ddc01d02f2000c179417d88b618b20bcce91003a05e462480ec82f3000c0bc801d02f607dc0e780a302fa0b241618c5f0e560bac40482a70e761354221887a82fb05ec00e81f701460be43d0870718be151c1758799054e1cec0f6856282f3007462480ed003a05ec0fb80a302f20b24161872b05d632fc404417982f600740fb82f90e0e317c1758799197a110c17787ab03da37e20abc4830bee17f42528cec81db074c16482bd0f750076076800902ae007445282e90ec9055e0bd800901da109c09ec78505d2234200ec0ed0012041c12281ef003a06f40bd830118e218c43148567135a04f40bc868f11be1a340ab8d5b0e7505e617482a704d104f6076817b003a110c6e182ef072e18ea076c0ed084e04f40bd81bd0602) (q (ReplayFast.packedGroup 6 0xb1c465401d9b5a0b2c1648892802711cc6708dca801b00147488ee8800b007466a801d18ea00341358013013215440188c73035a03a40798c2b004e123c0c28149000600840f68e090aea371c00281e10d32079416d81d10a4613a4088804e8043008400e800d013200c40018c75002631cc07b80e901e606b4013814918561544135844b016e15d40208a570d32133c0aa8bc317d60c340774099803a31d40068013025200c463980e501ee02a4220898b0896055404c8813018d02a663981ad18ea09ac05b40999342275404c8978801b00740188c2b032a06740c28c7301ca00340948013015231d40d680e901ee07b40a481151316039468680c70c02176475b83fc815300740188c2b030a31cc072812904d6004c63a81ad01ee02dc08a8d0d0bf218044d685f5017e257c05489c8816f124c05b4115934226dc4b081391395039e3ee807785ca1c42018c1290026007463a8076801b007463a801d04d600840b08c73185606740ca800d0aa203a40d680f70292039c08a85750552094c19681fd03ca11541d283f90d25003600e8161185606740c28c7301ca04a413580210026132c07481ad01ee05cc0b68157017207fc0fc800d13ae00c45b68aa71ac2031c0278445027e0d0c05f876682af055c02980b7864e02da0abc50302ad05ce0b6830d0fba042c4af416d92c627344d1813913710586094801300ed055e4eb8bd68253000c00ec129089a0072097c155068e2de2094ce91025200844308013003a226c4638451025e22ea094c0211d22218400e81290f6605840ab898882c317e41408d0c82af09cc0108013135a178c64382ef05b6352c0908ca51cb904a600e8e910042055c0098273199a32e4090812905de39747798988803b3a4400e415780263a44731414d94d238ca09cccdf0612319a082c421020904d60c58392825f0c0c671410b8a9213b40ab86170a2a07240cd41099a72103a082c33f1a5e0f542e18ae306ed03f607e866902da283207ec1c90382072c50c405184e609245d38cb9199a07a403d82fd011a014200fc2731972333417d808d005e091c00f40bf89e204d46798110811b124c0938053054a01f46e4408b99da13b432e8ce90bf217ec10a89ad0c2a372c289851508ba02fa010ce9100260024082808d0042022c07e81b5118d041673380130012008404581b10aa209cc0098d9f01fa231c20b81e3088e233a07ec28105c20e4c4a540f19922336a076c3eb082e0fea067c3d5055503361ea84730c3a144a02cc3df068e016205dc273197102a64da80a90121028e2108549116d024622d8eec811b257c17088e2811724fc17088ba80b70f34663405982aa01642158eb717d90086748802080b330a429889cc809b0fbc219403f8182045a018c461012100862288009003b367c009ce91003a00842a08c75002620dc0184013802600740048c75059612a2018c5550c56004c69680f0803b00740188175002631c4315845304ad00c60098021006231d42b281048063008400981bb102214aa010c307003b004c22887128027004c001801318e630ac63a8021003a06140728009006211040b04031802631d400e844102290086224801d8026000c0098cd5002630ac63980f718ea06140728009035a008400e8013001231cc07b8c2b032a085c0748185007e03940188149031900c600980091856061463980f70a82039410b8c3b1992033200ec01318e630ac0d680f718ea06140728009003a008622281d8803b004c63980f701d230ac01f8053035a31d4193845480273a44009891f003a004c010804d011a247c430841d08b630d431d84e905de00c40be897e806315142aa86290bb615441f586e1029e0d3c07f83948043004c48f8021003b112c20f8545055a022c0c2844d00390086009891f034e004c48f854510c2107422785550c6617d431885670c56172c15683cd12360cf40458281074204fc187805f113219dc0a64013944a01340098249011a15440d881090dbe076c0c2819903be008429084fd0a4e0f6402d810b015500861208c710c5618a42fd89ad1a1a08fc39d82c71b261b1461984048027004c22680208027004c2298013048202341ef845108560d1c60e8bf303062592009c04d0aa206c4084849f011a07bc1498241014602ec21580310026033a018cb9d037a07745bd805902e603f40d78acb0b4a168c01840cf836215440468199054a039c4de8273065902ee22780a3809a04bc0cb404d819e064448f80bb01460234026841f06a23024214897f067e084a067c0bb089a02ec04680a304920f6c10e813902ea1812051c0bb089a0874051891f083e155431585d301da113c067419184860b1c16587b081db00740c280ec814702ec22580a30273112405d40cf9b5225fa05dc0bb08a6033c486808d08560d1c0e28bf28177033c486821d044e033c05d842b088a09cc66680b701be0462067c451019d03b62aa862b0bf633b404580ec819f113c06740ed9266229a046c08d00060234615818518e603dc0728c75034603b42208191027218bc0b04139827206440d1808d088230ac0c28c7301ee039463a80ed035a07b40b0c161031b150461d8cc90319058641b882f0326343430082e50bb205842cd41ed94ae28da0c6c18d127a0b2c3f6408d81da02340d180ed03da25fc22588110559) (ReplayFast.packedGroup 6 0x3504239829d021100be0de8001005e32fc06380a311c2023c21481771175028e0de8001005e32fc06380050576249c0bc802f011f00140de8001006232fc06380170122032c22b846116f900be04881bd0002104c00280f702da0aec470802f00620f5446383ef08ae153c7598cf508e6145c06685f10be607241188235076a17ec2ef81d50932127420784890682157a017c1bd000203dc0b682bb11c21a742098005085222ec463833f1a5a03b40da83930b861cec05180c7039612341ba831706360d3c10f824b011e00ba0b6c1bd000200144938041031605b40188179885224440bbc393019505b60de8001000a249c020810512220ba4228874e820f16241e781770bad02460b682c30122000c083416d800a247400280910592000c43d4091800a05b447882cb012105b616182bf129d057658f855c8253001416482bd0f8104463fc8107800a05e448e40af800a02ba07bc139031a05b2065c0cb020e03da065c00502221efa04dc1e9091a05cc0dd885880e312342c840659a6e3442030c8ad0e7e01c440e4025800a01940308025058e0b2c33a80090cbd019601282c100c301840018005004a010c35582bd0d1d0186012800500c21a8433d82c30012198a030c025000a0af435040258322009436580610d360024048866c80c3009415c86ca80bf330c64b8d528037006c42140258df6009438080cb195e183c03084490db90096094815d0196112436e844b08821b3c32d806500be0ba434d8025013612040c286fb06860e7a030c0cb00c201942f5843708821bba0ddcacd000f07a4003415d889a032a094c67105ce04a2065c6eb0de605740dd806500c21bbc06586dd086e179c2ef85d5082a31446da835f081906ee0ae86f308b21bba065c0cb0d361144174865a82bb0574223865a83230014358415d85d204a6001869a813f09b40944011800a010c0088541013e04540c884230c11004604f8005008600240ae8425000a012c4858185013e010c004801102b9027e00284510095027614a828480d701ac036809d013e18d205bc0d5016d02666cf804b013106e612480a4836320841e540a180da028200ac0150886114409641698fba1c440b487fa8263047c019811982320f0409841af837235b418a41ad80120522051c0e3000a010c05141a79056010c41840cf8836033a088c0050222245a0d1c4e9031d021e2fd8287010e1272048c2c50121053e002814e82bb00140ae4149800a1f3a06dc0051d2902a606d814880030004054419d800a3b0a09cc13911d1066e002843481bb08b406e401b891a006a0b6c80702da1f6c0028c2c82db000c0b68806833328b40e38b828287050c5d3413f974e075c6e44037827e00da0cbc1bd002d064e0c988d8832b13ac39d403d867a29b401e8b78832723440c8c005008633e201cc039089e334a0c6c005057624b20c4c96302c209f40048091100d061e30f8c4883070f3c6b8833d1a560e820bec17f190a08020bcc2bb119d05d63ca878306f61db2086c005021902be05787e681230afc020c005110e3b5c3a78091000a01020b9c31d0d5d02ce05880b316a105b600281ce8273237c09c8161800a23ea0abc21b001901f603e8202829b053465a414f80961f120a6cc851891052e4c9800512120af416188b300121fa2018c8d900621fea0a4c28918b90006002800105e504e6002800081c704e4002833701c6002440140e38272038c4af413f997207a46c28093016a0b741e18c3d054500de0f48d8501260f0c01b8c3d079504e609c813f000a24a469282bb100504fe43682e70271038e00280e28273000c471412982f632e4116818e823700143e2400d84da003208ac0051bcd00b6015802d13d5035600280d482230b2443c410785760b0c46340f78fee0af43d440f3800a041c4638e55122d03a60a5811a81a725dc6e5897a818f062406381870d2a2072063c7ff030e21aa05fc14d0e2d02f61f7845f188102be45682bb120d02a60028636814b00143d140a3800a0cda048c2e511f9016e6668539108501662428c371c56179a027c33d14b2349c24e40418006221a018c2bb1245009e052809504bd0036044821f196900160068c750009007649f895512be028c4a54005801a3a44004800518e6039407b801d004e0b2c4a286571275009e002879305ca257200ec7f302f21ffa006c00d000a3a4400e40218676016a00ec01d14690036013804f000a003402080310a8a10742aa86330bea18a44d68e931b56116c64380910e1a086462a86bf0d7602f41ae838a801b008465f800c809f008400288e1001a001465f8e5a80430084013c00d1a4a11340028098804302a400282930042009c4e289b10dee25cc4e98991132e15042aa83eb149a3a4c31d862b18aa0f9c0a78219075e174c1e98dd701a615fa013c021015200141ef8eb700b210ac01383471352260442e896a804f31c431585d3004e25bc2c4898c804f02bc12a4021815200340028021138a26c44b9895b13a6106c1e682450632151452682ef1a810086054800d07be00146928041006202bc01380410992013c1a88c03078a110c6108457004102a622980a8816f396c47040a9800a003469280999b3e0d741b0404f8692273a010c0211381009e1ea841b004e0aaa020c365136500c64a889c6804f0bbc7034021929a)))) (q (q (ReplayFast.packedGroup 6 0x12e2218032808724b449584d5120d00c6021886b006210c2021c04300962572038c3ef11ca07c431f81210bca08bc02d404b802e34943ff4031801200c200dc12703d2006c42184e500fa123404680b880870c0408d8009016d00e60d680f280231114019400180020044226804a8003000406a80090235000601c800105ce0af40d340018006000201cc0391a4a010c001887f0a8e01c446f8073032601dc650803280ef205c17584470e6d01ce22680030086040a038cc7d007101960f482d90112011c11680a680bf054c5668cbb00aa142a016c02d1bd100ce019800500be0194021891880cb0194004800500860542032c0170252000c3d5405f802e0014019819b00121f42019c03300be066c692811080bf00cc431402189d213b401040338012005c3fc4023892a008c0f58279006616446ff40578006002403180050f9209b416f8121196a0bbc00680891042080c11680651bde11340c78cd70ff61fe402b805e80cb001400680090fba020403b406384da0b7c6cc829104020814127814109421114680406186862a6202ec005013101560f38b91040501260328d08807b116401e40458c1601061f68e22807b0fb42ac403589d6182c32085c6800f001c2468acc806709e40894031802e1ffa017c02b082a252a000cd25000100b6321856703e900ae08a8009002e1f32012c02501150076012857e802f001400e8017037a05fc0a6402196ea038a00bc02b003a06f40028c93030200c400b81390042064c0bf82d905de033c065402b837a0c6c0524021889200840de8005003a06bc0188017027200840208031005e06f4002801d02fe0b0c45d80cb020e0fac05780710e7623842a6833f013a03c2010c03100820afc161889a803b007400b81bd099d007600b8041003a070c0e0829b004200ac01681990c422eea016c017003a0704020829b004200ac14f81c3037a00b45158af3021e00cc0708622806700b400e81c300820a7c0868af2805b005c00e804100420a7c0e381bd000a087c1f88083008a096c06280ad018627f44f48627003a071c5048041057e00c44f5802d027600cc501814700c500ce00e81c700820a7c01e89fc805706f43c68a1516ee087c63f40218082007414f829b0382005c01881bd03de00843c68a1516ee2b64087802b00660812015cab1167e07ec53680b1026e0b54590402183de010400e829f0536070c018802103f207f45158bbb15e62a1408780b3157e04dc16a8b2c804306f401080a50042010400e829f038606f4002802b00923344515810f15e500ae0108041003a0a6c0e18017058606f407481991776043c261828d044214e45f084e31936275a010c0030082007414f81c703860084579862113f9008618d800503fe0104018801d038e0b0c31089e914120084223802e80431cfc09983c11405007600e83170069007601a8003004201545158035168a0bbc5b981cd002e010416182bf006204e434e854d00ba07bc12581ff003a29cc015806102e61cec66d84eb0c3101860a2815b00e604cc594405d804201540cb8b72806b008402a8b73145606f400b825903f2010416182bf00620014006889a804306f40108035014900f600283c0806b288c01a810f19a100d60108a23008206f400280e91042061a010c0031446088c0de8a23006629cc0208031005e0b0c02e8035168a111c559813b0e7d007602082c301c6005c01881390216238200bc0170006005c632804105860afc4ae81bd127e05245aa803d088224fc1f5833f12aa0084772801d126a36ec4b0403d837a052402082c3057e257419f809114f2355c01e80ed0ba2038c4b085e3146e0de461f40499042055a01ec1ab0a6636a200bc04100620b0c15f889b007a06f426681bd009232fc00b404980820b0c0de803111c200bc030881d009213dc51b8c4b06f202bc19e81010c02173471784470e7d0126030802f08820122030c1bd000a32f412689d102fa00cc07e404980620104161881d001e0bac39f403d808200c416181bd014a238465f8017018e00bc22280af025e1144030803c808301040de8005006200044434041837a09f402080031dae053a01cc003000100c6164827d037a001401882bb000a06f40ce82e7106209f40518443122200e412680f7020a249a01cc1bd06360672018c0310576001422682e90e9d00be04881bd01460aec16180cb007222ec017819308ae17843228c9d18d500be0de802f0196028c15d82c3007222ec20b8091011e1cfc2a783ef000a04c40728d130ba2176c22f840f01fe047418d803504a2017201cc449012200bc05182c30576023c0de80cb0326115c20d873f000a00e40198119006603d4075805d012a0e3c09682ae80731cfc002804909f2359c08e811f0626056401c82ae811f028c16182bb089a023c22888ba811f06f406581930122115c06688e11a76023c09c40a3837a032c0de80050002028c20d84170062112448840a3837a0004020800501462444224802f037a000404880050062115c0848461184504260de8134814706f40008041000a0422017c1bd014600bc09ac4cf000a0aec1738cbf034d042609a8926814706f400081bd0146032c214802f1176033626788e1197e031c1c940a3882602440de8193019610ac1f784570002028c1e68e7081470104065854f0326) (ReplayFast.packedGroup 6 0x2dc4298024800f01040288005024a001c2ff8142800f0bbc034803104ee001c0dd818501c6007c32e80f680a300140208127024201a413680f900f6027c0288cb880f7114c021800100f618fc2f28ca5011603b203dc4590c0e3b3400180fc8083048465f8453008203ac06a82f11de603b2020ccbf00ae00c403d80ff011a010c242808b0bce17a42f68d1103c232d416c801b08a209cc08a8041016d023622c805709f6024c6c280e306f213a42a48ddf198501ee0468043017201ea046c03100ae121404585e90bda0b846888ed90035022e1bd8cc31bee040a03ecd6900f70b8400d406580ca03aa037c44d017d018e0568c31020900ce1c2803280a704ac019404f870e00ca024c439006500f62208032806f152c05e40078c5e001a012c62f02e5007e034808c8037007c00d8042803f009409c84d1003d009601b803d0066006c02180250896064a01ec03d088a03c201ec391006f00dc078803101c613b4027403781e2143c018804f09d21abc029402588b20014065854d0f35007e65f805d197e033402b844d032601f406384470066007c16e82d9024209cc3dc80ca803f015c2238033197e0334226807d018e064c0218031090a078400f80cb0a9a0bc401e8e1704c6363200fc057088e00cc65f80cd089a01f40638193008600c42428c8908a6048402480f08037042c0f4801b027232fc02b805d0126361416e845307860cc409281b3011601ec101401b80c607a400d805d00420014065854d048a007c246884306f2027431f8d7c803f09146ad81850062143c0718171006d006e085806f006607a40f781090062006c180844d10a609dc0c9809b030a116407181bf0049006e287810b003e02741bc801b00b5007e066863f0c2a07a408580211bd207d4065801f012102762f2806f006637dc080406f888a01ba03bc8e50201013e1e7840714b2184c4d6833d09b2010c0278185090202741c8810b015603340f48d5b159a09dc03b81d302dd02ae1778de90176032a04ec3cf080e14a468e406f81ae372431c84470182356c0618d0103d201bc5668b91015604ac31e82dc80df02740378031091a060c07140d7888e035c0c28031013a32ec274804e81af06140188539091a32e40b880e281ab001407a409d81aa027407840d585d2033a069c0e908b6239428480d309d21abc02140c5802e035204ec009013902e602b8cb6814b000c00480170251022e6bf829680cb0ae407a4063802e024202bc057089e001402b8cbf00c6114402e406380ae029465f8451017101866f782a680af029465f806300ae06e4100405780c6015c052808b05de018452380e30062120c0c28cbf0a92019417080eb00560d0c24d805d0bf2111c4d681110ab50196241811b0326126c02e85f9088e26b45f2803280c332fc031805d088e0194169806080cb029416f80430062121404582ef04c609cc019811301f60bb42ac40618066010c01880570116061405282ef05be0484030406380ae022c05282ef197e09b403182df030a048401880c5088e00cc0028065008601867798033022603b40308106818b029402b8cbf000a02e600681b080af029405c801700ad02e622980b8814b07a406286991892031412480a4818b001465f808b03c207a406b80df00ba089417f8a9508a2031206fc0d7011632fc0f4822503c2002400282ff008e058c54a80ef0066037c06e40ef8886031206fc043085a11641c68e97013b005c04e40d781160bbc22980b90012001406e803103c207a40218445006611640d484e905da156c31f85fb1a1a061406b820681bb005c05940a5997e0292045c08b01de113406e84490882112c65f8119023a080c06080df04e60bfa06fc2df0aea037c08b411d811603bc22680dd006207840f482d10086074471a833881df022c2208031089211342258cbf056207840f48119008634cc2fc85bd195a047417280ee818b010c018852309d2046419c408b997e0924052808b05fa09241278cbf02ae3122045c44d01ba32fc04540b9997e0172045c00505fd01f6228830100b9010e00280b900fa031400b82b90116002439d40018002010a018c0010061015e000805680430004010402f800200ba07bc00101ed04a60008168823f00040c4411d800205d2071c00101c5034e00080d2817f000405f40e78002039a08dc001134d03be00080ee81930004064411980020552089c001116103ee00080fa82230004448410f8002398a086c0011d11042e000869c8213000434b41078002261a082c0011371040e00089ae8203000446340ff8002255207ec00112c503d6000890681e7000442340f1800222b2076c00112d903ae000893481d300044bd40e1800225c206ac0010e21033e000876c819b000444d40cb8002221a063c0011175031600089608173000449540b7800223f2059c0010ff502c60008850815f000443340ad80022732053c0011259028e0008760813b00043f3409980021e7a048c0010f6d023e00087dc81170004402408980021e02041c0010e9d0206000877880fb0004040803300fa11344e589c3010625e476884511341020e229807d800201f46e8873a81030004223879500060ba439d407d8002002400b880480a7065409c405180a606ea00fc051003d01de125822b041a04ac16e4001800a0002039c4470065)) (q (ReplayFast.packedGroup 5 0x2d40db8029199a0364668805c801b007c00c80470002003c00a81e9001a08ec64785ff04f6019c0af8da7007d007e00c8001001e00540f48dc9174e17fc10f8d9902be353c05481168033000400781e90126361416c82dd09b60f0c13d8019174e30f400f80950f12012200fcdc9174e320c02a806b005900660f482d904f209ec6c2809307860b74035801f0042014c00c807f01410066042801902d500860f482d904f6361404983c305ba00943c48c3d00660f2a00fc1e905b209ec16e8035012500560f4806b003e14e413d84e7004e0b7400a8021006b025403c8789009e06da00ac1e90a72138c566827904da01ac6e48ba700aa320c61e8015005b097c02f802c802b02541238015034900b629c8055174e07a4273802504be00b4029402783d2007c29c84e3159a139c03588210c1a009402580211b922e9c641802700be00b609f813d18b100862278060803f07a40bd8cb91b32025c2ff844f0795003e08f80430002001402e800909d6039c00782e5005a020a007c031000201741368043001e17dc0cf400f81fa003c05b401384fa02fa007c54d0069002e05f800780160b9c2288453001e00c40058ed71d8e040408d80c718a2175c2e780071a420242007c0011dae01ba005c44d000202bc0058453079a03ca005c0010016114c079400b800201cc22880b1015e002c22c833b18d1002e228800100e9001e03984530012031c1f6819308b2001c09c80f107a20004007800b002635ec09180e30bde0de424689ad09c213a403b400b80123b1a003c00118fa00240874001889a01cc0008007001607a402d8ccd05ba01b429c826d00ae06ec0b0400b88a600040188043001632fc02b8d691912006c228801f06f6019200fcd6900360b740f08c89090a01f465680b7008a00aa005c0310086114c0038001015a03a41bd800b014e09cc16f81e1195a183c2f58062801703a41bd8031090a00dc29782631a520b6c2f582ef0c8a354a003c4530002001c021800b01c238f4081400b808600c424284d501da135428783ef0a96034c31f81a10016165c26b40078a1e00040f48ccd00d60b74010853904da09cc0dd801b1d2a01c401c400180d204840208001015a001c00b80b3048a114c07080510086007c0dd831280a30434130400780820004056812101fe114c003801b08a200c400480b301c203240a583ed010e016430a8043034607d2003c0db000301040908031000a014400d80070086121422980430002099401b84d509d607c4076403781d20dec01b8104800f014400d800508b2049409081e9000e024c6c2837909d2330c2f582e10c8a155c2a4854d01c6) (q (ReplayFast.packedGroup 3 0x61400882e5005600e40ae80ea803b00c4242801f05ca00e4017854b08b60fac6758cdf0ba231b45f385db0ac205940b384f309ea103c15080d1003900560218031000202040518089002a0a4461580e51b82020a00ac18502ba0044067400d809600160028025001a015c00c8cb503c200540908031001e010c24280010042008c0758d110c1e17ac7308038804b006400a81210002112c010802301fe00e430180a50099008e1788ef30071008604182e5016d007e04082e500550066000805c802b003402b80011ad20172007c00d000202e402e400d800a007c00c88210002003c0f4806b001a356c1e5803b0046) (ReplayFast.packedGroup 2 0x4800b000a0004001801a800300140038d2500020ba406240018002001a004c003000b0024002801b021d00160028007800e004a004c009002e023c00282e3013100160078005007a003400c800901ba09b401880430002005400e80e5051e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19052 : (runProg 6 (evenMask 217) (s19052,get4 s19052 0) p19052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h110 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have good : Claims4 f s19052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5183,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6766,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7824,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3782⟩,⟨⟨Z293,Z5322,Z293,Z293⟩,⟨(R u30 (R u28 Z1299 28) 30),Z6985,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,Z2507,Z4270⟩,⟨⟨Z509,(R Z5458 u114 114),Z509,Z509⟩,⟨Z1606,Z7267,Z1606,Z1606⟩,Z2864,(R Z4715 u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5755 u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z7586 u52 52),Z1902,Z1902⟩,Z3388,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5211,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),Z6813,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2253 36),(R Z7846 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3835⟩,⟨⟨(R u71 Z327 71),Z5365,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1353,Z7031,Z1353,Z1353⟩,Z2632,Z4319⟩,⟨⟨Z599,Z5490,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z7318 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2926 u118 118) u128 128),(R Z4931 u114 114)⟩,⟨⟨(R Z912 u114 114),(R Z5784 u124 124),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7634,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3475,Z5073⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5243,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1215,Z6869,Z1215,Z1215⟩,(R u126 (R u110 Z2377 110) 126),Z3883⟩,⟨⟨(R u71 Z361 71),(R (R Z5384 u107 107) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1401 28),Z7127,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2663,Z4450⟩,⟨⟨Z683,(R Z5617 u107 107),Z683,Z683⟩,⟨(R u36 Z1728 36),(R Z7415 u80 80),(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R u63 (R u57 Z3019 57) 63),Z4953⟩,⟨⟨(R u28 Z972 28),(R (R Z5826 u114 114) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2016 71),Z7708,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3651,Z5094⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5288,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1234,Z6920,Z1234,Z1234⟩,(R (R Z2448 u107 107) u127 127),Z4138⟩,⟨⟨(R u65 Z427 65),(R (R Z5406 u114 114) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7222,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2766 u118 118) u125 125),(R Z4594 u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5648 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1820 36),(R Z7470 u80 80),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z3323,(R Z4989 u124 124)⟩,⟨⟨Z1023,Z6718,Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R Z7796 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3722,(R Z5139 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5193,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R (R Z6791 u52 52) u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,(R Z7828 u52 52),Z2198,Z2198⟩,Z3803⟩,⟨⟨Z298,Z5341,Z298,Z298⟩,⟨Z1322,Z7009,Z1322,Z1322⟩,(R u57 Z2516 57),Z4282⟩,⟨⟨(R u76 Z522 76),Z5466,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1612 28),Z7275,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R Z2875 u127 127),Z4906⟩,⟨⟨Z877,Z5761,Z877,Z877⟩,⟨Z1919,Z7607,Z1919,Z1919⟩,Z3417,Z5038⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5215,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z6828,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2281 76),Z3858⟩,⟨⟨(R u71 Z332 71),Z5369,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z7046,Z1381,Z1381⟩,Z2643,Z4342⟩,⟨⟨(R u93 Z635 93),(R Z5501 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1698 65),(R Z7330 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2939 57),(R Z4935 u124 124)⟩,⟨⟨(R Z916 u114 114),(R (R Z5796 u107 107) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u7 Z1981 7),(R Z7671 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3505,(R Z5079 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1221,(R Z6876 u52 52),Z1221,Z1221⟩,(R u126 (R u110 Z2386 110) 126),Z4055⟩,⟨⟨(R u71 Z370 71),Z5390,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1409 28),Z7166,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z4462 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z5621 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),(R Z7433 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u63 (R u57 Z3029 57) 63),Z4959⟩,⟨⟨(R u28 Z981 28),(R Z5845 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2023 71),Z7717,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3663,(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5299 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1256 u29 29),(R Z6942 u80 80),(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R (R Z2453 u107 107) u127 127),(R Z4154 u107 107)⟩,⟨⟨(R u76 Z469 76),(R Z5415 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7227,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2825,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z774,(R Z5717 u107 107),Z774,Z774⟩,⟨(R u36 Z1827 36),(R Z7483 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z3351,Z5008⟩,⟨⟨(R u93 Z1058 93),(R Z6729 u52 52),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,Z7802,Z2083,Z2083⟩,Z3738,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5199 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z6801,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2213,(R Z7832 u52 52),Z2213,Z2213⟩,Z3823⟩,⟨⟨(R u71 Z318 71),Z5345,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z7020 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u121 Z2548 121),Z4294⟩,⟨⟨(R u76 Z576 76),(R Z5471 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1623 28),Z7284,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2888,(R Z4919 u124 124)⟩,⟨⟨Z891,Z5771,Z891,Z891⟩,⟨Z1924,Z7615,Z1924,Z1924⟩,Z3428,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5220 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1189,Z6857,Z1189,Z1189⟩,(R (R Z2316 u46 46) u61 61),Z3862⟩,⟨⟨(R u7 Z336 7),Z5374,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),(R Z7093 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2651,(R Z4363 u124 124)⟩,⟨⟨Z653,(R Z5599 u107 107),Z653,Z653⟩,⟨(R u65 Z1704 65),Z7373,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4942⟩,⟨⟨Z952,(R (R Z5804 u107 107) u114 114),Z952,Z952⟩,⟨(R u7 Z1990 7),Z7684,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3550,Z5083⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1225,Z6897,Z1225,Z1225⟩,(R u126 (R u110 Z2393 110) 126),Z4081⟩,⟨⟨(R u1 Z401 1),(R Z5397 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1484 93),(R Z7195 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2719,(R Z4554 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5632 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1773 36),(R (R Z7442 u52 52) u80 80),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z3059 121),Z4980⟩,⟨⟨Z999,(R (R Z5858 u114 114) u124 124),Z999,Z999⟩,⟨Z2044,Z7727,Z2044,Z2044⟩,Z3707,Z5119⟩⟩,⟨⟨⟨Z267,(R Z5310 u124 124),Z267,Z267⟩,⟨(R u121 Z1271 121),Z6966,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2472,(R Z4247 u124 124)⟩,⟨⟨(R u76 Z479 76),Z5435,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1560 63),Z7244,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2836 63),(R Z4666 u124 124)⟩,⟨⟨Z811,(R Z5736 u124 124),Z811,Z811⟩,⟨(R u36 Z1836 36),Z7496,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3372,Z5014⟩,⟨⟨(R u30 Z1078 30),Z6751,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2117 121),Z7811,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3759,(R Z5158 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5204,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1149 7),Z6807,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R Z7840 u52 52),Z2245,Z2245⟩,Z3829⟩,⟨⟨(R u71 Z322 71),Z5349,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1344 28),Z7026,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4306 u124 124)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5482 u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7289,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2911,Z4926⟩,⟨⟨Z902,(R (R Z5777 u114 114) u124 124),Z902,Z902⟩,⟨Z1937,(R Z7625 u52 52),Z1937,Z1937⟩,Z3447,Z5057⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5239,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,(R Z6861 u52 52),Z1206,Z1206⟩,(R u110 Z2330 110),Z3875⟩,⟨⟨(R u7 Z340 7),Z5379,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1395 28),Z7119,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2659,Z4442⟩,⟨⟨(R u30 Z658 30),Z5610,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1720,Z7388,Z1720,Z1720⟩,(R u121 Z2962 121),Z4947⟩,⟨⟨Z968,(R (R Z5814 u107 107) u124 124),Z968,Z968⟩,⟨(R u7 Z1997 7),Z7701,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3585,Z5089⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5281 u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1230,Z6912,Z1230,Z1230⟩,(R u63 Z2404 63),(R Z4114 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z5401 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7213 u52 52),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),Z4578⟩,⟨⟨(R u71 Z742 71),(R Z5639 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7463 u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4985 u114 114)⟩,⟨⟨Z1012,(R Z5869 u124 124),Z1012,Z1012⟩,⟨Z2064,Z7777,Z2064,Z2064⟩,Z3713,Z5123⟩⟩,⟨⟨⟨Z285,(R Z5318 u107 107),Z285,Z285⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6976,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u110 Z2481 110),Z4262⟩,⟨⟨Z483,Z5439,Z483,Z483⟩,⟨Z1585,Z7261,Z1585,Z1585⟩,Z2854,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5748 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z7544 u52 52),Z1871,Z1871⟩,Z3382,(R Z5019 u124 124)⟩,⟨⟨Z1103,Z6759,Z1103,Z1103⟩,⟨(R Z2131 u107 107),Z7818,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3775,(R Z5170 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5185 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z6777 u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2171,(R Z7825 u52 52),Z2171,Z2171⟩,Z3784⟩,⟨⟨Z294,Z5323,Z294,Z294⟩,⟨(R u30 (R u28 Z1300 28) 30),Z6988,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,(R u57 Z2509 57),Z4271⟩,⟨⟨(R Z514 u12 12),Z5460,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z7268,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,(R Z2872 u127 127),(R Z4722 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5757 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,(R Z7603 u52 52),Z1903,Z1903⟩,Z3390,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R Z6816 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z7849 u52 52),Z2254,Z2254⟩,Z3837⟩,⟨⟨(R u71 Z329 71),Z5366,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z7032 u52 52),Z1358,Z1358⟩,(R Z2634 u52 52),Z4329⟩,⟨⟨(R Z620 u29 29),(R Z5492 u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),Z7324,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2928 u118 118) u128 128),Z4932⟩,⟨⟨(R Z913 u114 114),(R Z5786 u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u110 Z1965 110),Z7636,(R u110 Z1965 110),(R u110 Z1965 110)⟩,Z3489,Z5075⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5244,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R Z6872 u52 52),Z1217,Z1217⟩,(R u126 (R u110 Z2380 110) 126),Z3884⟩,⟨⟨(R u71 Z363 71),(R Z5385 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1403 28),Z7153,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2664,Z4454⟩,⟨⟨(R u110 Z687 110),(R Z5618 u107 107),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1729,(R Z7418 u80 80),Z1729,Z1729⟩,(R u57 Z3020 57),Z4955⟩,⟨⟨(R u28 Z975 28),(R Z5833 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2019 71),(R Z7710 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3653,Z5095⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5290 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z6928,Z1235,Z1235⟩,(R Z2449 u107 107),Z4139⟩,⟨⟨(R u65 Z431 65),(R Z5410 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7224,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u71 Z751 71),(R Z5650 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1822 36),(R Z7473 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3326,Z5005⟩,⟨⟨(R Z1049 u29 29),Z6723,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2079 u100 100),Z7798,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3733,(R Z5142 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z6792 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7829,Z2207,Z2207⟩,Z3805⟩,⟨⟨(R u7 Z314 7),Z5342,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z7014 u52 52),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u57 Z2518 57),Z4286⟩,⟨⟨(R u76 Z525 76),(R Z5467 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1614,Z7277,Z1614,Z1614⟩,(R Z2876 u127 127),Z4908⟩,⟨⟨Z879,(R Z5766 u124 124),Z879,Z879⟩,⟨Z1920,Z7608,Z1920,Z1920⟩,Z3422,Z5039⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5216 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R Z6837 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3859⟩,⟨⟨(R u71 Z333 71),Z5370,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z7052,Z1384,Z1384⟩,Z2645,(R Z4347 u114 114)⟩,⟨⟨(R u93 Z641 93),(R Z5504 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1700 65),Z7349,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2940 57),Z4937⟩,⟨⟨Z926,(R Z5798 u107 107),Z926,Z926⟩,⟨(R u7 Z1984 7),Z7672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3517,Z5080⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5270,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,(R Z6879 u52 52),Z1222,Z1222⟩,(R u126 (R u110 Z2388 110) 126),Z4062⟩,⟨⟨(R u1 Z389 1),(R Z5391 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1412 28),(R Z7168 u52 52),(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R Z2714 u114 114) u124 124),(R Z4463 u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z5623 u107 107) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7435 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4960 u114 114)⟩,⟨⟨(R u28 Z984 28),(R Z5848 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2030,Z7719,Z2030,Z2030⟩,Z3672,Z5116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5301 u114 114) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),(R (R Z6944 u52 52) u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2454,(R Z4182 u124 124)⟩,⟨⟨(R u76 Z470 76),Z5432,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7237,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u63 Z2827 63),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R Z779 u12 12),(R (R Z5719 u107 107) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1829 36),(R (R Z7484 u52 52) u80 80),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z3353,Z5009⟩,⟨⟨(R u93 Z1067 93),(R Z6746 u52 52),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2086 57),(R Z7806 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3739,(R Z5151 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5200,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),Z6802,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,Z3826⟩,⟨⟨(R u71 Z319 71),(R Z5346 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z7021,Z1341,Z1341⟩,(R u121 Z2550 121),Z4297⟩,⟨⟨(R u76 Z581 76),(R Z5474 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z7286,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4921⟩,⟨⟨Z892,(R Z5772 u124 124),Z892,Z892⟩,⟨Z1925,(R Z7616 u52 52),Z1925,Z1925⟩,Z3430,(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5236,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z6858,Z1200,Z1200⟩,(R (R Z2318 u46 46) u61 61),Z3863⟩,⟨⟨(R u7 Z337 7),Z5375,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u92 92),(R Z7105 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2652,Z4430⟩,⟨⟨Z654,Z5603,Z654,Z654⟩,⟨Z1706,(R Z7375 u52 52),Z1706,Z1706⟩,(R u121 Z2955 121),(R Z4943 u107 107)⟩,⟨⟨Z958,(R (R (R Z5805 u107 107) u114 114) u124 124),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z7685 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3560,Z5084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5277 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1226,Z6909,Z1226,Z1226⟩,(R u126 (R u110 Z2394 110) 126),Z4083⟩,⟨⟨(R u1 Z402 1),Z5398,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1485 93),(R Z7198 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2735,Z4562⟩,⟨⟨(R u7 Z722 7),Z5634,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R Z7443 u80 80),Z1791,Z1791⟩,(R (R (R Z3069 u107 107) u124 124) u127 127),Z4981⟩,⟨⟨Z1000,(R (R Z5860 u114 114) u124 124),Z1000,Z1000⟩,⟨Z2045,(R Z7728 u52 52),Z2045,Z2045⟩,Z3708,Z5120⟩⟩,⟨⟨⟨Z268,Z5314,Z268,Z268⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6969 u52 52),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2475 u46 46) u64 64),Z4254⟩,⟨⟨(R u76 Z480 76),Z5436,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u93 Z1580 93),(R Z7246 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u63 Z2839 63),(R Z4667 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5740 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z7499 u52 52),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,Z3373,(R Z5015 u114 114)⟩,⟨⟨(R u30 Z1081 30),Z6756,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2119 121),(R Z7813 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3760,(R (R Z5159 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5205,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),Z6810,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2247 36),Z7843,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3830⟩,⟨⟨(R u71 Z324 71),(R Z5350 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1346 28),Z7027,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2585 u54 54) u58 58),(R Z4307 u124 124)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5484,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z7292 u52 52),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2914,Z4927⟩,⟨⟨Z904,Z5779,Z904,Z904⟩,⟨(R (R Z1945 u46 46) u54 54),Z7627,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3469,Z5058⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5240,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1210,Z6864,Z1210,Z1210⟩,Z2334,Z3880⟩,⟨⟨(R u7 Z342 7),(R Z5380 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1396 28),Z7121,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2660,(R Z4445 u114 114)⟩,⟨⟨Z663,(R Z5611 u114 114),Z663,Z663⟩,⟨(R u36 Z1723 36),Z7392,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2963 121),Z4948⟩,⟨⟨Z969,(R Z5817 u114 114),Z969,Z969⟩,⟨(R u71 Z2007 71),(R Z7703 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3603,Z5091⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5283 u107 107) u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1231,Z6913,Z1231,Z1231⟩,(R u63 Z2407 63),(R Z4115 u124 124)⟩,⟨⟨(R u65 Z421 65),(R Z5403 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z7215,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2757,(R Z4582 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z5640 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7464 u80 80),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4986⟩,⟨⟨(R Z1018 u92 92),Z6714,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2070,Z7778,Z2070,Z2070⟩,Z3716,Z5124⟩⟩,⟨⟨⟨Z287,Z5319,Z287,Z287⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6977,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2485,Z4263⟩,⟨⟨Z485,Z5440,Z485,Z485⟩,⟨(R u93 Z1590 93),(R Z7263 u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2855,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5750 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z7562 u52 52),Z1879,Z1879⟩,Z3384,(R Z5022 u107 107)⟩,⟨⟨Z1105,Z6761,Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7821 u52 52),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3776,(R Z5176 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5188 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6780 u80 80),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2177,Z7826,Z2177,Z2177⟩,Z3787⟩,⟨⟨Z295,Z5324,Z295,Z295⟩,⟨(R u28 Z1302 28),(R Z6990 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u57 Z2512 57),Z4274⟩,⟨⟨(R Z515 u12 12),Z5461,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1609 30),Z7273,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R Z2873 u127 127),Z4904⟩,⟨⟨Z864,(R Z5758 u107 107),Z864,Z864⟩,⟨Z1905,Z7605,Z1905,Z1905⟩,Z3413,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5213 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),Z6817,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),(R Z7851 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3840⟩,⟨⟨(R u71 Z330 71),(R Z5367 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,Z7033,Z1378,Z1378⟩,(R Z2635 u52 52),Z4330⟩,⟨⟨(R u93 Z628 93),(R Z5495 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),Z7326,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2929 u128 128),Z4933⟩,⟨⟨(R Z914 u114 114),(R (R Z5790 u107 107) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1973 u118 118),Z7639,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3500,Z5077⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5245 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1219,Z6874,Z1219,Z1219⟩,(R u126 (R u110 Z2382 110) 126),Z3885⟩,⟨⟨(R u71 Z366 71),(R Z5386 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1405 28),Z7154,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2665,Z4456⟩,⟨⟨Z705,(R (R Z5619 u107 107) u114 114),Z705,Z705⟩,⟨Z1732,(R (R Z7421 u52 52) u80 80),Z1732,Z1732⟩,(R u57 Z3021 57),Z4956⟩,⟨⟨Z976,(R Z5840 u114 114),Z976,Z976⟩,⟨(R u71 Z2021 71),Z7713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3656,(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5292 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),(R Z6939 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2450 u107 107) u127 127),Z4146⟩,⟨⟨Z440,Z5412,Z440,Z440⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7225 u52 52),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2769 u118 118) u125 125),(R Z4602 u107 107)⟩,⟨⟨Z762,Z5714,Z762,Z762⟩,⟨(R u36 Z1823 36),(R Z7479 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z3328,(R Z5006 u114 114)⟩,⟨⟨(R u93 Z1051 93),Z6725,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2081 u100 100),Z7799,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3735,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5197,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z6793,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z7830 u52 52),Z2210,Z2210⟩,Z3806⟩,⟨⟨(R u7 Z316 7),(R Z5343 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7017,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 Z2544 121),(R Z4289 u114 114)⟩,⟨⟨(R Z545 u107 107),Z5469,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u30 (R u28 Z1617 28) 30),Z7278,(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,(R Z2877 u127 127),Z4914⟩,⟨⟨Z882,(R Z5768 u114 114),Z882,Z882⟩,⟨Z1921,Z7613,Z1921,Z1921⟩,Z3425,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),(R Z6854 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2295,Z3860⟩,⟨⟨Z334,(R Z5371 u124 124),Z334,Z334⟩,⟨Z1386,Z7064,Z1386,Z1386⟩,Z2646,Z4358⟩,⟨⟨Z647,(R Z5506 u124 124),Z647,Z647⟩,⟨(R u65 Z1701 65),(R Z7351 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2945 57),Z4939⟩,⟨⟨Z938,(R Z5799 u107 107),Z938,Z938⟩,⟨(R u7 Z1986 7),Z7673,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3545,Z5081⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,(R Z6881 u52 52),Z1223,Z1223⟩,(R u126 (R u110 Z2390 110) 126),Z4077⟩,⟨⟨(R u1 Z392 1),Z5393,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z7175,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z4546 u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z5626 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7437 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u63 (R u57 Z3031 57) 63),Z4962⟩,⟨⟨(R u28 Z987 28),(R Z5850 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z2041 36),Z7723,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3677,Z5117⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5305 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6957 u52 52),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2461,(R Z4183 u124 124)⟩,⟨⟨Z476,Z5433,Z476,Z476⟩,⟨(R u30 (R Z1521 u29 29) 30),Z7241,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,(R u63 Z2830 63),(R Z4642 u124 124)⟩,⟨⟨(R Z780 u12 12),(R (R Z5723 u107 107) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1831 36),(R (R Z7488 u52 52) u80 80),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3355,(R Z5010 u124 124)⟩,⟨⟨Z1072,Z6748,Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z7808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3756,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5201,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),(R Z6804 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2243,Z7836,Z2243,Z2243⟩,Z3827⟩,⟨⟨(R u71 Z320 71),Z5347,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1342 28),Z7022,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u121 Z2551 121),Z4299⟩,⟨⟨(R u76 Z587 76),(R Z5477 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7287,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4922⟩,⟨⟨Z895,(R Z5775 u114 114),Z895,Z895⟩,⟨Z1928,(R Z7621 u52 52),Z1928,Z1928⟩,Z3445,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5237,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,Z6859,Z1201,Z1201⟩,(R (R Z2319 u46 46) u61 61),Z3866⟩,⟨⟨(R u7 Z338 7),(R Z5376 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1391 u92 92),Z7107,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2655,(R Z4434 u107 107)⟩,⟨⟨(R u30 Z655 30),(R Z5606 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1712,Z7378,Z1712,Z1712⟩,(R u121 Z2956 121),Z4945⟩,⟨⟨Z964,(R (R Z5809 u107 107) u124 124),Z964,Z964⟩,⟨(R u7 Z1993 7),(R Z7687 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3581,Z5085⟩⟩,⟨⟨⟨Z141,(R Z5278 u107 107),Z141,Z141⟩,⟨Z1228,Z6910,Z1228,Z1228⟩,(R u110 Z2396 110),Z4094⟩,⟨⟨(R u1 Z404 1),Z5399,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u93 Z1487 93),(R (R Z7200 u52 52) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2740 u54 54) u61 61),(R Z4566 u114 114)⟩,⟨⟨(R u7 Z723 7),(R Z5636 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,(R Z7457 u80 80),Z1803,Z1803⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4982 u107 107)⟩,⟨⟨Z1008,(R Z5864 u124 124),Z1008,Z1008⟩,⟨(R u36 Z2047 36),Z7729,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3710,(R Z5121 u114 114)⟩⟩,⟨⟨⟨Z269,Z5316,Z269,Z269⟩,⟨(R u121 Z1276 121),Z6971,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2477 u46 46) u64 64),Z4255⟩,⟨⟨(R u76 Z481 76),(R Z5437 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1581 93),Z7247,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u63 Z2840 63),(R Z4682 u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5741 u114 114) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z7520 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,Z3375,Z5017⟩,⟨⟨(R u30 Z1087 30),Z6757,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2126 121),Z7814,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3762,(R Z5161 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5206 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),Z6811,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z7844 u52 52),Z2248,Z2248⟩,Z3831⟩,⟨⟨(R u71 Z325 71),Z5363,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1347 28),(R Z7029 u52 52),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4308 u124 124)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5486 u124 124),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1659,(R Z7294 u80 80),Z1659,Z1659⟩,Z2923,(R Z4928 u107 107)⟩,⟨⟨Z907,(R Z5781 u124 124),Z907,Z907⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7628 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3470,Z5060⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5241 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1212,Z6865,Z1212,Z1212⟩,Z2336,Z3881⟩,⟨⟨(R u7 Z343 7),(R Z5382 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1398 28),Z7124,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2661,(R Z4446 u114 114)⟩,⟨⟨(R u30 Z664 30),Z5613,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1724 36),Z7396,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4949⟩,⟨⟨Z970,(R Z5821 u124 124),Z970,Z970⟩,⟨(R u71 Z2010 71),Z7705,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3613,Z5092⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5285,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1232,(R Z6915 u52 52),Z1232,Z1232⟩,(R u63 Z2411 63),Z4130⟩,⟨⟨(R u65 Z422 65),(R Z5404 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7220,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2758,(R Z4583 u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5641 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R (R Z7466 u52 52) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4987⟩,⟨⟨(R Z1020 u92 92),Z6715,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2076,(R Z7792 u52 52),Z2076,Z2076⟩,Z3718,(R Z5125 u124 124)⟩⟩,⟨⟨⟨Z290,Z5320,Z290,Z290⟩,⟨Z1288,Z6981,Z1288,Z1288⟩,(R u110 Z2491 110),Z4264⟩,⟨⟨Z491,(R Z5441 u124 124),Z491,Z491⟩,⟨(R u93 Z1591 93),Z7265,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2858,Z4698⟩,⟨⟨(R u65 Z847 65),(R Z5753 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z7564 u52 52),Z1894,Z1894⟩,Z3385,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z1108,(R Z6762 u52 52),Z1108,Z1108⟩,⟨(R (R Z2159 u46 46) u58 58),Z7822,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3778,(R Z5179 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5190 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6788 u80 80),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2194,Z7827,Z2194,Z2194⟩,Z3801⟩,⟨⟨Z296,(R Z5325 u124 124),Z296,Z296⟩,⟨(R u30 Z1305 30),Z6991,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 Z2515 57),(R Z4278 u107 107)⟩,⟨⟨(R Z518 u12 12),(R Z5462 u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1611 28),Z7274,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2874,Z4905⟩,⟨⟨Z875,(R (R Z5759 u107 107) u124 124),Z875,Z875⟩,⟨Z1914,Z7606,Z1914,Z1914⟩,Z3415,Z5037⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5214,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1171 71),(R Z6827 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2259 36),(R Z7852 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3854⟩,⟨⟨(R u71 Z331 71),Z5368,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R Z7036 u52 52),Z1379,Z1379⟩,(R Z2637 u52 52),(R Z4334 u107 107)⟩,⟨⟨(R u93 Z631 93),(R (R Z5497 u114 114) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1695 65),Z7327,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2930 u118 118) u128 128),Z4934⟩,⟨⟨(R Z915 u114 114),(R (R Z5794 u107 107) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1977,(R Z7665 u52 52),Z1977,Z1977⟩,Z3503,Z5078⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1220,Z6875,Z1220,Z1220⟩,(R u126 (R u110 Z2384 110) 126),Z4053⟩,⟨⟨(R u71 Z367 71),(R (R Z5388 u107 107) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1407 28),Z7157,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2699,Z4458⟩,⟨⟨(R u7 Z707 7),(R Z5620 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7423 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z3022 57),(R Z4957 u107 107)⟩,⟨⟨(R u28 Z978 28),(R (R Z5841 u114 114) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2022 71),Z7714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3661,Z5099⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5296 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1250 57),(R Z6941 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2452 u107 107) u127 127),Z4150⟩,⟨⟨(R Z461 u12 12),(R Z5413 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7226,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2770 u118 118) u125 125),(R Z4610 u107 107)⟩,⟨⟨Z773,(R Z5715 u124 124),Z773,Z773⟩,⟨(R u36 Z1825 36),(R Z7482 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3335,Z5007⟩,⟨⟨Z1053,Z6726,Z1053,Z1053⟩,⟨(R Z2082 u100 100),(R Z7801 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3737,(R Z5146 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),Z6795,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z7831,Z2212,Z2212⟩,Z3808⟩,⟨⟨(R u7 Z317 7),Z5344,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7018,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2547 121),(R Z4291 u114 114)⟩,⟨⟨(R u76 Z574 76),Z5470,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 (R u28 Z1618 28) 30),Z7283,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,Z2878,(R Z4915 u114 114)⟩,⟨⟨Z885,Z5770,Z885,Z885⟩,⟨Z1923,Z7614,Z1923,Z1923⟩,Z3427,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6856,Z1182,Z1182⟩,Z2310,Z3861⟩,⟨⟨(R u7 Z335 7),(R Z5373 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u92 92),(R Z7078 u80 80),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2647,(R Z4362 u124 124)⟩,⟨⟨Z652,Z5598,Z652,Z652⟩,⟨(R u65 Z1703 65),Z7372,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57),Z4941⟩,⟨⟨Z941,(R (R Z5800 u107 107) u124 124),Z941,Z941⟩,⟨(R u7 Z1987 7),(R Z7683 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3546,(R Z5082 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5273,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,(R Z6883 u52 52),Z1224,Z1224⟩,(R u126 (R u110 Z2391 110) 126),Z4079⟩,⟨⟨(R u1 Z398 1),(R Z5395 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z7189 u80 80),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4547 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5630 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z7440 u80 80),Z1765,Z1765⟩,(R u57 Z3034 57),(R Z4964 u124 124)⟩,⟨⟨Z997,(R (R Z5855 u114 114) u124 124),Z997,Z997⟩,⟨(R u36 Z2042 36),Z7726,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3696,(R Z5118 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z5308 u124 124),Z247,Z247⟩,⟨(R u121 Z1270 121),Z6963,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,(R Z4246 u124 124)⟩,⟨⟨(R u76 Z478 76),(R Z5434 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1553,Z7243,Z1553,Z1553⟩,(R u63 Z2833 63),(R Z4643 u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z5732 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1833 36),Z7490,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3357,(R Z5012 u107 107)⟩,⟨⟨Z1076,(R Z6749 u80 80),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z7810 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3758,(R Z5157 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5202 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z6806,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2244 36),(R Z7838 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3828⟩,⟨⟨(R u71 Z321 71),Z5348,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1343 28),Z7023,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4305 u124 124)⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z5479 u107 107) u124 124),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z7288 u52 52),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4924⟩,⟨⟨Z901,(R Z5776 u114 114),Z901,Z901⟩,⟨Z1931,Z7624,Z1931,Z1931⟩,Z3446,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5238 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,Z6860,Z1203,Z1203⟩,(R (R Z2320 u46 46) u61 61),Z3868⟩,⟨⟨(R u7 Z339 7),Z5378,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),Z7117,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2656,Z4438⟩,⟨⟨Z657,(R Z5608 u107 107),Z657,Z657⟩,⟨(R u36 Z1715 36),Z7382,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u121 Z2957 121),(R Z4946 u114 114)⟩,⟨⟨Z966,(R (R Z5812 u107 107) u124 124),Z966,Z966⟩,⟨(R u7 Z1996 7),Z7700,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3583,(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5279 u107 107) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1229,Z6911,Z1229,Z1229⟩,Z2402,Z4096⟩,⟨⟨(R u65 Z415 65),Z5400,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1490 93),(R Z7201 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2741 u54 54) u61 61),Z4570⟩,⟨⟨(R u7 Z725 7),(R Z5638 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7461 u80 80),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4984⟩,⟨⟨Z1009,(R Z5866 u124 124),Z1009,Z1009⟩,⟨Z2054,(R Z7732 u52 52),Z2054,Z2054⟩,Z3712,Z5122⟩⟩,⟨⟨⟨Z270,Z5317,Z270,Z270⟩,⟨(R u121 Z1277 121),Z6974,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2480 u46 46) u64 64),Z4261⟩,⟨⟨(R u76 Z482 76),Z5438,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u93 Z1582 93),Z7260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2852,(R Z4683 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5745 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z7537 u52 52),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z3378,Z5018⟩,⟨⟨(R u30 Z1093 30),Z6758,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2128 121),(R Z7817 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3763,(R (R Z5163 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5209,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1163 71),Z6812,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2250 36),Z7845,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3833⟩,⟨⟨(R u71 Z326 71),(R Z5364 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1349 28),Z7030,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2613,Z4318⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5488 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u1 Z1672 1),(R Z7303 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2925 u118 118) u128 128),Z4930⟩,⟨⟨Z911,Z5783,Z911,Z911⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7632 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3471,(R Z5071 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1213,(R Z6867 u52 52),Z1213,Z1213⟩,(R Z2347 u125 125),Z3882⟩,⟨⟨(R u7 Z344 7),(R Z5383 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1399 28),(R Z7126 u52 52),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2662,(R Z4447 u114 114)⟩,⟨⟨(R u30 Z666 30),(R Z5615 u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1726 36),(R (R Z7409 u52 52) u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z3018,(R Z4950 u124 124)⟩,⟨⟨Z971,(R Z5824 u114 114),Z971,Z971⟩,⟨(R u71 Z2013 71),Z7707,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3644,(R Z5093 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5287,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1233,Z6916,Z1233,Z1233⟩,(R u63 Z2413 63),Z4131⟩,⟨⟨(R u65 Z424 65),(R Z5405 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7221,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2761,(R Z4590 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5645 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1819 36),(R Z7469 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3319,Z4988⟩,⟨⟨(R Z1021 u92 92),(R Z6716 u80 80),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z2077 u100 100),Z7793,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3719,Z5138⟩⟩,⟨⟨⟨Z292,(R Z5321 u114 114),Z292,Z292⟩,⟨(R u30 (R u28 Z1289 28) 30),Z6983,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,(R (R Z2505 u80 80) u128 128),Z4269⟩,⟨⟨Z493,Z5454,Z493,Z493⟩,⟨(R Z1604 u127 127),Z7266,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2863,(R Z4702 u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z5754 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z7576 u52 52),Z1897,Z1897⟩,Z3386,(R Z5025 u107 107)⟩,⟨⟨Z1114,(R Z6764 u80 80),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),Z7823,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3780,(R (R Z5181 u114 114) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19052 ok19052)
