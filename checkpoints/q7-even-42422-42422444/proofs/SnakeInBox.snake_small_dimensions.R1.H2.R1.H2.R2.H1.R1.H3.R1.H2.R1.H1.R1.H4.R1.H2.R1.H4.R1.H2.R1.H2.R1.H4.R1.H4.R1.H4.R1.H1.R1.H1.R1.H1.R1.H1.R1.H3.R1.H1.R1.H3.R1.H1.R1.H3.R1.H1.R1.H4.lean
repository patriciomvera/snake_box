import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s18092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857685043019820) (lf 57349) (lf 57349)) (node (lf 2031801) (lf 137999715745828) (lf 2031801) (lf 2031801)) (lf 1099008066820260036) (lf 3252619)) (node (node (lf 94568470126724) (lf 136347495776310) (lf 94568470126724) (lf 94568470126724)) (node (lf 97926681079912863791333380) (lf 7305631303900850290696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857723101360) (lf 6040240152)) (node (node (lf 18143888236557) (lf 116554004594764) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385788735498) (lf 101165807435798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941693) (lf 1026906483658948636)) (node (node (lf 58827831877675) (lf 1130494775062216712) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426865737) (lf 107759119450180) (lf 66526426865737) (lf 66526426865737)) (lf 3506485) (lf 15301640268))) (node (node (node (lf 1597603) (lf 900822184887795766) (lf 1597603) (lf 1597603)) (node (lf 12684992669) (lf 138000118644778) (lf 12684992669) (lf 12684992669)) (lf 135805189808295) (lf 3539325)) (node (node (lf 10403094675) (lf 102261695660090) (lf 10403094675) (lf 10403094675)) (node (lf 56630687883331) (lf 7674728314962298044424) (lf 56630687883331) (lf 56630687883331)) (lf 2056439) (lf 125351037075480)) (node (node (lf 8117414155484147122316) (lf 1144039658134208588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712209) (lf 972886377069330454) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 11543461932)) (node (node (lf 130303739125901) (lf 1130493675819008012) (lf 130303739125901) (lf 130303739125901)) (lf 104576584816600607743361050) (lf 3522881) (lf 16643981398))) (node (node (node (lf 13221601413) (lf 109957203165238) (lf 13221601413) (lf 13221601413)) (node (lf 175926223028272) (lf 138001863229508) (lf 175926223028272) (lf 175926223028272)) (lf 61030076801067) (lf 1117009263874179083)) (node (node (lf 954848892909928580) (lf 1026926274868363328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729796874311) (lf 7305577262904345001996) (lf 57729796874311) (lf 57729796874311)) (lf 8523800679) (lf 7114276888)) (node (node (lf 12886220956) (lf 9150611997831264501844) (lf 12886220956) (lf 12886220956)) (node (lf 51133264076821) (lf 7674737335355692335136) (lf 51133264076821) (lf 51133264076821)) (lf 3244303) (lf 16643981366)) (node (node (lf 1958059) (lf 1130534358286712852) (lf 1958059) (lf 1958059)) (lf 745503) (lf 3391829) (lf 139654620758136))) (node (node (node (lf 1638537) (lf 116555346772022) (lf 1638537) (lf 1638537)) (node (lf 5570650179) (lf 7305577260705321746440) (lf 5570650179) (lf 5570650179)) (lf 1957999) (lf 737304)) (node (node (lf 10330573015638421454868) (lf 9371900862525073948744) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 119311039013063) (lf 972858889278242836) (lf 119311039013063) (lf 119311039013063)) (lf 1121531563521802424) (lf 139648446742556)) (node (node (lf 3020202019) (lf 1144050653250650198) (lf 3020202019) (lf 3020202019)) (node (lf 9003002018649834291348) (lf 972881985465417790) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211559) (lf 126456722931776)) (node (node (lf 12550824083) (lf 1130500273828397082) (lf 12550824083) (lf 12550824083)) (lf 6913040483) (lf 3228009) (lf 864785692495446060)))) (node (node (node (node (lf 548869) (lf 1026915279752052780) (lf 548869) (lf 548869)) (node (lf 34638576050203) (lf 138001058676774) (lf 34638576050203) (lf 34638576050203)) (lf 1099008066820014244) (lf 3449251)) (node (node (lf 5435957261) (lf 9150449853951027707962) (lf 5435957261) (lf 5435957261)) (node (lf 125908377182403) (lf 828752500516749320) (lf 125908377182403) (lf 125908377182403)) (lf 974947) (lf 1026922976333217816)) (node (node (lf 10478164982626875768844) (lf 1117009263874179148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 100344827939109294114947140) (lf 87967909806102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800687) (lf 1026906483659030556)) (node (node (lf 12550774955) (lf 1130507969201946632) (lf 12550774955) (lf 12550774955)) (node (lf 8120901657) (lf 972886378143219782) (lf 8120901657) (lf 8120901657)) (lf 3424567) (lf 17046683724))) (node (node (node (lf 1409359877) (lf 1035930175722176566) (lf 1409359877) (lf 1409359877)) (node (lf 69823350956087) (lf 1130517867491098672) (lf 69823350956087) (lf 69823350956087)) (lf 1108012517094375590) (lf 11543085063)) (node (node (lf 1220629) (lf 1035930175990972474) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848774) (lf 936823494653067272) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056419) (lf 116554273030168)) (node (node (lf 2080595991) (lf 139646433312844) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 882806692369694746) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 136350985551916)) (node (node (lf 6936768500368374268044) (lf 101164466003980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6241869901) (lf 3162439) (lf 868442))) (node (node (node (lf 73735) (lf 1117002666804314166) (lf 73735) (lf 73735)) (node (lf 106115691389105) (lf 16845176906) (lf 106115691389105) (lf 106115691389105)) (lf 109412288176133265261609002) (lf 1117019159478976519)) (node (node (lf 84023517438318590189256710) (lf 1026926275271098432) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57729259986953) (lf 666609717644263436) (lf 57729259986953) (lf 57729259986953)) (lf 7986667575) (lf 94568469331996)) (node (node (lf 1335331) (lf 125351037190230) (lf 1335331) (lf 1335331)) (node (lf 12544200349672429731860) (lf 101166076461092) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3162391) (lf 12482953274)) (node (node (lf 1450033) (lf 138000118136854) (lf 1450033) (lf 1450033)) (lf 1040463) (lf 3539285) (lf 94563771793452))) (node (node (node (lf 352267) (lf 125351037157430) (lf 352267) (lf 352267)) (node (lf 15235326147) (lf 720650709317632008) (lf 15235326147) (lf 15235326147)) (lf 69826438291535) (lf 16643981336)) (node (node (lf 85231410240267290920763402) (lf 1117002666804428872) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 114912455598217) (lf 7305631310497920057364) (lf 114912455598217) (lf 114912455598217)) (lf 1007723) (lf 900805692213346332)) (node (node (lf 125905692565637) (lf 1117019159478976602) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973401685) (lf 107764488405060) (lf 5973401685) (lf 5973401685)) (lf 3162411) (lf 13422395464)) (node (node (lf 169328146415636) (lf 1130534358689366042) (lf 169328146415636) (lf 169328146415636)) (lf 15369789635) (lf 3441003) (lf 900814489514475564)))) (node (node (node (node (lf 548883) (lf 1035922479141044268) (lf 548883) (lf 548883)) (node (lf 9224227824150620029098) (lf 1130500274902138922) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029942616103) (lf 3187075)) (node (node (lf 3288604689) (lf 102261695545402) (lf 3288604689) (lf 3288604689)) (node (lf 125908377182341) (lf 882806691161735176) (lf 125908377182341) (lf 125908377182341)) (lf 1007699) (lf 1116998268757737496)) (node (node (lf 88521223348365) (lf 7114244172) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436465223) (lf 972874282441244694) (lf 5436465223) (lf 5436465223)) (lf 140204511772910) (lf 1144000075715657756)) (node (node (lf 26941055131685) (lf 1130517864806744072) (lf 26941055131685) (lf 26941055131685)) (lf 14564360392) (lf 3473723) (lf 126458065109076))) (node (node (node (lf 2483134469) (lf 900825483422728246) (lf 2483134469) (lf 2483134469)) (node (lf 11732696719070832541726) (lf 134704671424600) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 57731273498697) (lf 16643981319)) (node (node (lf 5704491029) (lf 900825483691229248) (lf 5704491029) (lf 5704491029)) (node (lf 15436677319) (lf 5903624713299868942348) (lf 15436677319) (lf 15436677319)) (lf 9224480056518695862450) (lf 6040502296)) (node (node (lf 253975) (lf 116555346788436) (lf 253975) (lf 253975)) (node (lf 5704933395) (lf 936833391868379162) (lf 5704933395) (lf 5704933395)) (lf 3178761) (lf 13422362678)) (node (node (lf 8707709974640019669132) (lf 1130488178797658132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761885) (lf 3457353) (lf 15301689444))) (node (node (node (lf 1122313) (lf 125351037075510) (lf 1122313) (lf 1122313)) (node (lf 869299194305118384) (lf 5460866824533992112136) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742797) (lf 1026906483658555416)) (node (node (lf 48929945346069) (lf 109957203198024) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166948361) (lf 828750301761896460) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 10469605404)) (node (node (lf 11208532131) (lf 139646433181782) (lf 11208532131) (lf 11208532131)) (node (lf 119311307530437) (lf 101166210678822) (lf 119311307530437) (lf 119311307530437)) (lf 3408153) (lf 12483117114)) (node (node (lf 1450157) (lf 138001997414422) (lf 1450157) (lf 1450157)) (lf 12913288354633530064926) (lf 3277151) (lf 837764093791649836))) (node (node (node (lf 42334217707533) (lf 7114276918) (lf 42334217707533) (lf 42334217707533)) (node (lf 42336097181763) (lf 972852292208476168) (lf 42336097181763) (lf 42336097181763)) (lf 17114718439) (lf 94563100622872)) (node (node (lf 102814874558611) (lf 1117002666804461640) (lf 102814874558611) (lf 102814874558611)) (node (lf 936859236700815496) (lf 828752501322055700) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056379) (lf 1035913683047727132)) (node (node (lf 125355399856260) (lf 1144050653250650202) (lf 125355399856260) (lf 125355399856260)) (node (lf 8120901719) (lf 114361557975114) (lf 8120901719) (lf 8120901719)) (lf 3178801) (lf 125357748158536)) (node (node (lf 34638307581975) (lf 1130507970812559392) (lf 34638307581975) (lf 34638307581975)) (lf 1035953273856082082) (lf 3285391) (lf 9150485875051465343020)))) (node (node (node (node (lf 1335429) (lf 1026915280154820652) (lf 1335429) (lf 1335429)) (node (lf 12685107373) (lf 1130512369530224682) (lf 12685107373) (lf 12685107373)) (lf 61029808136231) (lf 3416479)) (node (node (lf 5570207763) (lf 1026922976333447226) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276495052932) (lf 972878683709308936) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 679987) (lf 1117002666804314136)) (node (node (lf 121506572181645) (lf 7114276940) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449731147) (lf 12348882966) (lf 7449731147) (lf 7449731147)) (lf 3162371) (lf 109962706092076)) (node (node (lf 26941055082509) (lf 666609718919331852) (lf 26941055082509) (lf 26941055082509)) (lf 6241869851) (lf 3350935) (lf 737366))) (node (node (node (lf 11074084997) (lf 1116998268757737526) (lf 11074084997) (lf 11074084997)) (node (lf 17114325179) (lf 138001460576318) (lf 17114325179) (lf 17114325179)) (lf 1621353597059760200) (lf 5100716043)) (node (node (lf 117108525670533) (lf 1026926274868248640) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933166964805) (lf 6493920523659648335884) (lf 48933166964805) (lf 48933166964805)) (lf 8523817079) (lf 136347495612440)) (node (node (lf 2214830105) (lf 1035944469373599828) (lf 2214830105) (lf 2214830105)) (node (lf 116562394103954) (lf 936849888300892192) (lf 116562394103954) (lf 116562394103954)) (lf 3244301) (lf 737334)) (node (node (lf 1564849) (lf 1130500273425743892) (lf 1564849) (lf 1564849)) (lf 14832803997) (lf 3490125) (lf 136354877866086))) (node (node (node (lf 9740205143287027277830) (lf 139646433067062) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1597507) (lf 666607513118081032) (lf 1597507) (lf 1597507)) (lf 7315497005) (lf 13422362648)) (node (node (lf 18143619751945) (lf 1117002666804346952) (lf 18143619751945) (lf 18143619751945)) (node (lf 99135754527527676485877828) (lf 882806691430170636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 206716307046488) (lf 125354795368476)) (node (node (lf 12013854883) (lf 126450951569494) (lf 12013854883) (lf 12013854883)) (node (lf 9003002018649834406084) (lf 972878686393663536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3440925) (lf 12885524544)) (node (node (lf 450611) (lf 1130491477735243802) (lf 450611) (lf 450611)) (lf 663585) (lf 3391845) (lf 9371783753541599313964))) (node (node (node (lf 94568470126724) (lf 125351439925302) (lf 94568470126724) (lf 94568470126724)) (node (lf 42336097181701) (lf 7231817306008113594376) (lf 42336097181701) (lf 42336097181701)) (lf 16040730801) (lf 1035922479140667416)) (node (node (lf 102265051635858) (lf 9150611991234194735176) (lf 102265051635858) (lf 102265051635858)) (node (lf 58829979639883) (lf 882806691967041556) (lf 58829979639883) (lf 58829979639883)) (lf 2056429) (lf 9150449837458353291292)) (node (node (lf 1324114368157466630) (lf 1130484879457419272) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 66526426882073) (lf 1071975470918910040) (lf 66526426882073) (lf 66526426882073)) (lf 3375413) (lf 139651399532616)) (node (node (lf 11437512784544503578646) (lf 1130496975964553252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 13134568226422340206660) (lf 3359091) (lf 94565114150956))))) (node (node (node (node (node (lf 90117) (lf 954857686116761644) (lf 90117) (lf 90117)) (node (lf 16644571321) (lf 1130534359360454692) (lf 16644571321) (lf 16644571321)) (lf 1099008066820260004) (lf 3375481)) (node (node (lf 9961593097067841011718) (lf 139646433312822) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 97926681115941660810297348) (lf 7674566185375712411656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15973613744) (lf 125351036895256)) (node (node (lf 15944730714125) (lf 116554273030220) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388921925) (lf 891800691847462934) (lf 44535388921925) (lf 44535388921925)) (lf 1810621) (lf 1116978477548535836)) (node (node (lf 10994520700901422022666) (lf 1130496974085505032) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 66526426865689) (lf 936856481612562500) (lf 66526426865689) (lf 66526426865689)) (lf 3522869) (lf 15435874380))) (node (node (node (lf 106663500726404) (lf 102259682132022) (lf 106663500726404) (lf 106663500726404)) (node (lf 1564735) (lf 1130534359763107882) (lf 1564735) (lf 1564735)) (lf 1108016365720846534) (lf 3359103)) (node (node (lf 12013756563) (lf 1116994970223067194) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 882780300735184904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651) (lf 126450682920984)) (node (node (lf 8117414157133615890572) (lf 1117019159478976588) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436448841) (lf 118753161986070) (lf 5436448841) (lf 5436448841)) (lf 3252619) (lf 125355869110316)) (node (node (lf 103915728511141) (lf 1130494775330652172) (lf 103915728511141) (lf 103915728511141)) (lf 1810525) (lf 3547567) (lf 17046683734))) (node (node (node (lf 11074183301) (lf 1026930672914726966) (lf 11074183301) (lf 11074183301)) (node (lf 175926223028256) (lf 138001997447238) (lf 175926223028256) (lf 175926223028256)) (lf 61030076604459) (lf 126450683002891)) (node (node (lf 116558702747780) (lf 1035933474257322048) (lf 116558702747780) (lf 116558702747780)) (node (lf 44535120453641) (lf 666609715630997516) (lf 44535120453641) (lf 44535120453641)) (lf 8523800631) (lf 139646433181720)) (node (node (lf 1319068) (lf 1117009263874359380) (lf 1319068) (lf 1319068)) (node (lf 48933972254741) (lf 891800694129475616) (lf 48933972254741) (lf 48933972254741)) (lf 3260687) (lf 17046683702)) (node (node (lf 1564839) (lf 137999044263958) (lf 1564839) (lf 1564839)) (lf 712783) (lf 3424597) (lf 900814488306368556))) (node (node (node (lf 13422895236) (lf 1117009263874179126) (lf 13422895236) (lf 13422895236)) (node (lf 6644392003) (lf 7674512142180183867400) (lf 6644392003) (lf 6644392003)) (lf 69826438324327) (lf 15301640216)) (node (node (lf 10330573015638421454856) (lf 109957203279944) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 114912455614601) (lf 81370839957524) (lf 114912455614601) (lf 114912455614601)) (lf 136905573990584) (lf 774704903586414620)) (node (node (lf 6778363941) (lf 125351439925338) (lf 6778363941) (lf 6778363941)) (node (lf 5839151127) (lf 104465953521726) (lf 5839151127) (lf 5839151127)) (lf 3227943) (lf 12885770304)) (node (node (lf 102266595197074) (lf 1130507970409906202) (lf 102266595197074) (lf 102266595197074)) (lf 7181475939) (lf 3309929) (lf 8486367059599694495788)))) (node (node (node (node (lf 286731) (lf 94565114232876) (lf 286731) (lf 286731)) (node (lf 32439015923739) (lf 1130507971215212582) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 3473785)) (node (node (lf 2214731785) (lf 9150485882748046737466) (lf 2214731785) (lf 2214731785)) (node (lf 125908377215173) (lf 7969759126551875895304) (lf 125908377215173) (lf 125908377215173)) (lf 974931) (lf 954868679756480536)) (node (node (lf 88521223397525) (lf 1144030862041055308) (lf 88521223397525) (lf 88521223397525)) (node (lf 100344827939109294114947084) (lf 101166075904022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523800639) (lf 1144000075715493916)) (node (node (lf 102815948431523) (lf 1130511267736879112) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526426767385) (lf 114356189265994) (lf 66526426767385) (lf 66526426767385)) (lf 3522871) (lf 14227783764))) (node (node (node (lf 2483101701) (lf 102261695397942) (lf 2483101701) (lf 2483101701)) (node (lf 69823350956063) (lf 1130534360165761072) (lf 69823350956063) (lf 69823350956063)) (lf 1108016365720617126) (lf 11543085067)) (node (node (lf 5704425491) (lf 1116994970223198266) (lf 5704425491) (lf 5704425491)) (node (lf 13423403202) (lf 74773770616840) (lf 13423403202) (lf 13423403202)) (lf 1859795) (lf 1035944469373550616)) (node (node (lf 4228112411) (lf 1144050653250650188) (lf 4228112411) (lf 4228112411)) (node (lf 5839167571) (lf 936849887898239002) (lf 5839167571) (lf 5839167571)) (lf 3514795) (lf 139649520484396)) (node (node (lf 8707709976289488486564) (lf 137998105133068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6241869853) (lf 3227975) (lf 16643981402))) (node (node (node (lf 188423) (lf 1144024264971190326) (lf 188423) (lf 188423)) (node (lf 106115691389089) (lf 138004682096714) (lf 106115691389089) (lf 106115691389089)) (lf 109412288167125515646877738) (lf 10469212184)) (node (node (lf 84023517546408279781031942) (lf 9372062987713613070400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57729796874309) (lf 8781316788803793485836) (lf 57729796874309) (lf 57729796874309)) (lf 17114800375) (lf 10469425180)) (node (node (lf 2617548835) (lf 126450683035734) (lf 2617548835) (lf 2617548835)) (node (lf 12544182333624451366932) (lf 7969786164642314584102) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3227927) (lf 12482986042)) (node (node (lf 1369129474381414416) (lf 138000520839190) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1040415) (lf 3359067) (lf 94565113970732))) (node (node (node (lf 614411) (lf 7114244150) (lf 614411) (lf 614411)) (node (lf 14161600707) (lf 101164196741128) (lf 14161600707) (lf 14161600707)) (lf 1648378493627318350) (lf 17046683672)) (node (node (lf 85232590831888008332066826) (lf 1144024264971305032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 119310502109321) (lf 7674566191972782178324) (lf 119310502109321) (lf 119310502109321)) (lf 1007707) (lf 85767007682588)) (node (node (lf 94569074278532) (lf 1144040757645852762) (lf 94569074278532) (lf 94569074278532)) (node (lf 48934106603593) (lf 936857586492899398) (lf 48934106603593) (lf 48934106603593)) (lf 3195179) (lf 116561655005256)) (node (node (lf 20669825044) (lf 1130496975696117792) (lf 20669825044) (lf 20669825044)) (lf 15369789603) (lf 3457387) (lf 8412616112101741101100)))) (node (node (node (node (lf 548899) (lf 94565114265644) (lf 548899) (lf 548899)) (node (lf 9224227824150620029082) (lf 138001058709546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 65427989127207) (lf 3219847)) (node (node (lf 5436219409) (lf 1116994970222952506) (lf 5436219409) (lf 5436219409)) (node (lf 1026937276696404162) (lf 891813890416492552) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1007667) (lf 109956934729752)) (node (node (lf 121506840682645) (lf 136347495612492) (lf 121506840682645) (lf 121506840682645)) (node (lf 663631) (lf 104465953177622) (lf 663631) (lf 663631)) (lf 1148555360443678910) (lf 11543167020)) (node (node (lf 26941055131661) (lf 1130522262853320712) (lf 26941055131661) (lf 26941055131661)) (lf 16644776148) (lf 3522875) (lf 14227947604))) (node (node (node (lf 4630618117) (lf 105558217064502) (lf 4630618117) (lf 4630618117)) (node (lf 12953575611) (lf 138004682702958) (lf 12953575611) (lf 12953575611)) (lf 66527500755017) (lf 109955995058183)) (node (node (lf 5704425477) (lf 7822320312737077985344) (lf 5704425477) (lf 5704425477)) (node (lf 15436669122) (lf 6051198665889813790732) (lf 15436669122) (lf 15436669122)) (lf 2040053) (lf 125351037157400)) (node (node (lf 516127) (lf 1117009263874195540) (lf 516127) (lf 516127)) (node (lf 6107619411) (lf 828759099197227040) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 622646)) (node (node (lf 8707709976289488437388) (lf 1130491477332590612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241820749) (lf 3195211) (lf 136354743648356))) (node (node (node (lf 9739988966106397196292) (lf 126450682921014) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 869299194305118368) (lf 5682227753418909384712) (lf 869299194305118368) (lf 869299194305118368)) (lf 7315742765) (lf 1116978477548142616)) (node (node (lf 18143619768329) (lf 1026930672914759752) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259970569) (lf 7305631306099873546252) (lf 57729259970569) (lf 57729259970569)) (lf 1693419988264484952) (lf 116558702215196)) (node (node (lf 11476967587) (lf 125351439925334) (lf 11476967587) (lf 11476967587)) (node (lf 121510599237829) (lf 7969786166841337839658) (lf 121510599237829) (lf 121510599237829)) (lf 3490073) (lf 136351925076026)) (node (node (lf 1581233) (lf 16844931094) (lf 1581233) (lf 1581233)) (lf 761945) (lf 3318163) (lf 837764094731173932))) (node (node (node (lf 42334217805837) (lf 136347495645238) (lf 42334217805837) (lf 42334217805837)) (node (lf 46734412128323) (lf 74773770190856) (lf 46734412128323) (lf 46734412128323)) (lf 1958119) (lf 94563771711512)) (node (node (lf 102265051635858) (lf 1144024264971337800) (lf 102265051635858) (lf 102265051635858)) (node (lf 972888033719779464) (lf 7969759133148945661972) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007725) (lf 837755298638151708)) (node (node (lf 1026915284114751620) (lf 1117018059967381604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973401625) (lf 118759604551754) (lf 5973401625) (lf 5973401625)) (lf 3211569) (lf 126457259802696)) (node (node (lf 65425170161703) (lf 137999447310368) (lf 65425170161703) (lf 65425170161703)) (lf 1876069) (lf 3309935) (lf 954857684640301100)))) (node (node (node (node (lf 1597573) (lf 9150611975841031946284) (lf 1597573) (lf 1597573)) (node (lf 12685107357) (lf 138000118399018) (lf 12685107357) (lf 12685107357)) (lf 131407143526567) (lf 3441021)) (node (node (lf 1812127763) (lf 1116994970223034426) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276696404100) (lf 101164197412872) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13651140118577370775602) (lf 116553870311448)) (node (node (lf 6936696433977169445004) (lf 136347495645260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 647239) (lf 972881979022753814) (lf 647239) (lf 647239)) (lf 3187075) (lf 11543347244)) (node (node (lf 11068532857727317475340) (lf 1130484879725854732) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 6107586635) (lf 3375425) (lf 15301640278))) (node (node (node (lf 13221568645) (lf 109956263641142) (lf 13221568645) (lf 13221568645)) (node (lf 139650863194298) (lf 1130517868430622782) (lf 139650863194298) (lf 139650863194298)) (lf 13282196222757368004680) (lf 1117002666804314119)) (node (node (lf 85771907383428) (lf 954868680159297600) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729259987013) (lf 828743704692031500) (lf 57729259987013) (lf 57729259987013)) (lf 8121147495) (lf 139646433148952)) (node (node (lf 4362346525) (lf 116555346821204) (lf 4362346525) (lf 4362346525)) (node (lf 1744981) (lf 972878685319921696) (lf 1744981) (lf 1744981)) (lf 3326221) (lf 15301640246)) (node (node (lf 1958065) (lf 1130507970007253012) (lf 1958065) (lf 1958065)) (lf 14832795804) (lf 3244369) (lf 139653412798566))) (node (node (node (lf 1122436) (lf 116554004594742) (lf 1122436) (lf 1122436)) (node (lf 4765294659) (lf 5682263782215928414216) (lf 4765294659) (lf 4765294659)) (lf 1941733) (lf 622616)) (node (node (lf 48930482233365) (lf 954873078205808712) (lf 48930482233365) (lf 48930482233365)) (node (lf 114912455614661) (lf 720657306387398676) (lf 114912455614661) (lf 114912455614661)) (lf 136905775325369) (lf 126454307012636)) (node (node (lf 15235080355) (lf 1117019159478976598) (lf 15235080355) (lf 15235080355)) (node (lf 9003002018649834406036) (lf 7969849220534656024624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277089) (lf 116561118134336)) (node (node (lf 483379) (lf 1130493676758532122) (lf 483379) (lf 483379)) (lf 5973352481) (lf 3424613) (lf 7379562415175108132908))) (node (node (node (lf 10470137988) (lf 1144039658134208566) (lf 10470137988) (lf 10470137988)) (node (lf 55531042054213) (lf 7674539163777948139528) (lf 55531042054213) (lf 55531042054213)) (lf 15906513073) (lf 94565113888792)) (node (node (lf 12483518610) (lf 1035937872572366920) (lf 12483518610) (lf 12483518610)) (node (lf 58829979607107) (lf 891813891221798932) (lf 58829979607107) (lf 58829979607107)) (lf 2056413) (lf 900805692481929244)) (node (node (lf 1324114369164140550) (lf 137997836271624) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5973385289) (lf 7969885260326791331908) (lf 5973385289) (lf 5973385289)) (lf 3391797) (lf 14227767372)) (node (node (lf 1573049) (lf 1130500274499485732) (lf 1573049) (lf 1573049)) (lf 13134568226422340206628) (lf 3391859) (lf 1116987273641558060))))) (node (node (node (node (node (lf 155653) (lf 9150539918246993887276) (lf 155653) (lf 155653)) (node (lf 16644571321) (lf 1130496976098770982) (lf 16644571321) (lf 16644571321)) (lf 1099004218327990436) (lf 3408249)) (node (node (lf 1140957193) (lf 1144050653250650166) (lf 1140957193) (lf 1140957193)) (node (lf 117111478853827) (lf 7969714090555602108424) (lf 117111478853827) (lf 117111478853827)) (lf 15839396016) (lf 126450682740760)) (node (node (lf 51129237069837) (lf 1026937269984591948) (lf 51129237069837) (lf 51129237069837)) (node (lf 42336231399437) (lf 936836688792256534) (lf 42336231399437) (lf 42336231399437)) (lf 1126034063100707004) (lf 1144000075715411996)) (node (node (lf 10994736873683535806474) (lf 1130500272620437512) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8120901705) (lf 972885278631592004) (lf 8120901705) (lf 8120901705)) (lf 3359031) (lf 868428))) (node (node (node (lf 1089541) (lf 102260621656118) (lf 1089541) (lf 1089541)) (node (lf 35738356244535) (lf 1130507971886301232) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 14161240211) (lf 1144016568389943354) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 7674737322161552801800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023635) (lf 136347495530520)) (node (node (lf 2214846487) (lf 1144040757645852748) (lf 2214846487) (lf 2214846487)) (node (lf 12396576851988690042896) (lf 7305631313796454940698) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260675) (lf 126455380754476)) (node (node (lf 97318390243469) (lf 1130496974353940492) (lf 97318390243469) (lf 97318390243469)) (lf 761947) (lf 3178821) (lf 15301640282))) (node (node (node (lf 13221666949) (lf 1035937872303685686) (lf 13221666949) (lf 13221666949)) (node (lf 175926222913568) (lf 1130534361642156102) (lf 175926222913568) (lf 175926222913568)) (lf 58830516477995) (lf 136347495645191)) (node (node (lf 47832447000599) (lf 105560230543424) (lf 47832447000599) (lf 47832447000599)) (node (lf 57730333745223) (lf 7674512144379207122956) (lf 57730333745223) (lf 57730333745223)) (lf 7986798679) (lf 1035953265466703896)) (node (node (lf 1573025) (lf 1144030862041235540) (lf 1573025) (lf 1573025)) (node (lf 51132995510293) (lf 936836690403262496) (lf 51132995510293) (lf 51132995510293)) (lf 3293455) (lf 105565599039546)) (node (node (lf 1958055) (lf 137999446966294) (lf 1958055) (lf 1958055)) (lf 1040471) (lf 3473749) (lf 94563100704812))) (node (node (node (lf 106507) (lf 1144030862041055286) (lf 106507) (lf 106507)) (node (lf 13356277955) (lf 7969660047360073564168) (lf 13356277955) (lf 13356277955)) (lf 61030076833871) (lf 15435874328)) (node (node (lf 1269787) (lf 1026930672914841672) (lf 1269787) (lf 1269787)) (node (lf 119310502125705) (lf 7305604288900155785236) (lf 119310502125705) (lf 119310502125705)) (lf 2056315) (lf 9371720694350722990108)) (node (node (lf 10773348923200854310916) (lf 1144039658134208602) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5839052823) (lf 107764488159300) (lf 5839052823) (lf 5839052823)) (lf 3309863) (lf 136352327729216)) (node (node (lf 20669939748) (lf 137999044657178) (lf 20669939748) (lf 20669939748)) (lf 7181492323) (lf 3342697) (lf 864785693569187884)))) (node (node (node (node (lf 548875) (lf 1116987273641639980) (lf 548875) (lf 548875)) (node (lf 11585104751532957909034) (lf 137999849963558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 57731273482279) (lf 3506553)) (node (node (lf 3288473609) (lf 102260621803578) (lf 3288473609) (lf 3288473609)) (node (lf 117111478853765) (lf 7969786148149640167432) (lf 117111478853765) (lf 117111478853765)) (lf 974899) (lf 105559156588568)) (node (node (lf 88521223397517) (lf 6040502348) (lf 88521223397517) (lf 88521223397517)) (node (lf 100344827939107644646129676) (lf 972867685371379734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735103) (lf 85769021243420)) (node (node (lf 102266125508770) (lf 1130512367248523272) (lf 102266125508770) (lf 102266125508770)) (lf 136903762026697) (lf 3359035) (lf 14227816532))) (node (node (node (lf 4630585349) (lf 1116994970222805046) (lf 4630585349) (lf 4630585349)) (node (lf 69823216705591) (lf 138001461477438) (lf 69823216705591) (lf 69823216705591)) (lf 9076870067985174806694) (lf 704523)) (node (node (lf 1946361877) (lf 1144016568390074426) (lf 1946361877) (lf 1946361877)) (node (lf 126457260597442) (lf 936823496263729160) (lf 126457260597442) (lf 126457260597442)) (lf 1859763) (lf 1117009263874179096)) (node (node (lf 253979) (lf 116554273046612) (lf 253979) (lf 253979)) (node (lf 6107603027) (lf 7674728324857902694426) (lf 6107603027) (lf 6107603027)) (lf 3547567) (lf 12482723894)) (node (node (lf 8707655931444491223180) (lf 1130534357749841932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761941) (lf 3293511) (lf 17046683738))) (node (node (node (lf 319495) (lf 116553870311478) (lf 319495) (lf 319495)) (node (lf 106115557171361) (lf 118755511042136) (lf 106115557171361) (lf 106115557171361)) (lf 1941613) (lf 85765531074584)) (node (node (lf 18143619768341) (lf 954873077803089992) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120437257) (lf 972854491231731724) (lf 44535120437257) (lf 44535120437257)) (lf 16712130791) (lf 105563585773596)) (node (node (lf 2885984291) (lf 7114276950) (lf 2885984291) (lf 2885984291)) (node (lf 12544200348022960848916) (lf 855785095410728998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3277079) (lf 125356808634426)) (node (node (lf 167129056116752) (lf 16845832214) (lf 167129056116752) (lf 167129056116752)) (lf 8523571287) (lf 3490139) (lf 1116987273641377836))) (node (node (node (lf 1155085) (lf 136347495612470) (lf 1155085) (lf 1155085)) (node (lf 15235342531) (lf 891787497707847688) (lf 15235342531) (lf 15235342531)) (lf 1648386740300070990) (lf 837764092583575576)) (node (node (lf 85232590957989897477251082) (lf 1026930672914874440) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 119311039013001) (lf 7969714097152671875092) (lf 119311039013001) (lf 119311039013001)) (lf 1007675) (lf 954848888547098652)) (node (node (lf 125355869642914) (lf 136347495776346) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526426882133) (lf 972886383511928902) (lf 66526426882133) (lf 66526426882133)) (lf 3457325) (lf 13422477384)) (node (node (lf 34638307680295) (lf 1130500274231050272) (lf 34638307680295) (lf 34638307680295)) (lf 15504007363) (lf 3162479) (lf 8486403088396713525292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641672748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9224218816401005428890) (lf 1130507971483648042) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 57731273252903) (lf 3375485)) (node (node (lf 1204243) (lf 954865381624414266) (lf 1204243) (lf 1204243)) (node (lf 954873085387358340) (lf 101164197167112) (lf 954873085387358340) (lf 954873085387358340)) (lf 811091) (lf 109957203165208)) (node (node (lf 103914654638221) (lf 139646433149004) (lf 103914654638221) (lf 103914654638221)) (node (lf 5302214727) (lf 107764488110102) (lf 5302214727) (lf 5302214727)) (lf 140204511772862) (lf 102266124582956)) (node (node (lf 59926672416811) (lf 137997836943368) (lf 59926672416811) (lf 59926672416811)) (lf 16644776136) (lf 3244351) (lf 136353669906516))) (node (node (node (lf 9463472261) (lf 105559156588598) (lf 9463472261) (lf 9463472261)) (node (lf 140200686117051) (lf 1130511271360757822) (lf 140200686117051) (lf 140200686117051)) (lf 66527500738633) (lf 109955995058187)) (node (node (lf 83418980732527781374738436) (lf 8412616123096857378880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (lf 2007269) (lf 126450683002904)) (node (node (lf 1318945) (lf 1144030862041071700) (lf 1318945) (lf 1318945)) (node (lf 14295916739) (lf 882806692772347936) (lf 14295916739) (lf 14295916739)) (lf 3293449) (lf 14227767350)) (node (node (lf 1450155) (lf 1130494775867523092) (lf 1450155) (lf 1450155)) (lf 6241820701) (lf 3375437) (lf 139653278580836))) (node (node (node (lf 79791760533807327459983364) (lf 7114162230) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 869299194305052832) (lf 5903588682303826657288) (lf 869299194305052832) (lf 869299194305052832)) (lf 7315693645) (lf 442392)) (node (node (lf 48930482233367) (lf 1035937872303718472) (lf 48930482233367) (lf 48930482233367)) (node (lf 57729796874249) (lf 828752500785184780) (lf 57729796874249) (lf 57729796874249)) (lf 206716307161192) (lf 10469687324)) (node (node (lf 12013838499) (lf 1117018059967332438) (lf 12013838499) (lf 12013838499)) (node (lf 121510599237781) (lf 972878685991010346) (lf 121510599237781) (lf 121510599237781)) (lf 3195163) (lf 139650460008506)) (node (node (lf 12953460909) (lf 138003205521430) (lf 12953460909) (lf 12953460909)) (lf 761889) (lf 3490145) (lf 837764095804915756))) (node (node (node (lf 80999653353768227677749252) (lf 139646433181750) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 46734412161093) (lf 5903651732698609958920) (lf 46734412161093) (lf 46734412161093)) (lf 2089199) (lf 94564040146968)) (node (node (lf 10470252690) (lf 8486529204579442917448) (lf 10470252690) (lf 10470252690)) (node (lf 58829174317131) (lf 7969786154746709934100) (lf 58829174317131) (lf 58829174317131)) (lf 1007709) (lf 864776896402423836)) (node (node (lf 125355869642884) (lf 1144039658134257764) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526426882121) (lf 114361558171728) (lf 66526426882121) (lf 66526426882121)) (lf 3244337) (lf 13422641224)) (node (node (lf 65425170161687) (lf 1130534359092019232) (lf 65425170161687) (lf 65425170161687)) (lf 59930430971973) (lf 3342703) (lf 94564040409132)))) (node (node (node (node (lf 1335443) (lf 1116987273641803820) (lf 1335443) (lf 1335443)) (node (lf 12953559213) (lf 1130517867088445482) (lf 12953559213) (lf 12953559213)) (lf 127008828350631) (lf 3473789)) (node (node (lf 3422773267) (lf 1026922976333479994) (lf 3422773267) (lf 3422773267)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 5771984920)) (node (node (lf 8117288054694580748428) (lf 139646433181772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7449731143) (lf 936856480001851414) (lf 7449731143) (lf 7449731143)) (lf 3195139) (lf 116559775957036)) (node (node (lf 11068532859376786243596) (lf 1130488178260787212) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 6107586587) (lf 3408193) (lf 15435874390))) (node (node (node (lf 10000375941) (lf 954873077803057206) (lf 10000375941) (lf 10000375941)) (node (lf 1581121) (lf 138001460822078) (lf 1581121) (lf 1581121)) (lf 61030211084331) (lf 1117002666804314123)) (node (node (lf 116558702747794) (lf 105559156768832) (lf 116558702747794) (lf 116558702747794)) (node (lf 40136939708425) (lf 7010429357724455305228) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 125351037190168)) (node (node (lf 4362346521) (lf 1117009263874228308) (lf 4362346521) (lf 4362346521)) (node (lf 46734814781461) (lf 101165808025632) (lf 46734814781461) (lf 46734814781461)) (lf 3162383) (lf 15435874358)) (node (node (lf 1400999) (lf 1130512368053829652) (lf 1400999) (lf 1400999)) (lf 745559) (lf 3342673) (lf 16643981418))) (node (node (node (lf 13422895236) (lf 116554273030198) (lf 13422895236) (lf 13422895236)) (node (lf 5033730115) (lf 5903624711100845686792) (lf 5033730115) (lf 5033730115)) (lf 1941677) (lf 14227767320)) (node (node (lf 48929945329673) (lf 954873079279550536) (lf 48929945329673) (lf 48929945329673)) (node (lf 119310502125765) (lf 101165002047508) (lf 119310502125765) (lf 119310502125765)) (lf 136905708437720) (lf 10469851164)) (node (node (lf 8338730055520019054755) (lf 136347495776342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9002984002601856041108) (lf 882809992917844030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309861) (lf 12885606464)) (node (node (lf 3959873587) (lf 1130494776270176282) (lf 3959873587) (lf 3959873587)) (lf 1585317652275527712) (lf 3457381) (lf 864785691555921964))) (node (node (node (lf 11543879812) (lf 1117019159478976566) (lf 11543879812) (lf 11543879812)) (node (lf 55531042086981) (lf 693629116385280008) (lf 55531042086981) (lf 55531042086981)) (lf 15973843152) (lf 5100716056)) (node (node (lf 1286173) (lf 1117002666804592712) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 936849887495585812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056381) (lf 954848888547278876)) (node (node (lf 15436406946) (lf 1130488177992351752) (lf 15436406946) (lf 15436406946)) (node (lf 8120901717) (lf 891820485338775620) (lf 8120901717) (lf 8120901717)) (lf 3424565) (lf 704588)) (node (node (lf 16644571321) (lf 101166076616740) (lf 16644571321) (lf 16644571321)) (lf 13134568224772871192612) (lf 3424627) (lf 1144008871808434220))))) (node (node (node (node (node (lf 286725) (lf 94564040491052) (lf 286725) (lf 286725)) (node (lf 1531963) (lf 1130500274633703462) (lf 1531963) (lf 1531963)) (lf 9003074083391570215076) (lf 3424633)) (node (node (lf 3288473613) (lf 864793389076840506) (lf 3288473613) (lf 3288473613)) (node (lf 125907571876035) (lf 720650714149552136) (lf 125907571876035) (lf 125907571876035)) (lf 1007735) (lf 7113981976)) (node (node (lf 18143888187405) (lf 116555346772044) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 972865486348091414) (lf 44535388872717) (lf 44535388872717)) (lf 2089087) (lf 85767947468828)) (node (node (lf 10994736881380117200906) (lf 138001058430984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973286937) (lf 936857581124190278) (lf 5973286937) (lf 5973286937)) (lf 3408183) (lf 16643981388))) (node (node (node (lf 872488965) (lf 1026922976333217846) (lf 872488965) (lf 872488965)) (node (lf 69823350956091) (lf 138000521052208) (lf 69823350956091) (lf 69823350956091)) (lf 1071983720075411622) (lf 3408255)) (node (node (lf 945853788618653843) (lf 1026922976736215098) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 98531217821732469624815622) (lf 891787499989942280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023603) (lf 116554004594712)) (node (node (lf 270367) (lf 136347495776332) (lf 270367) (lf 270367)) (node (lf 1712328) (lf 7969786158045244817434) (lf 1712328) (lf 1712328)) (lf 3285391) (lf 11543593004)) (node (node (lf 130303739076749) (lf 1130500272888872972) (lf 130303739076749) (lf 130303739076749)) (lf 6241869909) (lf 3195205) (lf 15435874394))) (node (node (node (lf 13221798021) (lf 109958276907062) (lf 13221798021) (lf 13221798021)) (node (lf 106115691421873) (lf 138002668585034) (lf 106115691421873) (lf 106115691421873)) (lf 109412288176133265261609034) (lf 136347495645195)) (node (node (lf 84022336846697872777953286) (lf 1144019866924826688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933166964745) (lf 7969660049559096819724) (lf 48933166964745) (lf 48933166964745)) (lf 7986798647) (lf 125351439925272)) (node (node (lf 12886220956) (lf 9372062998708729348180) (lf 12886220956) (lf 12886220956)) (node (lf 12544200349672429731908) (lf 972878685588357156) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3277077) (lf 109963645616186)) (node (node (lf 1958079) (lf 137999849668630) (lf 1958079) (lf 1958079)) (lf 712735) (lf 3490133) (lf 954857684640120876))) (node (node (node (lf 221195) (lf 6040502326) (lf 221195) (lf 221195)) (node (lf 14161584323) (lf 666607518621007880) (lf 14161584323) (lf 14161584323)) (lf 69826438324303) (lf 868376)) (node (node (lf 50031738724379) (lf 109958277021768) (lf 50031738724379) (lf 50031738724379)) (node (lf 119311039013061) (lf 828750302298767380) (lf 119311039013061) (lf 119311039013061)) (lf 1040507) (lf 864776894657511452)) (node (node (lf 125905692565667) (lf 126450951569498) (lf 125905692565667) (lf 125905692565667)) (node (lf 1777753) (lf 972885284000301124) (lf 1777753) (lf 1777753)) (lf 3326247) (lf 139650862661696)) (node (node (lf 20669939732) (lf 137999044902938) (lf 20669939732) (lf 20669939732)) (lf 15504023779) (lf 3359083) (lf 900814488574951468)))) (node (node (node (node (lf 286739) (lf 1144008871808516140) (lf 286739) (lf 286739)) (node (lf 11585104749883086422042) (lf 1130534359494672422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 61029942616135) (lf 3539321)) (node (node (lf 5435957257) (lf 1026922976333365306) (lf 5435957257) (lf 5435957257)) (node (lf 125907571875973) (lf 855785093397463048) (lf 125907571875973) (lf 125907571875973)) (lf 1007715) (lf 1026926274868150296)) (node (node (lf 86322065875085) (lf 125351037157452) (lf 86322065875085) (lf 86322065875085)) (node (lf 100344827939109294114897932) (lf 972870983906312214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 14093884496544902529086) (lf 1035913683316555804)) (node (node (lf 1417261) (lf 137997836697608) (lf 1417261) (lf 1417261)) (lf 136354006204616) (lf 3391803) (lf 125358553464916))) (node (node (node (lf 1409392645) (lf 1144016568389681206) (lf 1409392645) (lf 1409392645)) (node (lf 11732417495893935570974) (lf 16845832266) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 66527500755045) (lf 737291)) (node (node (lf 5704458261) (lf 9372062984415078187066) (lf 5704458261) (lf 5704458261)) (node (lf 126457260597442) (lf 666609712141336588) (lf 126457260597442) (lf 126457260597442)) (lf 1728691) (lf 1144030862041055256)) (node (node (lf 4228112407) (lf 1026937269984608340) (lf 4228112407) (lf 4228112407)) (node (lf 5704933443) (lf 882790196339834906) (lf 5704933443) (lf 5704933443)) (lf 3383707) (lf 12885426230)) (node (node (lf 8707709976289488486540) (lf 137998641578004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 761933) (lf 3342663) (lf 126459138850916))) (node (node (node (lf 581639) (lf 6040420406) (lf 581639) (lf 581639)) (node (lf 106115288670369) (lf 138004682096744) (lf 106115288670369) (lf 106115288670369)) (lf 7315742821) (lf 954848888546885656)) (node (node (lf 13745439023113) (lf 109956934762568) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745221) (lf 7305604284502109274124) (lf 57730333745221) (lf 57730333745221)) (lf 17114783975) (lf 109961632350236)) (node (node (lf 2886000675) (lf 136347495645270) (lf 2886000675) (lf 2886000675)) (node (lf 12544200349672429617172) (lf 972878685722574886) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3293463) (lf 126456320278586)) (node (node (lf 167130062790672) (lf 138001460477974) (lf 167130062790672) (lf 167130062790672)) (lf 8523571279) (lf 3244383) (lf 1144008871808253996))) (node (node (node (lf 42333143965709) (lf 139646433148982) (lf 42333143965709) (lf 42333143965709)) (node (lf 1613893) (lf 936823494652641288) (lf 1613893) (lf 1613893)) (lf 13503584176538450182222) (lf 900814488306286616)) (node (node (lf 85232590957989897410068490) (lf 109958277054536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 972891882211819716) (lf 720657311219318804) (lf 972891882211819716) (lf 972891882211819716)) (lf 2089211) (lf 85767678771228)) (node (node (lf 1026915284114751620) (lf 139646433312858) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973401673) (lf 108864000032838) (lf 5973401673) (lf 5973401673)) (lf 3522861) (lf 13422510152)) (node (node (lf 34638307680279) (lf 101165808181280) (lf 34638307680279) (lf 34638307680279)) (lf 15504007331) (lf 3244399) (lf 900814490588217388)))) (node (node (node (node (lf 1204357) (lf 1144008871808548908) (lf 1204357) (lf 1204357)) (node (lf 12953559227) (lf 1130511270018580522) (lf 12953559227) (lf 12953559227)) (lf 56631493189671) (lf 3391869)) (node (node (lf 1812111379) (lf 102260621885498) (lf 1812111379) (lf 1812111379)) (node (lf 1026930679425286276) (lf 936849886690279432) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 811059) (lf 1026930672914726936)) (node (node (lf 121506840682637) (lf 125351037190220) (lf 121506840682637) (lf 121506840682637)) (node (lf 647243) (lf 114361557975062) (lf 647243) (lf 647243)) (lf 140204511707326) (lf 105564659515436)) (node (node (lf 24741897609229) (lf 1130534357481406472) (lf 24741897609229) (lf 24741897609229)) (lf 6241869899) (lf 3277119) (lf 139652204838996))) (node (node (node (lf 10000343173) (lf 105560230330422) (lf 10000343173) (lf 10000343173)) (node (lf 17114341567) (lf 1130512370872401982) (lf 17114341567) (lf 17114341567)) (lf 13282196222757368004680) (lf 5100716039)) (node (node (lf 117108525670547) (lf 105559156686912) (lf 117108525670547) (lf 117108525670547)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (lf 2007253) (lf 7114244120)) (node (node (lf 35736342732825) (lf 1026937269984641108) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295916691) (lf 891813892027105312) (lf 14295916691) (lf 14295916691)) (lf 3195149) (lf 704566)) (node (node (lf 1450151) (lf 1130496974890811412) (lf 1450151) (lf 1450151)) (lf 6241755165) (lf 3457357) (lf 15435907174))) (node (node (node (lf 9740205138888510980100) (lf 136347495530550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 869298094524989600) (lf 7969624018563054534664) (lf 869298094524989600) (lf 869298094524989600)) (lf 7315693613) (lf 12885426200)) (node (node (lf 48929945346057) (lf 109958276939848) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745161) (lf 855785093665898508) (lf 57730333745161) (lf 57730333745161)) (lf 206716307161176) (lf 10469720092)) (node (node (lf 15235063971) (lf 1144039658134208598) (lf 15235063971) (lf 15235063971)) (node (lf 119311307415701) (lf 855785096081817648) (lf 119311307415701) (lf 119311307415701)) (lf 3244315) (lf 109964048269376)) (node (node (lf 1466419) (lf 138004682096662) (lf 1466419) (lf 1466419)) (lf 729169) (lf 3514795) (lf 9150422824656682041388))) (node (node (node (lf 81000833945388945089052676) (lf 1035953265466703926) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55530505183301) (lf 828747002958528520) (lf 55530505183301) (lf 55530505183301)) (lf 17114718439) (lf 1026915279751708696)) (node (node (lf 12483526811) (lf 1026930673317609544) (lf 12483526811) (lf 12483526811)) (node (lf 58829979623499) (lf 855785094202769428) (lf 58829979623499) (lf 58829979623499)) (lf 208915397443676) (lf 8412580074508629049372)) (node (node (lf 1324087979878400006) (lf 1130480481410842632) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48934106505241) (lf 118759604682840) (lf 48934106505241) (lf 48934106505241)) (lf 3260721) (lf 136352864600136)) (node (node (lf 11437512784544503578662) (lf 1130494776941264932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 57731139018789) (lf 3482023) (lf 1026915279751970860)))) (node (node (node (node (lf 1597587) (lf 1144008871808679980) (lf 1597587) (lf 1597587)) (node (lf 12953559197) (lf 1130522265135022122) (lf 12953559197) (lf 12953559197)) (lf 135805726941351) (lf 3506557)) (node (node (lf 5570256915) (lf 1035930175722438714) (lf 5570256915) (lf 5570256915)) (node (lf 56630687899719) (lf 882780298721918984) (lf 56630687899719) (lf 56630687899719)) (lf 2007267) (lf 6040420376)) (node (node (lf 8117414157133615939724) (lf 125351439925324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 909391) (lf 972885277557686294) (lf 909391) (lf 909391)) (lf 3219847) (lf 11543429164)) (node (node (lf 97318390292645) (lf 1130491476795719692) (lf 97318390292645) (lf 97318390292645)) (lf 6107521051) (lf 3440961) (lf 868438))) (node (node (node (lf 11074117765) (lf 109956934729782) (lf 11074117765) (lf 11074117765)) (node (lf 35738356162593) (lf 1130534361105285182) (lf 35738356162593) (lf 35738356162593)) (lf 59930564976683) (lf 1117009263874179079)) (node (node (lf 116558232961156) (lf 1026926274868330560) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933703852103) (lf 7231790286609372577804) (lf 48933703852103) (lf 48933703852103)) (lf 8121147447) (lf 126450683035672)) (node (node (lf 87045020344130017658339344) (lf 1144030862041104468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 51133264076869) (lf 7674728328156437577760) (lf 51133264076869) (lf 51133264076869)) (lf 3211535) (lf 868406)) (node (node (lf 1564843) (lf 137998642003988) (lf 1564843) (lf 1564843)) (lf 1040475) (lf 3375445) (lf 17046683754))) (node (node (node (lf 13422895236) (lf 1035944469373550646) (lf 13422895236) (lf 13422895236)) (node (lf 5033746499) (lf 828743704423596040) (lf 5033746499) (lf 5033746499)) (lf 15906676909) (lf 704536)) (node (node (lf 48930482233353) (lf 9150539933640156676168) (lf 48930482233353) (lf 48930482233353)) (node (lf 110514274869385) (lf 936830091722407956) (lf 110514274869385) (lf 110514274869385)) (lf 136905708437688) (lf 136349911810076)) (node (node (lf 1351717) (lf 139646433312854) (lf 1351717) (lf 1351717)) (node (lf 9003002017000365523092) (lf 891817192172601406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407) (lf 125357211287616)) (node (node (lf 12550824099) (lf 1130496975293464602) (lf 12550824099) (lf 12550824099)) (lf 1859683) (lf 3539301) (lf 864785692227010604))) (node (node (node (lf 11544002701) (lf 1144040757645852726) (lf 11544002701) (lf 11544002701)) (node (lf 46734412128261) (lf 828750301493461000) (lf 46734412128261) (lf 46734412128261)) (lf 15973843120) (lf 5771804696)) (node (node (lf 18143888236565) (lf 9372062992111659581512) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291233317385855918090) (lf 972862187813158934) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1941725) (lf 85767678951452)) (node (node (lf 1400875) (lf 1130491476527284232) (lf 1400875) (lf 1400875)) (node (lf 5973385241) (lf 936856480001900612) (lf 5973385241) (lf 5973385241)) (lf 3473717) (lf 737356)) (node (node (lf 16644571321) (lf 1130507971080994852) (lf 16644571321) (lf 16644571321)) (lf 125909316706469) (lf 3506547) (lf 954857684774584364))))))
set_option maxRecDepth 524288 in
private def p18092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x114c1f281f298eb13e42424c738372289a637cc6f073e071c51c4c7188162fba637c20918db0e7c0e08a1a98d715042998056912f22941e2889698d30d944eb4c6793ae28fc04d820901dd319627784f118c7082428688a497c327d451f8be10412063c077800f030531861cf89d298bf0ad41554c5d94360c645114c5b873e28e262cc39f1435315e1ab839098ab033c0644bb1985a2ec44f4430188860c0217dc2090022004c07782fb030d301e1648049180d07d60c887d883df07d40f78522832b06542914bf197e2291418a8a4a98a714f40414c51862e2792627c3171471109621282b083e707cc0f6852297df2fbc0bc45fb8c3217ec24d4c4d844e1cb2624c4ef09e2312411282291149231e27784f1106a231c116888698970f143d64bfb83aa0952117c209045d2fce29985748acb0f14361410f804e00a44d1810f1369153e11f81ce8a9301242a785d30aca05dc00780070a91153e02485350a9e2fea5e5c31f179505ee5f9817a989313bc2788875044e2092623c3170105311651281f11395310e0a981ae988306d450245af8b3216ba5eacbd5184d30fe1278204987b06ec23e4c3b942208245124c3989a2080229cc5330a7116f60348182836313f427c81b3036a06c22c7c6190b1d14ee2de85990a7530de13282aa986b06e44f04c338c0e167a618c4d5024713dc30286190c2d03e600b8035024603e24e2cc31138a037c4bd4c3181ae03544bf452b8a56171a617c4b909a9181e3048606974b12e45d24c2d8f5213bc1e6c7bf079a1e7a2e0c6190b8130ae0ed81e6914f10bc4534c2997d208a40e74c2783b60792612ca39063228fa5cec4f1031a00745ce4c2385a600b402b410f89e2028408780f885f312a425081c7027e070c17c4bb193be110c4f249d98072016a4d9cbb112f926c618b8a0c933726cc4d8899b01fe26724d8c107020226c24d9c9b313b2040c4cf49f393e604944e94c1b93d604944e449f98392304a4d0c9f91342269228dc04d010614f428d857109e213bc60d4c218c02158a60fc0cf018d3076046808712ed0be621282f893f306640c989f88a6718042994c11809a304260dc23b047a073a065c04b01062fd4065458d8c4a163260cc091011a25fa60bc1e5182b2f5426a4c1389f211fa4d0c1911341017601b805c982300a40294be5941a10645214ba397ca0732291c49b09ee2e8c2fc4079807e01e228fc18f00d6013429f85410a3e148c2aa85b30ac605e4007801301d60bf407e807300fe26925f9cbf30ac5303e0268c00981b28344c78c01011a2eda605c4fd09f600d401b812097e30c6418e8a428a53157c2b2851b0a5214c42d68bf0981315040414c07810614f42a0851b0a4614c42d58bf197e2015a602c6010b55300e2b285d30b5930060a7817897ff05d44f64bfd8632289a5fdc053000a031a5fcc075039614dc2b9c6130ae52fde01b805a97eb152c5f9c6010a812fc600482a497c7277c09489c897bf04445ef462b806a01f22d4c05301062f8c29842f989de1c9c39584630e4904fe09f8a2b09e213bc315823a827f04fc17c84fd09f207240df81aa827f16a409f80fd17db00fc03d4beb97da157a0bac10d01ed04fe0ba813f17d6265a09fc5a905f2069451584f109de08ec11e813e97d716a401f805a8b530be40dc857789fa13e40df81ae8ab718442d442f985f228ca07bc4f101ed149e0dc825685f30be40df8a2309e213bc0dc8a2b0322064c50189ad007e01e407e823b047a092c4fa8bf1027f04fc06989d6827f02445f5813f0ab6149c2bb81ce97e3016c4cb4549818e014c2a48bed8c2214c2315c24914650be627884ef05f208ea314c03500b50be6519823d0e4e18a4315872117da092c12489f5145602445f382f914952fbe2b280830a5215125f6cbeb02eb27d45f68a3282db05b400c817497db13c4277824b04752fae09289d697d3053c0bb4be783962f96041857117c7184429e4be181fa03fc08089c1135a2f7e01e807897970c5c5254623804205aa174c03b05d114be260850f0c4614bc30ac61509ed2e7627880fa8b1712e45ce451388e2144a296c52d0b15056e5e5858c82b305640ad84b089bb12cc1c684dc97bb171c26b852b8a5618325edc4b70a092f6625d843309a52f1e5e3858c97af079c5eac6050af718642bd4bd38c0a135a5e8c15700452f3e09e82428b37166c2c2c6250b092f363118bcb8c4a15e25d9c1e70afb13dc5d9857c979303140fc45fd8bfa126a2e1c6090b85154e29585528b7f16fc2e5c6250b952f1e3128602978b12cc26e45598ab22f0e304857c9783087c2824bbf896a100427f835883ef130c11481f686d70dac5dec32b068d2eee0aa81530429084e10981bf04292ee611a82128003001c0008179176f07342af86110ae108562788214976b13dc2ed8bb38c12186a0abc15502ae12c2175c2eb00b9138e25984e297630e7c4c74baf85b62eb613282ac97570b8c15642e985d201725d4c4f70482185c30c859c974f12fc5d2c38909ad2e8e3128614974313541fd86050bb318642ec456d89ee15b42fb861c973f13ac1d482f707412e7626a850f1737180c5ccc6250c452e5e05280f4972b12ac2528b93885207142114b91897e135a19ac335066e008a5c7c4d7171b12340f2436f89da0774112820c85b30dbc191829f05b1) (ReplayFast.packedGroup 6 0x1244eb89c1032a283a130c12f13ae274c105c443139106560f88c1e830f27d40ba89ac820b288c20c8a0481d713bc5118a05139214340f8887e81370d9462a40118ab614c2002c187000a0234008809b0abe071c105813e813706e4008c09b030e004407581ef032a28e2076ca0b03de12a4250842d146e10644b340eb89e2061c082809b830e0014046801109de026c51282a11455026e22080110732061c03cc4ef054100460088479000a0234278818700f204145124011800a023c046818709e228a451d8105082500160c38011000a026c130813f038603ac0df80ed18b909860e3809a830b08fc443409b800a313c04d820909e2061c3a5412d83261f4a077cc49118d026e002809b179503ae5fe8a2a813700140e08317143501e60e08a10800b061c04d800500f204fc0e180eb01db012402884ef09e21d2c3d687a908c606042218c0c81d7001403c81c3027e026c0c3806701ca012427781bf140a1eb43d4846314362f8c041851f174501e60e3800580f2071400280798022304a007c149031a063c5d14005825a019c0248005030a020c29e86110a6203ac0078a371416053c1ce8baf146a308c51e400f80ce0124041853f0c2615ac2aa809b030e13bc2788209114a03bc076800f01fa060c0c78193032201e412cc0490106150430085630a7a18442b88c2881d703ac09680670092020c29e86110ae2026c0c38a3b1892073a0c2c185038228520c2c12d0136019c02480830a7a18442b881c1039e153c11e814513d50016002809b030e019c02480830a7e184c2aa856b030a282c10480ef01da003c07e8183031e064c0c88079934601e44fb41858a8218042b1853d0c2215c40248c01082a073c6248a3c800b026c0e08a15025600141648a20813700440c3809b030a28ac513820b837e28440cac4430f5106160e3809b8022304c0088a2502560704508806700920044041853f0c2615540bf8187187603bc04d89ca800b019c02480830a8218042b1853f0c26155429e86110ae214c40c38a05142a015c002800701de05dc11281ce82f70d944e5410584121d2a075c32118ea00460db8010813f13bc2788896813b05ec04140118372065404e8a3b002211e46124011832a027451d8a0b030e019c02484e509de13c4096847903de020c29f86130aaa15ac2d98a39036a28540a78443060222844b7818505fe004413082630416142422c80eb076e148a04ec09d03762f2a04ec18709de13c40dd809d141e14344528209188102760958067009206540dd80830a8617c42e8818709de13c404e809f18c604ac0dd81870952128428685ab036a287408282b5084904160c384a109de23cc1708a1f178a0dc44b8409f8256019c02480830a7e184c2d9856b0aaa061c1cc8a4b0412053c17d82fd01da060c03980fd031e01fc4d6409d830e12a425084ef085a293c12c853f0c2615ac2aa812b030e019c27284ef09e20e64104814f1142229407680ef0306227c2858be1012e027c04e818f08a6105c29189c1020a2f7c4d64259883215a20cac18700ce01240ca8313054628dc0968a39037607bc041853d0a7e184430985310b66291c12c8c5f14810a8e0ca81870376293c033812b0092020c0c384ef09e20a8c1818209114a14340958067030e14fc309855518cd0c0e0c38a3f07310a8e29f86130aaa04ac0c3806709de13c45fa83030412229407680fd0a1a15141518a32860714fc30985b3030e019c27783990a1a23cc1eb81b51436287c17e82dd0606285a5fac53d0c2214c45204a4f89de13c4522850d114a08240da8a1894930124041853d0c2214c402b800717dd291e1808440948301240048056947f13bc2868323123916ae28683d08547093c0a042a18a1a1eb20cac18700ce012425484a109de0a7418882c3037610b40ca8a0b03de04b420c808312d6150430085ab078a0a8a0cac1bb05860c4403380490256020c2a086010b560a8c2a086010b5614fc30985b309420a74254842d0622061c03382a1032a28fc5f284190602310251fc5410c0216ac188818709420a74254842d054206542cbca0f082a293a150c4ef04be0a8452585698a1a25aa2a2c3d913e90a8e14e82a30552097c5f28a4a888306d450a40c981062fd40644413836a28721cec04918e10e660da8a228463132429141ef827e28fa0c3c39f030e2f2c096806703de28e40e181b90abe104a0f7c39f0a8a286c0c38a4b07320e745e5812d00ce012427284ef09e2082428688ad087a11042b481b7144e023404185430be2165c11881ef18c115a60c3839f149614342a28a1b041204b4506814f0ad207c46304569809208c42ca86010ac605da2a2c1871796019c0968049073e06d4513808d037a283452581bf147214342a284111491151604185450ba617cc236455f811a31ca209ca0d0a36289a0cac04905860a920c3c1c718b6061c1cc839d073e04b46378067032910360468085134d06560e081c5037601242728a1b144e2834046814f08e6292418d8a43175e290401682d300ae14c4308855f0ad230040bb8183082610340f681948637023418d8415180d061e0e3839f147207140dd8399073a0e7c0968c6f00ce061c63641f398d6020a0c3c04909ca291c5138a0d011e0c4c0a7808317de14f429f85410c22184c30085710ad6158c0e6818702ee)) (q (ReplayFast.packedGroup 6 0x13e427880cb13b206cc02a818c81db06640438be681d703b411e812b00ce00144cb89d9179603ac31489ac81d7280c043819901d503b600284f1130a27640768105803200d40d8818c81db001402d898481d7283c0268be6813f089c42c40838382003c0958067000a018c4c78a0d143601340a782090c52286c51384fd09de13e427881af1356064c04387d303061f642b586130a7e0f3c0414063801e0414031810f01d618a400289b30412027a075c209001e13f427c84f1035e04b407680ea825b001427889b3025a25da087c209000a13f427c84f1130a0e7c4ec81ab13f61f4c0cb862b134d018e002898300c6050a082c4fd001e0954082862909fa13ec27c81af023e043c104813f073e13c444387d3047e064c4cf413f89e227b44d38101073e1bca087ca11134a27ac080823f073e1bd2082c00509e2260c4c2897f136608240c240ed83260e7c3e940eb89fa13e40d784f1134e0e7c3e989d91341032e00284ef130225ec4cb89b303e2032a073c1b51305031e1cf80ee813713c441580c71049003e0da800e80ab006402d400f800a06ec5d880e700aa026c4c48a3903de110c51680eb000a262462d800f05c6017c01b80351816266c38640eb849e018c0a0409b89de13c4104809b141a274c52581f10a1a20ba04dc20909e2026c1cf88a10416110c0f88a0e81370824278839f1049015607381bb1762128400284a909e210b402a89891472282c51b81ef0832110c04d80ec80ab12840dd84a9085a039c5d884f10412015450689d314962f940f8882880ab039c0dd80551761039e0dd8bb1142a28144e48a2303e213bc62c80cb8a1a21d2063c2f71045026e45480e70e1e018e605805a80ab082427784f100aa110c28688ac80ab1284254842d148a0e7c278820918ca165c44f40298076018a007ca3b07b227c2002c00f037e13c402a80fb002e0074014800f185a026c09f80eb000a05d42bb82f902d6268204ac5f10a8d00160028c2d1836110c4f94005801e070c0078095000a06e417f4005811a003c0028c34812b003c0df80950052003c616804900a213bc278809b027e03ac18c846508ce286c3aa81811819026e0e3800e812b003c0df809500d201ac50d4095985a00a40078055037e071c075813f0092020c29e86110a620a84221851b1419015600781bf038e0412014c1b9001f003c51c800f185a00a450581bd142a110c0e281ee8053003c4e7813104c6003c00289cf13c613c407d80a11376033c17f8c110a62184429e806b0092311a007cc2d021e003c0de8261021e003c0de810509e203ec050801f04c60bfc04d8049012a290c4e989bf143600a4067806900aa2f2c0414055809214f4308853100a90256087800f037a041427880fb0142007c13182ff013601240358c47185a06f410580490a7a18442988095088628644db8029019e015662f8054812b14f4308853100922704014817a801f04cc131810f001e13c407d80a105fe0c4c0878263001e031c18b8b9d00d613c407d80a1012a0bfc02480830a8218042a58177019505ee067805282ef01ac0bd40cb8092272c4dc8195140d031e0638186801f00144f4810513c227944ee806b063204cc0468005009213c404185410c02158c4e181f1001e05da04dc10f04c630b406581bd020a0bfc130810509e203ec0508095053a2fc4616804904b201ac04185410c02152c105809b088631a462a89c08137012404d89b68417082c4eb42598092286c4e989bf00d2033c1b280c881d7289c50884431455032e099810f04c6096417f84f101f60254050829d17e2012415180830a8218042a582fd021e098c12c82a309e203ec04a82ff053a2fc407580cb173a05ee0c7817a8547128414e84a9085a01ac52589d317ca0d94321417b80922e8a065ca27188a272c0bd806b019503ae12c82ff053a2fc402482fb01d6061c034814f17ca2fba12cc29d094212a4216800513d2277420c84ef0a1a1eea087c1c50266043a0f6c7170e2a089c395410f84c607b417f84f101f602840e0804904b2281408789c7136a01a406789b10b51096613182a303da0bfc27880fb0142070400f825906020acc18d83028603274418089bc8637053c0348317073909664db8301139107b600289e513ba00140e089df029e30b421f844500d62784046804909ca13bc278813318a22fbc04182590a8218042b18ba317d2060426381ed114a0e6c1cb852285470714151813304c60bfc27880fb0142070417d8313941a0c0e4e989bf060307c4067854885ff022c0468bff08190bee12f831500d613c407d80a1012a0124041853d0a7e150430886130c0214c428e854b0ac60a8417d82fd938e026c4da42fb89e203ec05080950092053c00a8029135e07c45f442a189e203ec05089b713920a8450242a3800a27940e28263000a278400289dd00d604cc18d89e68543033c6084263985a06ec13181ef0542110c51c42a18882098e0db81bb054206d42788c2d09de04cc0c380c7143628344e9850d03e220bc0c081d10f9d031e27880fb01420254616804900d60c642218a05136e272406781f1018e15342f885430106022c04289eb02ea26920c3c13309e203ec05080950092288c1318069179615342f885430106022c0428186854306d4082c005176103ae25084a9053a10b408280ea84c7) (ReplayFast.packedGroup 6 0x132c5e245f989e2085c28244cf88e2133c11745c988b20c22179c2b305e5162e13d858b0696125424c83fd0ba6079a2c5c5c50b920d84203858a87f30f8c1fc45f7891612342da45f58972134a2f9c3e703e917c622c80730bdb0bec1cc830e851f0a1c1478022818f005c0634081808202022f5c2f91786079228bc51700ad179e26383e50a4517961118261899e09822dbc4510b6d178e26581848bc313340c242eb85d617761e783468bb70ecc2a045d7815e17560f384070c1e135a2e9c3610afd17460ec80ad03cd17360ec81e6893708b424d45c787c60fea2dec37f065a0d222dcc4c9179116de1f1818105ee112a2dac3490b67079c2d8c4070b9116461cd85908b5f0e6c22445ab89da0bf22d1c4ed0b4516a62b783468b4f1e3c3bd82770ed514be273845308c614ba2d1c453030218542c6820c8b4301f4110807a8b3304cc604459787c60ff229cc1231721072e56380d7155d060e0fd818280eb14e403a40c988060bfa025c04b0191039e0e580e70b79165618e840f0549164e5e1859e81870cac1b48348817b030c00b80bc8b1707a424b83fc8b13116c242458388b6141214dc4b30442117428242938526006c14d457783b215ce20381e48adf0f3c17f453f889e14fa2b5c15f03c907e60ec822903f115a617d839b0895099e255825903ea011c13382948ac712640f3456186be16d22afc26f031915761458bbe8ab712e426b455587d60fa4011454d8432141229ec3a70a79152e61982428a930db42a045478446090a2a2c301090e135a2a1c12309a514fe03580690a7d150609184d68a7f0f8c225453d865a0e8229bc06b0632105a298c01702d514a613282dd05551496020807a8a43010c0b84011854a004402b451f805a023416980568a3b103c235451b808201f2176c2ed00c114661dc850484db09b413584b08a2f2fac0bc4515822e01ea23dc47b0a09144e1cc83088a231044235450f83b6083221dc021052d0c0e2598504854f2edc0bc428382f215842b383030b5e0d6c14182a706da10ea04acbbb02d5005604a80148a170a8c2bc41ad838e08ba01ac03500f506a60d68501035114265da83fc84d30c042068242822b045408b8504833309a413384b08063021c018819900c913f618484fb873a0bfa27bc2f91786309a272cc03054901960328bf889c301345f7409d809a027226fc04f0a51126e273858a842713c41094005800a26ca233c04302d511962788bb880af012402b40538092014a02cc04900b1112e274844a889313a4224444789d2111a074c06701d10a9e02782a6854b013c152407580ca01d2154c04f055105e6026817880ef019403b420d89da08321d0c4eb0741083e276820e888b139c28744418c1217f221fc6090b1110b630485da85fb186417e42a18c020a82212c6010bc1105e3088c5284c7184413144138c2217b2206c5a30b4110262d18592880f168c2c144058b4615ba201c5d70ba910062eb85cc879f175c2e3439d8bae16e21cdc5f70bd50e662fb85b686cb17dc2d843618bee1772151c62505450d7e31285e686bb16642fa435b8b3217921acc5d30be50c6e2e985e28627174c2ae43038c26169a180c62109ed0bfe30f84f685fb185c27b42fb8c3a13da17cc61b09ed0bae2ff849a854717e424d40158a4a0052150c5210029098e28c801484c313bc2894259896a100a11fc4ef0a2d08be2778510842313bc28a420b896e0d6a0fac4b5080107be25a840883db12d420241b1896a101a0cac4b706c1064e25b835c831b12dc1ac4187896e0d7a0c2c4b309bd060e25984e082f713c41084177899a2f120bac03b05d505be0028992828300144c8413f800a263a096c00513190476002898a823700144c2410f800a25fa082c00512f503e6002897881df00144ca40ed843a06aa075c11d0a06046a073c5730ad5027e026812b045e2fa42b186010b29018e0dc800e80ab0f14403400f801e28bc02a800f145901560078c2d00aa06f40e2809e80ab003c616805509fa0944031400f80aa003c00284f101ce03ec00b805b131e262403580f7021603f40ba8005130a25ec60e897712f2012c097802f01d601d429b86130a7e311a075c005031e064c5ce898281cf13f402a825503f501560db8054818f007c14c405589e2003c02a80fb002e0014063805b1311031e27880fb002e30b4063805b019700144c340c7849e016c07780051302263c4bd81f1018d018e03180ee813f284c2218a3280ab003c02a805b006e13f427d84f101f1018e17b89cd013e018a063c2f700c5027e0f88a0880c7018c419409b809601344e34055985a00144c781bb132e110c073400f801e01540e28c1280f305440b74055836e003e02a89e500d6003c4f189dd01362784002897d09fa13bc27c84f113b201e44ed89df035606440f6409b93c604cc4f0804d18a200144be823d13b2276c076862913390156007805514720e7c002898913b201e451289ff09fa13e450a81ab03221c82041c03900bd018e277809f01350156041800f000a01544c78a4b0a1a01e4002898f13b2018a03cc4f113b2041402d4055818e020c007812b00ce001411e8055131e283451389d9009a2f2c50080ed0c5226aa031ca01144e13f427784f909e2286c0d5820903e90156007808300c603ac02a8629000a26cc03c405589fa))) (q (q (ReplayFast.packedGroup 6 0x1a4a5dfc1d917612eee10d81df004603c410941df83be0784011446588ca2e122eac1e70baa101c5e184870c1e0be451a8b9117112ee611a82528bab079c2ea8bc3146a2edc17c469d8d6e0bdc34e468197122e7417e859d048604f433f83bd0d012ede27584e912d92ec643983bd10d92e8627584e911892e7627584e910e115163078544971b124c246854097130ebc1d2884e970b08d4108481f896a13c40ef83eb096113ee27d85c88ffb207c22884530ff9207e40f845912512dee1b8838511d52c961c38a0096030ebc4c54adf95be114422987fa95bf207422c89268b070ee410d84b509e2160a56ec81308b224624e1c3290932270a569c3c511792b3e22d830294eb12941a88bc494df03945cf456b8ad607b2535c9ff03e90e5e21983971345298e155842894b712fc4c249c39386061a0abc15702d5295627384eb12dd294e1c28538941b13ac5064a4f85fa16741224a4b82be0f9c0f64a47864617c2441c4b9097e220a4d3c9a7090e124c2ea4a45985e1bce5d08605092e1bca521c48d0c8529061d783a5123128fe22e854c947b139c25c8455075e150251dc457145d28e61df87a692cb25944e5c3bf139528de1d783a5122d28d61d283af123528ce1de8960945f058c2bb4a2d82c61ca2515c3a5075e2472514c0a91765279e1d283af116d152e5e1842d03d2152c1fe497f886625fc4f349a78a820be424689a68e070ec438145d38ba6165a381c3af0da1152e13780a9030d0f561d883af0e050f4e1e983d50a951c061d783b10e011c161d783b10e09289e1d78920944b08a45d44a2388b611f2510c93f0752242a482c451089e241250fcbc313d528761d2885c94370e142a04a19877a24ca4acc4bb097a256250bc45705f926be195894e924b21644d78924942b02bc1a44a13880e2e32508c45305fd283e072817f0429283619685a8941707642fd8bd2936f02bc4db496592ca255e1de8956941316cc1a74a07863616b2186c3b309d20c32502c3670bf90a8e0ec84c70545174e2e981ea940730f42424a01827a03224ffc4ad042527de4fb82fe93a327445c849fb82c6076437a84d6868b135c30285d90af6165c1a281ea93ef0f3c06149f58b66030a4f9c4cb045d27c632183fc890711840e4848293db058c4f5c1d903c90c3613e845105fe0be44c6839d085a0c340cb83ee93d30bec1cd89e68fef113c3fb49e787ca118c22345778aee0c0248fc91f08ae11543fc491f9032116448f47f788a611443fb49e5836a265a0cdc56d0335278e1d686fd87620ebc37e49e1827609a24efc5d303d12776058837d136f17dc4db4465894e11921a6c581080e0f3c18084910699276e13e84550b51275e42e8229127d274e5da83fa93a3076437a460189d20f8c2278600939f10cc3d749cd86e22532215c42b09ad1536278854c933f267c37b49cb878a25222afc3670abd152e114854a939312f44c249c7803e006c05f49c38152079a4e0c32b088126fe05781e6937b0dc4497495586d225524ddc49903c926e626182290889056e0ad850e8ad32f1c28743a18c2a15a42e583a0936f135c2b1c6050af617042b149b589320d222dac3670b6926ce0af826f0361268e27389a292ff12e44bf85e893630f9c4d8456f8ade0d324d8c4cd084524b61df83c5125910ae21586048b7f0cb429e85bf068d127624e8504935f07642f3444b888217a422549ad86f60da447349ab880e17322a5c54b1721269e5e181e6934b0be45e185cc93470bf43028c2e93430da44ae456989d215a24cfc1390d1d26762d881ea93370cac2914997838211fa4cac2e1084d264e265821093230dec1be836911d1263e1b886a6931b13a4227898c8ac7158c1a4498d87c615a24c5c4e709721502091c12309b1262625e8540930f0cac2f3498586e215022f8c3b70be1019604380648b3301342cc451d863a14721f7c44f07dd00be04b802e85a30eb406142c7858e0b422dec3a70b79153e048854e8b2f113c2cb4465842e11921d0c4950741260e27682fa9303058c0cd497f8c0e13524bec4a5178925ee00e801702e125e60a8817c89bf0234003c00709bd030602180c087df09f42cb427b84fa09ec3b44053804e014a042c4b1033201d61f7802280a7021403a80528a4707642914977883205e2463c3a7065a0d1a456c14b09c1032606483dc80970494048804a816b17041a3402f805e040c05a489f88b617ca44bc18106dd221e25e84d6905f2f5c26a42d185a22dec16b8b7c85a30b441698b88858f0af416482c7170920a60a784e0904b2a9c15c8aa2904730542e647d987c6113c1fd471787ce0962215c57b03d5109e21584a3084d1c3e1638b6e820f2c540698b3481ff03fc592810315a503fe08380ff159d1c3625a85828deb1814379c57b03c900460088a5d14a2040452d4011802229540818a748023041c07f8a52800f004c00380108d0b116c0fa4257843a075412b468388be1412285c50b03c9190e2e981e48c572fcc0e64625819a29aa310c62101a6036456e462195ce033c580461f94de0334531461d81a6036456f461b8a0a0ee414a4619815e030c2d88c2a8c2f0f9c21440c3815e030a26fc4df02f1166e2cd82428c27052c0bc461187720632126c24b049a05ea304c14f02f2159c1ae846a8c030bec1cd84468bff1a1421786828bfb) (ReplayFast.packedGroup 6 0x160c00a81ed00e22f2c04a82791231025610d809508b603c41b585f30e2e09742668047050e0ce4011436b94aa05841b5425d88b6133444f825d0e2d0dae1b5877f065a0efc492436b92160efc4814331927621c40ec894d0d8202bc2d982d084cf2ff4020812083db160c13381ed15ba30043e5845108a60764338832f815e16cc2de41ed84ce13a400a81ed0b0601c41978993099e088c19888bb117a27dc346433189d20bf42ce82430d0204f40ec86a90d62261c35f432f843613a405980e50c2a0d7c17f8401052a0c2e17b8b9f092a111c17ac46113e50a561de877c84cf099c140cadd04f211641de880a84f30ef448842678f52160c03884eb05f2170c1de893101561ada0f6c0150b06116c0f684cd113e1c5c023825d050e0ce45dd425d808e099c40f816a83db13c410d8015159e0e8c0f68a550b06058417f80b30802039412e827312d624fc43a895107ca131c4cd4273877a24545fc893484bb0bf431383bf04ba09cc0ec82791186261c45e427993720f14231894a84e70f144334263808e188c14a425d900224e445d89d70a5d07b60f6820792de0ef44af41ed877e0f144a641618ffa0efc56e40e9815e27d204ac9ff08b629ac12c8047012902ce4ff84f108b62b3c10982590746075c0af85ea815702bc2de4015802a160c0388adf0156160c49e80b306d2253a059c96d176e21cc4d781d90b52179c137889f12d102ae5db8adf0b0601c417f839d02c202ac4d0878705ee0f5c1848343177d02ae0b0832d0b0601c45db8adf05fe0f3c5068349015602cc12e87bd01d20ef440640e9976e2b7c17f8401065a09bc13182f9178603f41038bb10bce07b45cf827301ca019c1e082f501d2129c2ab827908ee08ba13cc64904f107b60f6892284c7075c0ec82f514de215a12ec3bf146505862c18a18802b00542c1807115ba05841be87a909d214e42a084bd10cd07b61f3856a82c3160c3c64097870626da00ac01503da0df419684eb0b0601c415a821b012e0bfc17c8539141a0f3c2008bc30c0e09bc1a480ab0166058412e80e513fe0bd40eb856a84bb0df41968b9f09ae2e3c525895882c309bc1be821b07e61f140b080e513fe065c5c741618c6e18e41be853d04ba0a042d2826302c22e3a04bc4eb012d0bd610d8212854312f42a4427188b61c5a0f6c58300e2300413882a10f260bdc17a84eb05f22f0c30a835f05fe0e7418581d903ca057c432826f03da0f7c251844708c208ba185c3bd10b50bd627583bd0a72216a150c583077e1e5a13fc3bd126109c62c1877a80e30eb45fa402f865a0bdc1bd827506460d1c18483990b89005607e8071002a0eb4283802f15be2edc17f8301073a0f3c203827111e221cc4b686450c8e205448d837b04ea0c8c2d4834f06d60324184832f066202cc09382f507a209e42e7427195be0c0420382ff08020f3c2c180fd04e2264419682070692283405580b304ea09cc424863d0c761fc447e8b9f078203a42ab8279854205844f54271865a2b7c49388d910ae0dec0ec8a0d0bce09bc44f8922832f057c0f6402f875a0df4017819715ba2fa43028b9106fa2e7442082ff04ea0f3c5f2848b0a81065e017837d09d6025c19684eb06fa081c5f48a0d05fe0c0429c860504fe09d413983cf0802101c31a8633108e1f0c1a48b9f01560f040748557171e0584150402f86fa00bc56e8919109e03ae2748538805f0df4275802f012f11343e584bf11c100be275837d05fa14e45068605107609bc5ec889f10a500562c18c0117ea2f8c17f839d107a218c49e88df128618fc40286411212076419182f70b920c2c13c827101d60e1c1808407176607940b081970742025c00a802e81d724f45fa8be305fe24244a182f7073a0c2c036886303b20c0420380c9026a27ac2ea819701520e8407280ea907b30045fa8be3109620f442e8a5311b520f6180840705fe0e7442c8385107a23740ec81e502be219447fc26f119b116c0f7486585ee0f5c184485985fa181417f839d0a72218441e87c705ee0c8c5ec85c910be09bc44f484b909a294c46640718b0621941d68a5510962b7c17f8301073a0f3c203885911e221cc3228647102a246c4b8837b04ea0c8c0ec85a9069e17b4184832f066202cc0388317079607940b082a11811216642c88ff06f62ffa47fc3bf11fd21661df892a909729541be884b089a1ff456e84b911c21f2e42c845908a21f2a470c32d03b2135c302857b0b8217ec0f288c707be26ca42cc85508a61f12425c37d14aa14e4425898b10e9212e1be8539141a216413a83bf109521661df885890cb29545fa8c0110ca24fc46d893d0972286a432cc01128e21941c28bf111c1251e1df894690cb295429c83bf10c93006600845908a2200a600c90708a61fca5ffc27514192ff603e812097f30cb45cf4be98b820bf4275849109d22fa41a34bf5875e0e944814bf38a82122c2d44bf193160e141df88da971b0ebc4664a5589d229522a2c545080e2e340f24add95ba114422987f497df1e44219876a97d70efc3f04be9923209d44774be5875a0d1a5f1c4eb09d224ea5f0c4bf0976217a357c3890d5d2f7e1c288b28b7f0e9c2df4339803a0ce440f4bd783be05ea4c8c99117921ab41b9893297a712e443fc4bf097621fa5e5c4cb17092efe5db8bbf17652f261c48371070a)) (q (ReplayFast.packedGroup 6 0x2a4109436186c20974055801507210c2e22b830a87230e9427583d11016247c4c4436184ba02ac22783a506c2113c1e7436189d6262429c87c88683058c22b83c10652058c25f81d903ca15fc20383610c1e0ff42af84d684bb0a840558add04ba0ebc27a87f509fa0ee40b18341091e0f8c1c883290932061c13786430b2d123e27e8871139a27ea1c8c3c1109d0d0627e80a9091e10aa12ec4fd068209744c2880686830f441b889cd10ce13a4517430b82c60be42168bc303d6079405484970616061a109c26f032902ae1c880ab074a13ac19783410426142a1a0c32f092a0f8c1a0895c8a170e94275832f05f2287c5d8421382c61f34109880c87230a84055832f176e20544b6894f02c621cc1f183b9072228d417c44fd897a12fc433448f86e20e24358432f88ae113c40e42a1891e0cbc00a878f075a13f440c84e910120e5c15044fd891e0054197878f030613f443c837d075a0e5c29c44fd83060eb4229837d0a722624434448f865e11de00a80ab0f65113619683448883024c19243d188ae0f3e0b1854486d713ac29c4345897e282a1a0cbb706820f8c1de896c86830be41b583ce867f0d1419f83410ba50cbe00a839707a20eb4197837d0a8a058c12e853905421f221a1c597068607aa197c3d1075a02ac1978881103a25740ec816306d20cac0f289270b0209f42ee432f81560f441d684e907c60be45e1842d0882058c406832f0f99110605583d107de27ac42b43d181560f442268441075e213448081d9097e0dc426b860f0fe6058c2b9444d88ae113c40144418882058c40187ff0f8e13a452d44418a8a0dc4498885b080313a42bb43d1900a250c22b84e902c6218c4f5840706020ebc48443cf877a21ca1e6c38d11e50f060ec850a874307ec2f1439d83b226fa1ccc1630e550e460ec836b07070ca42a5436b83b213242204349875a2882197c1d909922702055c015065e02ac4b243399396255a197c01501560cbc1cb83bf06720cee1de880e86730e9452a8301080e0ef40b189eb10dd0cbe00a839701560cbc52a8a2b102e058c180840713d621d2198c3bd12290cbe1e28798861b0be45d985c313690c2e13783fc86130eb450e4055877e015217fcbcd13d50bee1df83c50d610b3e1df8ad284ff0f8c2244277875a0e9449b425d89d613a4409423182c6190c2e3418389d613a44b1416185f60f8c2d740e5979e164c0f340e38af61542055cbcb002a02ac3d880ab01ca005451b84e90ee20e5c071878106462c9435e84e906462c941cc40e384fe2302055c0ab1482005405583a5075e0e5c0b088b707c60e941d78b890fea07640b181e50afe16041b085530b2e0fec16782d30d3e04f448680c501c5058605583a5075e039446840ab81ca00541cb80ab02c2060c12e8231091e124c48c82771026058c4f8425d918a060e275818304630be45e1823106462c9433d89ed0d0d08c63fc89ed10a9060e3f28a2f106d058611884eb11dd02ae05580e5002a0e5c27481610306097417f832304ee0be4592842d0b2e058c33a425d89d20be45e1842d04ba09dc2cb81630fc1060e00a80e501560584274839705f22f0c42089ed0fd1058627483970306058417f832304ee0bdc27e42ff89d20be45e1839105fa167409e854713250586274839705f22f0c0b082f705ea18020c1c397030613a41cb82ff05f20e745e1825d064609dc13cc2f7061109763ee89ed1065060e1f184e9043622cc45887db10620ee40b181d905f2060c257854a815703940554231908e28bc3f741618fce27b441d40ab875a00541cb80ab02c2097447689630d7a245c19184e9061905861d6839709d608c41858279005e0c8c0b086c684f31a5c13c884286171a8413c885084630eb445c88b5005e2322055c3ad072e02ac12e8231135a23bc3608813015e058c2c54231875a13a4185823106460c3433a816306710c361d68b2484632104118869486171a7c118884e84bb1a345d08835046302bc4d240ab875a0e5c275832d015609f411889ad0b5108c613e83ad005e0bdc1868a0d06fe19ba055c4eb075a0bfc17c83cf178602ac1c8418385ee13ac30a898d141e0c2a072cbcb01ca08c4197825d09d2060c1c6893a8307132c0c1432f89960ebc5e2838d1205097611880e5002a0e5c2fe838d100224dc517885c8463039400a833b075a17f41b38331072e13a417f877f079e08c435e89f7129108c613e836b069e058c057867481cb005410d80e50bfa0e341d284eb072e0be45e183bd070624bc4f6885a84270764199823081cb0e9427583970bfa0d9c1a480e5141a0bfc13e83cf0d8e0b444a940e5872e17f41a4836704ba039410981d706ce0e941cb832f141a09f41ccc3bd0d650e5e3fb891e86930d9c19683a509d60bfc17c83cf17860d2405783918d4219c44f6867c87070ef43ff425d85ee2fe42df840104fa0eb412e83bd10110bc64ec82f086f709b4159430b8b960d7c185436b89d20ce65da83ee84ff0ef445f427983b20cba139c1f5008e05aa12ec4e9142107b626b8b9b088905861bf8a0081670e5c4bf40958722138a00ac01503da2f2c2c18071012a0584059827f127502ce1e68a5505f2170c12e409594aa02542c1801500e2086c228861505f2172c2e180b301ca09e43c683bf04e509e60728bf904bb1e640618564812b) (q (ReplayFast.packedGroup 6 0x3022004c093081e0b04188804f001a002415485ad180a0d6460483cb08d9002600680930622013c00483c71811002612d8abf002600240498413039a063c20782c10a663084212805702f210e45288ab507e600ec03c8ab3032206f455b4413881e0b0418885750ae2301420982a9078a11b2289c4e90d81123e327837d0ca5037e247851281bb2e4443d40d781ae037406f8ada8d8313ac27688a08d7f006c156464b946212cc25b83928a771974058864a864b14ec19246ab82aa05b232bc657027a04e436646578cae04ec32546a988aa1f9a16dc2db03e911de25e84768c9302c432446a797222f1c1b7469f815a269a211c4a7095a108a34bc3b113c11a560678af6804f009c0324101876213b409d8a4e81ff03fc080468d95660fdc55f46878042007c0f1468188ba0c0a33ec3b9043e162a33dc4e908a20edc17e467587620bf2339c45504b919c625f8c1513d5125e24b81e48c83115c320450b87121aaa17dc2fb0a15083e0ed8181041d19be0e281b708fd19261da8bb28c8f13a41f185228c8b13b45d44643896e088428c464182c6097221dc019087518fe22f8258823f13fc280811e8c7b008400c821b17ad18ee0a8852087f712e422b83fa8c7313fc28181ae8c430ee43104637845a077410646358772061a319cb5f082a2d32312c237042104060808ac08833006c02f410195d2040457242b9957e2ad4560831d0296096c15c84188c27053c18e8418851300e40ab417381a62b8a0a6c2db186d011e00b86128047011c011828902e5039e0a6819101cd184e00f829689fb008400f84fc8913117c0fa4037806e02fa1adc4110c26159c1ad843888d7114c235446f863e11ba076c45d01d90976312848904b9189637984d48c470234315805682e7011c0b94621866a063230dc21d17f5182e22e85f88b970db42e5855a8c0f062400a41f3809207ca300cb7716da10545a745f3875e0bf22f5c31d029610622f3c0b10b9917760578ae08bb70a2c342434f876a0d3a2eac0cf019a2a1a2e9c45d03aa11fa2e5c6050b822ef22dec45b0b270a2c2f943ed889e0fb213fc44f04fd162e277870c87f3113c1fc40b388be02ca0adc4e702b5139627485e68833106427289768aff085c5dc43e987d20a240fa441f883e12c22a2c3ad171912061d789c882cf0cdc07d40b387d6059c12c404181660104110845b03a21202289c593119512060d781c1090106961a388c706562434228894c816702cc0d28b7b0f81069600a85bd034a2f2405944f78c4229fc3128a5e86cb064412040b386ca02cc22d871702be1f043fe8a2b0a890d9605987c10ffa2954515887f0a810b6627684f682b713ac27688a4816716f422d80b3113e1c5c137815f002a139c16c876502b628d41b28adf0fe220743fd87d713060c8c17b851285b30054273855b097218142bd82d9184e154c27d85408aa71164229889089f70e941d7888c85b3156c302857b184e1f543e88451160102ce00a85bd01660696394876509f61d4a059c2d9002a16f422d855b0c0a15ec0d280b303de057c61341a5834a2faa16cc0150b7a09bc16c87290aa61d9227dca3509f5154e2738a3506cb0d9427dc1db0b950d96455889311460bdc27d42d984de16f42ad860f081a18142c7857b002a0b640d280b3044e090461381910a1d02ce3a8874f0e8e1d2c22980b2834b15fc11381ed077e069216cc55b0c160d944f382d90b16262a16cc55305b113ee4458893064611641d784fa8b9f05fc28742d98fba1f6c3f182d90fbd172e3a987bd044e168a131c45b113e098c38b427388b609620aac4ad02aa09ca298c01d0a61172602381f48b8f0df45f745bf849e15aa2dec45b03a615aa2d9c45b064e11f22d2c5a515da29940698ae08b5f07540d945a58b2e29c406c8b068b2f03340678a8484af080412b457f877e1f4a261c3bf078a253a0adc8151146056c4b641a59026118c4084041834a010422d857f007e05ac1f581f483f3130c0fc4593915e0894442458b88b21d622c1c22704850696020845b034a07ba2bfc0411199154e2bf8718834b06942b5415b8302056a247c48f0aa516063a18755044a1d9a2b2c565189a1cba2bfc57f0e510106020851a8aff10cc392457d97a6150219dc33b102d010602081a50ae7116c2b5c32709091596114822d0e8907b625c81ec8abf309c228857c8aaf04f42a8c3af0aa1154e444822d1071154619183dc808301042a84481864e1202017c451005d1546110845b096a096425483e90c35152e173854783f6138a29ec3b9066a008c05b820a8a5f0df45ef450b8d860ef435d44fd83c6066224ac045017d123e11482271059056e613822702b50bfe17f89b888ef0db42ed444787020e2c3534341897e0d021fdc16314890fb61f1844687a3139c274894486c3129c055c1fb0309005600a80ab06c21ec21e7c37107121aca1e0c37d13790d8600a87f706c10cce0ec83330a710e46054820a86c300540558a3706c2005405584e905fa18144e48869174e1aca1b0c0ab08ed0d0e0b189df0b2d0cce1b38a2904150a86199871e84bb290c1fd407587da01d2109c44f09d2058c17c8bc3085a0d0a055c21301560d841b8825d074a13ac4058457145e21aa109c0ab06c20e241b8825d074a13ac15083b90ce6113c1b3816305f22f0c21681eb0b2e) (ReplayFast.packedGroup 6 0x39e04680e6825304ac0948b1a855313b41128268814f029c03a42a596322c2c1fb8b14853b2bbc2ea8b0883d316c40f44283897e12e4437427b898625c2108c13d0421024e1dc809284eb0b8419340a5893e0292076c1d501d909b622e826c8463114c11840d181a2165a136c21d0b5d00be1d3802e84d710d44e7425b84ca09ac0c3425580862f42123c2470a09029625184ad0952029210dc0b9016e01d2108c58318662e92107c45d0c85083611281ca841311fc23e81b703e3053421341cf88ba075409985ae839b13344d881c50c2d072e0ee85b8837312d4341404d843a01320d6c0b1069d067603983b70ada06720d4c1c10351066e22c867483230dd422340c18a620302070c0c501c105e611d8b6082cb12fc618416189da07742fd414f97aa156a0a5c371110d002e1b4800a826705b40b8845d1885040e081812f0f0104c613682aa825f169c08182750ee1040e13d85a681e706b410840e78412039a071c4490b220832064c45508a225d205dc03d00f5024e04980bb12c2081c05d891508a21b8452a83a306ce0e3435d88eb02720c8c06440bb81760ef448e40bb812602ec1de83cd12e102ee10384510dc229541b380bb05f5038605680e101c6173205dc13906460e8c06440a584da0aba04ec3bd0f59024e10386e105f6024c22883a306ce1a7a049c3311239023e1be85428117113c0b0407988ba0754242406b88ba1212034c01f003602ea02cc38900b1017e1be850a80b30dcc1bf893280af015c35683690d71015e1be898e809f1a6c1be86a4809b07541284049843e085c079403b83b6113c0b1820f0302260408181e8805b116403983b7033500ae145819309561a12006c1810c6d002e195827d07660d1a004c21b09e212dc28c4007843e0952001c09300062b14027800d001229441418007157e00b4166802b03e5001e0278007158200340048a5105060124132800b181200ae0358ac28017001c56082ab001229440068003158a14cc0058abf000e2b0415a82dd00b1002e01682cd00ad000e0278007158200340158ab500122944141804900062b240e08ab700d2002c60480790a66102c28f8baf157d002e00181c7025d000e0018007158201345618acb001604bc0df8ab7088600ac55a804f0c11002e561806b009e00340158ab50506017c03c803b0015017e0038ac10006013620582b08077013c006802b156a0a0c026809c80072b2c0038ac1009e00340158ab50012294414182b505c201640018ac90aea17bc208803b039e11b41158abc809f0c5c561400786b600ac55a8131001229440068283000e2b22026c1f1155d00ae00681bd156e070c55e8283039600ac2b8854f039e2ac411e8144805701a4141800914a201240998416801b2ae40068ac88027052c015805702ca0c4c29a400d878e0034208835e801b06ec5658009036e2ad40da8ab7011606e40348c0f157a30840e68598800f0b240034009809e003456580a5156a2b240098ac1082a00345658009156207040e38ab7157a0134607404f801a07145654013801a2b2c0dd8ab900122ac40e281c1038e2ad455b8abd029e004c2058179009b30842ba854e801b2b24006840b081e2b04009c2a9158a0024558831b0d7e017a006c00d053a2b1417482ed158e004c4ec82b91565004e00981bd156e06dc4bc8ab903522acc0c8872480270034560831d15920a7456282e9157e0aec12d82a5180a013c23080091562109c55781b7037a049455c8ab705060afa006c00d156a004c0db8ab88027023c241400d80122ac4093800d157a004c55c8283009a153a009c00d157a14340da8ab7181e159c1ae801308dd003618f8ac900122ac400681b91571013602685710a6e2b0a14ec00905390166141853300b1022e528808b15620a0c1778ab8814b06ec55c40a38146029418c400b80162af21e3c1b715690d7e0dd8aca839707140e68aca80b3072c02c400380062b221adc31515850c6620e842109610b7e20d841e825f2af40978aae853b0f64558428381220234558800914a1073618c8ac2807706fc0e18ab7156a053c1af81790ace0d74009851080130a0c560803b15920024563829d158a0ba455f825b13b207140e68aca85530b8c20c8baa8507002456383d7158a023e171832680772ad4564808f15962764030805b15660ad401d868d06b5023e55a8ac903760a0c56081c100c2276416f868d119a023a141cac900122b1c14e8ac505d22afc12d82c5082a016c4ec802515661a340a5828280132b24176806113b22b141728ab31582002414e82a886bf10440e38aca86370b941ed8ac6857f01a46044131882a2b22049c131155d023e55b8ab3157206a40c887228013096c15f831100120fdc0498415038a2ad202bc08f00ad024e04982a485df2aec127814480130a745638175157e096c15f8acb0012103c2ca8ab90b5a276418d868d086e134461f8aba853b0a74190836706b20bbc03043598076016a15fc2c3057e0adc52882a9958e05d455f41cd881e2afc34682bb0b2a024e503843880f301a4414400d8122049c006401388862b0a006c411001a01a4005400d89c2053c005c1bf156d000e2088a490006002c28b40098826103c16080930622013c4cc81cd00120a942d68c0506360d642dd84390a3a11b42358441075e18541af853f0796))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd40ec864908a21da21fbc51703550f661da80b1141100be08f8bef023e10cc3db8783005e1e9a1d5c11f04d50dd6422840f11e90a3e2c5804084c7057c47f419d823e2fbc2e3819d070e1cc41d683f70a710676219873d0e4a1edc1d684e908a614e208fc11f04c60a3c1dc819d096e28fa08fc11f04c60a3c1dc819d08260f9c22f80b304aa18fc1f4815f0a7a0d9c1ba89d107b10dd64e883aa851f047c1eb819d06ea047c1f3863f09a2057c20f828f13a1107e1c38847107620fc22889c887570e1c423883b0abe20820cec4d106ea133c020811f07ee09c40af889f04de0f5c1d5819c87ef0fdc3f384510fdd0fde229845911ad0eae1c38576833b0e1c42387c30dd220ec229819d0be2072428843958ed21b3c33d877486eb104c08fc37509a2047c0fe84cf0082195c1ca814717922cea08fc543023d0e065b682c915310dd626784351396107a16ec3b70756213a08fc385023e09c40af89d1023e133c52a889f09a209bc02087130d96291c399411f823e0dd41c583f6823f0b7400a811f097e135c302858f070110761d7888e870310d439187b1084215140c0841f0bca143a16ec435023e1c8c3d886d909d2114c16e8538865f01cc058800284c71074138815f04c612642ae876a84c71074131827102be227c267845b08ee0e041b682090a5e20fc19788ea88ef1074138815f113e09bc26884cf008211dc28fc9d10e8511de23b84b90a3e156a24cc9d10e690d1e24c8491068d11de1da847689332fcc5de871f08a61e7a222c565088902d62b384990169159e37a855a84c7150c131447d840213920f8c1f108f915761ba878a84c7098c20ec4cf0839150e61c84e4883b150c20e87708a9f0604353441d8a860a0c20e86628a8710d4209441d886a10742a1878f03b2175a2a2c413086a10842a187b10e4608b40c085690ab5150e398811f886a1cea050c0a1023d14fe1f3861704ca298a286c3af0e3511de1d986d085231d8c3ac875b08ee1d7212ac01705220954286453787160dd435a425587d212d40fa84ab0952128c12a453589d20bf433d84530e3502de05b863487bb195c1ee45338ffa15020a7c533131630040a780af0aa619b2299c4b90855147e302857b1376147a295c92d0f2d147e5ee83468a3b0df460040b58ab6262c30280b5180114661b8876c8a2f2fb40d7451186421622286c1ef04b20a442aa4155895a0552285c65908661992280c1470cae2cea0aac15504b113962e981c7009911de274847689c3114417b89e887230ca41c84285850a14f226fc4550be50b761db87808423137c331874d04221d7a080c46b02021d34322875e8203134421782dd0e9e04043b044df885e1d3c33282110ec1127e1e7842f07121992245c9cb078a0e6a241c4d1085e0b7409d876088df10bc22a8782889311243da446d86961e6c38089c8869710bc1cd84810f05052e02f834b0f36198c0a5878e869710bc1cd879106961992235c701089710bc1d78782889310bc3dd439b885e1e7202fc05f085e0f3a105c20b05ce061a135c26b073609ac3b8442188421d1a0e7c21d039d111e268839488870e241b8865e88830efc3cc443989ee0bea1fac0c907ea248221bc37d06e21e2a214c50108fd109625e87a288472c5c0698a96807f06ac01f81ae884310d43a6441f8ef210d43da441d886a0e043c7425584aa061a1fbc693086a1aca1a5c32b015e12f444386050b820d2c1fb842a883702dc02c4419875a025a20bc4e709d225d220ac4ff08fd104e20983c50ed9104e3bc800b80160e0e36787310cb203843b6400b801613bc107801500161dc4277820f07721c640b183870e8e1cc43b7876d0eea1da40ed84c9070510460238058870706041f184570b6e0bdc2f483830895103e1c38a3b0fd90f6e107801487b30e94420434187c60d021e5c3cb0fd6116446940e182720dcc07043d787620ebc37d43cd838206ba090c3b904160cdc09043a784be17aa090c0fb02410d1613789c306890cb627e82968397089409e859b039504c634381308017002c3b542d188ea08fa0a5c2d10a56052a17ac4bd1861002e0058a0500160cb42a2838705ea0cac4ed8768865b23941de88ec801726442a2832d074e233c22a827d00150e9e2a2838706560f3446c83a713910f362a28991070e276a196c5450659030e4ce80c285eb233c47382f511c5002e1c382f90b52170c245854100150e9e22a844f11ad0cb61c388f911a623dc22889c911c9002e46c800b11d107a61d3832d015e07a450a43cb88ae1aa21cdc42f0ee50bd617b827d0bfa0d9c46385c507360bd41f642bf97020e7c597428f851e0afa1e3c23504c10e1e274877486ff117c3214315862a137a1b7c1d901d10d96112836506dd0da611081aa86bf1144618435d88a613921adc45518610d3e3bb87b308621ee219ac4bb097e1cf2198c4ad094e10a40e2842283cf0d340f38493093215ba197c46105fd0c8e1dc8194863b128c252838d0ab90a0e25e828280b30cd40c3405780b2015a053c4ab014d00fe01f817086371a545474001811a00043114319811a18ac28f431397aa134a177c23505c3085c0bd42dd8dbe10bc36d428f97920dcc34c412b88be04ac059828e857f2f2435c838711d10ae6197881b08a625ca157c4550e35035606a8a58825707d42aa816903dd) (ReplayFast.packedGroup 6 0xad44668baf05ce2db45b98b79169e0e9c5a3403f824212d422e82b508160f9c44f82db05d20b9c1988b95007e11e416f843716da2dcc54c8b59062a2d3a01fc45d0411008600684d108fa00340e8802100e2017c0ce800d04c600ec230800d044211740e081c7005a18f401f4263801a117423f41ed89161122010c00d03a200bc006819d08e6008203fc1c1007d00b611d80c114aa13440fe802f005a07b4173874316ba12fc131400180022a3a010c43708ba088426881fd05062764267818f0042030411d802d16ae2a3c173831916b900864ec845d031e0b8c0b8802102a20a644ca807e85c7088400c8607007d0a0e0c781ab037a2654213814d05c610dc03f4281897e12ec43b426387ea15020cec19d09a2080c21b83930a0106762a1800c82f3086400f801703122f5a0b5c02f001a13440fe823b0256007c15980b302fa15943198a3880ff2d645b38319153100ee22e81d108ea11fa016c0c102f1003603f802d005e003400a81d7023e0e5c108834b09021e02006c02f005a003403f84b709de00ec0ce845b0bb60a2c19784ad09460fac466836706f605ac19a82f107460c8426b860d08060f720cec03b005a0e5c2688203028e195c4f7846c807700bc016800d00fe067424f803a84230e6c3cd419d8bb6128c312403b805a0034268803b0402050c2bf403b823e11ac1cb85390075052e27584e9030610bc4b3407f805a052c03f8071086e0cd400a826280ff08444f1807f086e00b419a814b09a207f40ce84e913521b7439380730f09098e289819c8423052c1088015001a13bc16e8513074600b419a8437033b135c2a0819d0c0a30044e885c104c60d1a108c14b08b612d410883bb0bf108464f1802d066a10dc289854113c630044ee8192833b1cd4389873f0e6e13a42298548823f13b427488a7023d053e199848302761b62006c02f033a00340eb814f0ffa0d2400a815b005a0a0c2be41d788b602de1dc85db0516095425580b70aa9053e21b800d033a00540168bd300e2053c4c584d702be300430288cd136e170413788c70cc100360168449033a00b400a82110296075c1b3819d002a00b410f80b5065202a4140833f001a0d02140c42f05020e2433c428185020e241d786a28503139c51d41d7833a00b41408397002a075c11681dd069a2c043c0434d885e112c39285a30f6d0a065e9839709ce2e242a041d78e9a10bc3a7414b805a052a0cec281005e0d34197836703ae00b4382819c869b075c01684488683139c1c486a10d8e138435e433f87121b12194c3890bfd075e140802d005e075c1b3832f06510cce3af842f0ec10cbe2ed828b00560fac23388cc8653139c1cb846c82d709540b541d7805a1c0c5e981d680770e5c01d4281886e0a02191c37d10bd0a06016828113c606763708bd3033a1efa140c02d17a6278c0ebc98b0326067414041938da2114436e41218952032c1748684805b133c221802c801b13ec5208c2b0af21634286800d171102d6191851b024100b60168015005e02d42de839702b60ee40c981d714562e2425f84d70c0a163c31b8a41030201520ebcb89097e135c302857b0e2a10741a081d685bb116c25a8bc083af058c4e88c27105502d603884cf016a075c141c37d0d5d075e1be892c816b133c0eb8271005a005444f828302be09bc0ad80b50a650a861e2844083af0e5c016801502b610dc0c940c18aca1602040c4e709d21c42016c02f005a16f4267889f04e209bc040815f0182278c0eb4213842621341db86ec84270ed41d986ea83af075c109871b05423004200880285430a8437285cb0dc50a860ec85e701620f641b6834d08a2202a109c7cf0f8e1f241b680b483af075c4f5840717860a8410986dd09d2114c17c42a198021e4c2748300842702c4001834d00e60796229878483af1b2c39a832f0e6500b601681d70d920edc38d41d783ae1c040f284bf074613d40b18341067e1bf20f2c785076e1b720ebc2dd0d9500b61cb802d0e2612fc39187270c8e0a84390402d805a13440fe807f03ae079436c87b103b213a45d980ad0cc5079601684d103fa01fc0eb816d1476058c4fe41d782da1b2c39d873302c601cc56a4193931610942a0402d805a064c17c8a3b17861b642e88662832713b42748a55078e1d42016c73f005a00ee365869f0ca900b627483010812101417c842d17860d9c109873509d21b2c39d873302c60f8c01d802d03ca0ff40f5872d02fe075c13780a9042e08545cb81928427084c39d411f89da13a4454402f805e047c26883ab0772104c01783ab0716047c26883290082005433e87310eea1c643ab850b0eda1d1c1bc854e865300bc1d583b907160e1c08f83cb0eea0dd421788d310861fac19483a911d90ca60ec835d06520cca1d5c38b0d9e1da43ba8451076e1cc41c385190a710dd63f68845070e23d41ba83a306810e2e017811f09a20e2c1dc83ab0827088420f43ab805e0e2c219811f09a20eac02080150cfa14dc219811f081f1edc39e87250e9e153c3b0438b8866047c3db873d0db61e0c27484bf08a20edc285838b0a81067626b85350c0900be017819d023e103c2098bee883f0a3c13544138442047c26883ab051e0e8c20985c7070e1cc43ba876f07ca1132209c387108a23ec46a837d08a214e2207c11f17de00bc1c386cf0e62)) (q (ReplayFast.packedGroup 6 0xcd426a86050326066c01f8726833713cc0cd81e4839f0e1c1eb812282f305e460088c70fea114440940878972139c6178c310c0a073c50b82ae8077021c2a9803a839f1c8c22c8780836f06dc003417182e2048a0d8c23704c105c60b88c30814f12b40534021897a00820d4c955128106763d283bd0f3506360c6886d098a21f20c6c4c70992256a0c5c3a5075e1dfa0bccc0108b2114c463891882e7187430f4171897612fc191416b88aa0c020a4c13d0d2204e437c413b8276194a06cc0d90292299a0b2c16510f504ee09d869082d3130c519827a82c30c6c5894125824a04120a7c39f1555052e5a282c31685036614e80d902e505262ea8a72817702ec5bb4137858e209205dc70f153502a627682f8811f023c0b0409789da0592047c3df0361017e24d843d0c6d013e2298122807711443e8402f89d2023a009c03b005e004c1b886b6807700ec017801306e219fa022c4bf09d230c201dc02f09a207fc02284bf002600040a384d50c0a15ec01d848f009e000409d8b3c809f179c345403b89d200ec1d1816508a2196a022c001002600bc02284e909a2013c2288100808b00041dc803b897e1354302857b0bb213a41b385cd015206545e4803b05160f3a017c389002700bc39f802f0cce004c0178001097e134c302857b0ba21b72009c013008a000425f84d30c1e1034302858f0af600bc02f89eb0e4e0d943a8405f802a004e0228001097e134c30684030c0a15ec01784d113d60e740af805f0406004c05d88dd0aae241a02fc001097e134c302857b073a00bc3c9808b0f7e1ec451e8784808b1d8c017c02f0caa0114017811f09d200045c48122808b00bc04b805f000213441018147167a04dc022409780be00bc00086e709d205c4228883280bf017c01784d101760c240a48451012e21320a4c4d1005e017c00080bb061205aa02fc001005e136430284e90e76113c5c482fc805f00bc00084d10406051c32b8b3c807f114438d402f8002017c2688203005e00fc1dc8271029200540a58001097e134c302857b0c0613a420783e505460e442e6414b807e00d4223402f80021344017414989a200fc05d800109a2080c017401384e2063c00980b302f902ee11083b9051e00d4095828b016605a420d405f82be19c2009c3f3056a2ddc4668b4916a205d41738a9b00262dd201fc4d10406000401f80bb028e017c59e40bb800202ec01f84e904ee048c0a589048177053c01f800102f2000425f84d30c0a180c2c2858f002a02ec0a4820d0e9905e604584e902f2048c228890f078a24820bcc3d3144d05c61d88122807f00fc25f844f09d201c42a0403f800205c41d1803e82e30004227816b89d2048a0a7c00109a2080c0b5868f029e22fa0b5c001097e13a42278c31074600fc148414f818a2c620a5c45108321a820a4c677112e1a22090c2bd1535047e22984510f8904061d781648177202444b8898811f114c33a408b89de083a043c5530fa9011602286e680ff09ac1a7407b82260d5405e406b875a023a031c4e90115017e02f813b133d017e37b813d0ca1011609e864c807f1364302857b0bb213a41f1834507f100ee22783f9005a09bc1d181948073011414c402f87262dda016c123186212f425f83890cfd008625f8736801b0df41b8885a80030084006845d005a00042778642800300040178021005a075c0f6402d80020084006845d005e00b401c83e9051600d415982f08073000401d8001001a1174010803f096e15341d18039042100b600684d108fa00b202cc479045d00ee01f811f08d900b6006803b005900e60a589c8805b000401084b7001a00e401680590392068c031847b00be276401780210516003422e83e900020bcc0b5809280bf00fc02f4059805a00bc26881fd00722fb40008021001a063c15a8059051605a40a3865700b62ccc5688a7f166a00cc311405982b611ac01f83330182053c134402d801a07440068219005e00e4000815f17a6008422e83f70382062c20a802d02560a2c12a833700b2063405483670855017e0608100807300bc010802d006b0a2c466402d94aa000401f846c803313c41ed4001801a0744006845d090a0034267802109a2017c000822107720064100800f09ca08ea00cc45d17b500060178021001a11742c98001043a07542e9807f003201ec0e74001801a074402f800d099e08ec010845d005e164c06084d103fa1c0c205818f056a2d5c01a8bed15ae021c0008503085211840168367007205c40a48151017500e61468043032900065f68b5708ba063c1fb8133037a00e4000403580be0034267823b004211740178593018213440fe870308160ad401a850308521184016836700d616840d440bb854e2d32035c28d035202ec0ca403596ae063c1fb81b3037a00d4000c0011699017e010800d09e2150c1ed800d005e008426881fd03a2086422e8593099e0fdc0c5806b02e200e4021805e80d7117426781b3017600d402fc147087100fe237878108a21ec2010c00d03a20034035800d09a211f4017819d001a008426881fd007e017c21b802f001a0884095803b08f21184006845d17a607040e381ab02f2057c26b86031732111428f405f801a0084059802f0256007c26881fd007e05f415a8263086e017c0cf82b307262db45b98b79169e2d5412f861280bf) (ReplayFast.packedGroup 6 0x27640b7806d0062009452b80cf0006044c14d403193b2064c57a8b5b021618ec2908b271696054c04f8b52804b01940128132804f063c07e89d516362c440188b0d13b229c40368027159901b60d381148063275407e806300622b343148111021a04540d08a7115fe039c0e7406781fa018c0b6806d161a2c440188acd0c52045c088810d0a3601f45388aff032a2c7c012808d00ce04a408182b5078607ca036c0c5078a264c3a14007837e06d4003406980c601cc3c5877d00d21e6c3cf83b3015e13a42288bc50946065a034c77d00c601cc3c587370f3e076413e80af06861c7c1d9806900d901ce03983b90e6e07640bb879d0efa1e7c2748087001606bc14d82dd0e3e1e6c2188230810f0ee45e28045094a12843cd829b075e0c2c38f40738e6e018c36a80ad00e61e6c5e284cb0efa1e8c1db8455010d01ce36a873700c601140e8871f0efa01cc084420783b209f45044203837a09320dbc1c3036d02864e382f3007212540508258835f138c00781ed00c2092c09f89c5035d07b6030816e8203031414f837703da2c82034c9ab0bbd015603482aa805f1c0c00080550bea00bc302405594aa000419d804f040d00be08083c5077e0154017894c83272c440678a8c831b101c24b418987c2064a0a5cba905b20c040e4815f0812173c0d5409d815e0622031c18d0cbd00260048071078a134404e85e3030a08243cb84a304e6057c031409d813a07ea004c3c5013a116c1c6800b029602943378009028e195c1d087bb0e8619ac14f80c51605002600483a10f7603041014181830207d2101c38d001207ec052823b040502761e2809d099618920f5c3bd0e71072e1de86d6831b0ef43304077875201da09bc335031901de228827880670d9c09b4021806601da005c76d00421d1c32c800b0ed601c430c400b8eda07ac0e58757070619f400541cb80421d1c3b6865903961cc2010c6590eda00840f5c3c50ef100860f58993004107ae3b6873103b2088c2dc83c5087e1de42cf8235179e1d5a0f3c23b001d00863bb80130eee0084000815f0ce21cc20cbc2f903ce2f0c137819703d5052e44f814b0399062e1f2818a833f067c4cb41b98ba6087422f81d10256094c00782330371094e0e385d28467005c0ea821d0c3614541e641d1864e01e205bc45b016e010209cc21903a204e2117c15f012d052e132814a816b087c00a80b4845b033453642138b920962108c3990f69083611982e081630ed405842098cd2178c33541dd89560ffc0c34181894602aa098cc2f0c0a15ec09840e387ca118c229818103ba038a101c63316c501de1888307056e01da0f2c08304e506be34e86b08113264c1c9407781120c9403b41318262309a0c4c6d3015a1972092c125021d05fe276830108120b640af8ba90a1e07240bf81e4827306240d74109876202b42e88139021107fe2738a2483db0ad415841e588ba0da2076c0ed03ca0b241608a8283cb2d0416a8a8083b728b43d941c58602284c61840e583b208a4072414b87ce133453181c5055626c2098c15f0041038e11680e281db052c54340db843618d206bca95073e29da036c45504fa0fbc0af80790ba603b4136832108c205fc036827f0ac20c3a06ac131055503462d280d701aa034406d8a6881ab035c06a8a5c839f2bcc54580cf161d06b65758a83019e2c12080c3bf0201066e2988554814b02945d681f482131564084406980d2096a0c9c45702c6274a0c5c32b098a0baa0c1c3af125505e6142862082e3149c12941658942127209ac16d004104061e2870681d70004075809702be0974227867110a903ae000809702be19ca061c9a302c9025e0108012810f07642738bb280c702bc0614045863a1372010c045004211d42e94021801a00040318015072e00840754063808a021c0768703012e06240bf85d308c211c40318513066a0d6c3c24097801a0672043c087001a0e5c38186410e3e1c9c27482f4811f07640ed872c810f00343808045010e0e5c3a680970e75021e11a870104c20e5c140818318610136382878914aa032417a87a2808b011426880ed040206fc0264045800200340228397010e0fec273871b02021c4a022c045010f1cac32087b4808b1e041d78086807f058c392400d89a2003401f8013043e011201fc013007e023c5ce8271061200043e58170811f023c009803f807e03b2047c00d0026023c10f84d1008903ae289818b1861023e138845b00e2003400a8513097e000426a817110461814600803b0a3a17040bc826f067a023a022c3b9006a0a3a01fc1c10ba5003601f800104e200345f080450426213443084e906bd011601f89e301d6003401f804481d709c401f800d17c2000426a860503261dec33d8792808b00040228792801b04d401f80eb001902c6058819a826b03ac138800111fe04d20cdc5f70ac6134a09ac1350c0a134c24684bb07b21bc209ac5c1035a1b2a075c0eb000212fc0ec882f0162064a075c03f13c612fc000837d09a618142bd85e701d61b7201fc035000209c419a84d50c0a0e541c2803f0e720ef439b403f8e06066c01f836b0efd00fe0cd8001002600fc09a81ce8337066c14a877e8337004c01f84510eea04d60008271066a1354306840309a2154409a8256807f000413883350e0600fc61884eb09d21ea201fc00104e2))) (q (q (ReplayFast.packedGroup 6 0x7044fc406593b2032c007818f047a092c12481c3024a046c04d8c1900ca0c5c09f401d803a1042045cb65073e2ca2042ca79073e2a7a041c09d0a75015e02b832c8103015c06a407d80ae028a02dc05709f9013e02b80848093015c2fc403f80ae056201cc057033100d602b85048067015c258402f8016015402d402380721344005802300e60104052800100e60644038802f01620f443c9804f0e3900be00080730102048c36e84530d91008e01c808b08b600bc138889f0a62008c0a8847303e100be01c845b07d2134404580350082002c0068001055a00fc04183ff006600ba01fc03908b6022c01a84d1001a004c4f283e9055a00040af8bd30082002c0fa81e501de15ac01f804902b61c0c1c2807c807f015c1248247007e0d4c5bb408b812200e201fc03900160d9c045803e807300e4009408f8ab6037201cc00b070a025c0af803901d60a844e8887a8117020c006403f81760e0416282d7152500f6045803f0079022e62587988063139c018406b844e052a01ec03d00261eaa01ec7ab01d61eac01c87ad000204c43d580390f5a000404581b90972139c01e801511421f4c05b845300d62252045c7ab026a015c0c7808f113a1eac01c87ad0c160e8c0458962811f1eac01c87ad0f5600044b18c2f0c0a245c51b84510b55012e22a84e70a1206340b54031809600c2045c001134611443fa888d0116245a043c0c912421f644944057810e192c25984b700ad02361e081a8810f12cc100403185fa0c04313803080970c0420382fd0c4e161c26083e10a4626e42e6822903f209a40ff809908d203341b1804a80e700e40094059814a01ca01cc039037201cc01cc1b1007203ac140822f0002110c26986050af6016201cc097046a2e144bd803908c9016661389d1104d002602c81d30011009603180250015016622d818100b207ec27182e7064d016600481bb144500260048045800e151a004c00908b60554242847f0ae60b9c0e081ef03ea128c0c281fb041a057c1c6807106ce02840318059011e0dbc0f487988013002425181b901550026022845f04b200240d1856a808b117c12c80090346121424481b90a95002602280090776117c0dc808b0b16079c181404588be06e402281650155011624483530372151a004c08b08be09641098489016606e44ec800907d20114043853d06fe315c07c82fb020a03340a2810e801306e4244826f00e207ec2f184e3012a056c1b382e70b12072400480c1011a0162052c1b9002600da045c08b0372117c0568259091202d405c80a50a7e133461b801302be109c23087410eca0bfc3e040a5815a02d405c845f04b208640dc80a5002602fc06283e9018e067c1b0817a818f07f41c789910c021ee2062c21908be084c12c819f17ad02fe05a81c70b6502e6059817d08be084c2448219038606f40bd8bd704ca0cc205ac0ad09120a1c22f821304b2086405a812b03be03c40cf8214816b02b4244845f0a4a04e2056c08b0372128c04880ab02d102460dc8012801300243ae408d975209042ce85c10349022e0dc8013074200da044c1c107ed00b6000802c810f022c01a403193720c7c11481d9081a101c2968241048627ac0fb8091024e00c2039c035099e01cc009808d010e09bc04440a180121cda046c3670bfa015a044c07107420232039c03500e6132c5e28237011101ce039845b010e133c09b826f02aa00d40388057011a00040068a4d02be2794177807c811b1ee43d087410f2a1ef40ec84e90315021e22d81f5094603ca039c03507250166004878a806b023402c80350bb612ac04f807309de12d40eb8147010e0a24102801e80b3116c2b5808d08b60fa40508593051600d4159805905e1028622d83271405009601280d901da0b54160822d14c1027e03983a0811b01cc00984cb006d021e02184ef02ad01f6189803b024501ce11b82d080db05b404b4069838a121c2498c16806300c4456404b8062012a033c031174501960188be680b72da40908b6e8093085c355817a807f0e842838993046e1eb201ec0630dae1e64070873880730124265820104a206ec11f40378f560ef43d040318c5e0ef43164027815e0392012c1730359007e27b806280371d9436f87c109ce1a5a00bc1490275001e003806300d203840f54007800e072c034400780d2018c1b98007002e0ee402281ed05b9005e00b878d077a01a200bc06900c6005c00d81d903d5006e1d980e8802f01a42fe83c50f11001e0188007004a275400b801b041e007a012c78102da1c6c0b18b0c803f018c05f85dd0ef5006e00381770f06005c01889d5004e018c034801b004a1dec0578ae1020200dc01c82f30015001e01889d5000e007c012c20f017202d200fc007002e00c40128063003e04bc1498b1e803f05dc5e284a3003e010c01b803d0141007e068862906b22b3458f83051645001e00b802500c6007c003849506b20342003c03100d227540128177036e009c031820f02da2c345e284a7094600fc0058179000e057201fc101007e1eba00fc017004a007c4be8610803f018c05f805b01a1005e0bb8031003a005c00f853d018e2c7c081805b05e500c60348063018a009e0348bc509960f143a1402589c6087c0318069096608f4125824f00ce009c062802504da18a408b816f053500960c780fd0966) (ReplayFast.packedGroup 6 0xecc004800706ce0032008c03700020ecc03180af0012001c1b3873f040e1ec2000c001004614aa007c03709ea124c24885b5000d00361cb830c800b017c3cd80130f39000601b8007071a0c9c0008143006e0014003838d00520d5c2948024800b00dc003838d00c200dc003838d0002001425184cb099a136c272800b09fe00f41aa81f502da018c0158042801700d40174005806e0614003838d001a13fc2df8037000e00341c68327006e001c1c6800b006e001c1c68001000a020401e8b850075003601b8001000e0e34008800d00aa002a006c0010285001601e80f70009002e005800d005a2e0a006c01d00ca01a4552400b8016022403580971539002e0198aa300162a9a000c037000e0e34006806109b60004008800f00360054016800b011e2a9a016cb8701262ab200ac037000e0e34000800d09b60184008801480372a8c5c18091002a2df2007c0370022003c003838d001a018426d8001003600740448097002a2a7200ecaa1163a2cfc0698062803700dc003838d00020034030801109b60194034806b154a005600c808101de04740358140801f008c01b800d0496001c26d8001002a006c1988b95001e025200dc037002a00f4003838d00c2000400e82750035007601b8007001a136c00083b9071a042c0c3825b095612bc0b3820314c5006e00d802d0072019400e8a7a80732dfc1cf8b2c805b022403580848037006c15f808f0059005600a803c806b027401b401580320052019c08f01222df200ac00d0496003c01b80390772087c34083bd0099003610f8171006e00441dc8001030a12940c38007071a0174006803c802300dc003838d064d003601b838d021601040084001806e0ee410f80150606001c1c6806101de0004294800c802b00dc003835706a20ee410f838d09f200d426d8049008e117c1f3853f039a099c00a8033007e01f40f14047806e13e41dc821f000e0d5c1c686810032099c02380fa809300dc0048037000e0e3421d8047006a136c27c83510032016c0244035806e001c1c685e1175a018402c8327006a013c5b7405995362a4c000803480af178401b404f81122daa025c009006d011613e82f700ee15841f640118216004401e404395122c2c0678af08083022c04780d680730ef43ce4035806a01b404b8a96806b026454d403196ba024c5af402d96620e7c5c5402b877e084200ec39f155100460088b708037053c53e4017962e033459c4011873e2caa006c12d012e0502000c037001205340068011002e0ee4000801b00ea086c105801c803700dc00084cd1725005e53a8036801b00dc00084cd09ba0534174800d007a001401b80110002133414b83310071003601b80110002133407b800d000e0d441988047009d003601e800d008e03d2006c0370002133417480050022015c01b8001099a008c5e282e9000a05340a3835714ea149400880a7006607840064011851a0c9a006c0f5001a0e941de86ff0eba1c2c37780310e110036008806d01fd000602280010046021a000c045001a000403f8017037200aa00bc07f0082139c190826f008600b42f8808c8003139c02280a304de0a2c00083e1002e026c02183af00b1005e0068045006a00aa006c04509ce0c84137800d00fe010c020808d0be20294016400d808a141c190826f0516000402183af0096005c00680a0802f11541d78073047a141c273808d0036005c2f8822b0bda137c037859d0792019c122403188aa00c2022c045013b0274009879d00460f143dd409d80120672022c2e7008902660488b7480170adc00540978582002a049c2bd00150246161800a811f0b34005408985aa002a036c2c9001501ae165800a80d30aec005406585a6002a020c0230081017e3ce871f03121e6a026c71f0e921e8c39b80e30f3d008e026802280b30284284404d88ea08e411f404983c60fc40194023813e010c02c800108aa017c050804d006a0124011802b055208940bf801680bf000422a805f178601241d780a880bf309c024404d89de01c41078096806b174c10e81d508ba071c30d8089043a019401a8117038218e2006c091001a0294000844f09d2006402682cf00d90136034822108ba017c0268093075e01aa02fc09101320f1402f809d02fd01a603483c5011d000600087b2806f000401b40178002005a00dc0010035028e00087b8814300040ed409d8002060a04dc0010571026600080de812f00041ea40938002226a047c0011225023600086de810f00043e04073800218c2036c001119501a6000892a80bf0004457404d80022582024c0010ea5010e0008786805b0004394402b80021d92011c0010e81004e218800a801b1ef4000c013009a06e4026800100460034039828b007a1a1401681dd005600ee1df8092805b0a2c342804303350006026801303720134016807311060034221815f00e200041898069009200ea016c04909d201c4000802d185e268c302858f0076017c08f402d80e61ff4038802c80930054009804d08b60eec024404d80e601b404380010099021e04b815f01d6000461786050af60f144f5886880db025c039806d09a203ac0098091011a004c048807102be03ac20b8001011e18142ec80c300020a84043409581b600ca048c20f00cb019427c821f03aa06cc314806509f2087c0ea81ab0236)) (q (ReplayFast.packedGroup 3 0x3f403082e50006005c59a8b3700422b42001cafb0006008457c4017819a04f4152801c80170034014802500c2015c0068029004a005c1ab83550015005e00b801e805302f400b808300522b9a016c031151d000600080c080570a6c01b40298002195a012c38d006d0076000875e8037000411d40178002051a00ac0010eb9003e00780628027008c004400f8026003c54b40138022005c5fb8afc802300040a2400f8002003c0a28b38801f0144211400d89c600da004c7a3077a00f2003c1fb0003008c00082a10f11000601b801100020024011800700f2174c1908461007a011419c4007806e000403180af001e) (q (ReplayFast.packedGroup 2 0x8c025800909ce003c008800100e20f1400240018046006400d8001056200b2008c04b0046002c006829300320d5c031801b00020582007c04b019603f4006818f041e00ac14981031522003c03d8119020e014c56c400f962a2a4457c80cf00c5000e5fb800b13b20044031804b001a0bb4007862902ea) (ReplayFast.packedGroup 0 0x38057001a00040128013078a00540318737004e1e2a000c0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18092 : (runProg 6 (evenMask 217) (s18092,get4 s18092 0) p18092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h47 h48 h64 h76 h84 h87 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u23 := (R u87 Z1129 87)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s18092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5269 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z6380 u101 101),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,(R Z2607 u116 116),Z3854⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5504 u91 91) u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1735,Z6786,Z1735,Z1735⟩,(R (R u120 Z2928 120) u128 128),(R (R (R Z4805 u76 76) u91 91) u109 109)⟩,⟨⟨Z654,(R (R Z5708 u102 102) u107 107),Z654,Z654⟩,⟨Z1897,(R (R Z7192 u28 28) u75 75),Z1897,Z1897⟩,(R u126 Z3208 126),(R Z5006 u102 102)⟩,⟨⟨Z1032,Z5980,Z1032,Z1032⟩,⟨Z2256,(R (R Z7806 u101 101) u116 116),Z2256,Z2256⟩,Z3569,(R (R (R Z5142 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5419 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 Z1546 126),(R Z6488 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2659,Z3879⟩,⟨⟨(R u65 Z418 65),(R (R Z5562 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1779,Z6858,Z1779,Z1779⟩,(R u121 Z2954 121),(R (R Z4853 u76 76) u102 102)⟩,⟨⟨Z703,(R Z5742 u102 102),Z703,Z703⟩,⟨Z2030,(R Z7274 u75 75),Z2030,Z2030⟩,Z3321,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩,⟨⟨Z1112,Z6048,Z1112,Z1112⟩,Z2320,Z3619,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5446 u91 91) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6608 u101 101),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2732,Z4583⟩,⟨⟨(R Z491 u90 90),(R Z5626 u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1824,Z6894,Z1824,Z1824⟩,(R u57 Z3029 57),(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z5777,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z2149,Z7469,Z2149,Z2149⟩,Z3385,(R (R (R Z5100 u20 20) u84 84) u91 91)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6168,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R u48 (R u47 Z2405 47) 48),Z3708,(R (R Z5192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5469 u91 91) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u1 Z1677 1),Z6741,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2825,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩,⟨⟨(R Z569 u28 28),Z5671,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1849,(R Z7049 u75 75),Z1849,Z1849⟩,(R Z3120 u128 128),(R (R Z4920 u20 20) u84 84)⟩,⟨⟨(R u26 Z869 26),(R Z5816 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z2188,(R Z7737 u28 28),Z2188,Z2188⟩,Z3500,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u121 Z1280 121),Z6252,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2509 57),Z3795,(R Z5239 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5279 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1461,(R Z6412 u28 28),Z1461,Z1461⟩,(R Z2612 u116 116),Z3861⟩,⟨⟨(R u7 Z338 7),Z5519,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1746,(R Z6796 u28 28),Z1746,Z1746⟩,(R u57 Z2939 57),(R Z4820 u76 76)⟩,⟨⟨(R Z678 u30 30),(R Z5715 u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1945,(R (R Z7200 u75 75) u116 116),Z1945,Z1945⟩,(R u47 Z3228 47),(R Z5023 u107 107)⟩,⟨⟨(R u87 Z1051 87),Z5996,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u48 Z2261 48),(R Z7828 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3575,(R (R (R Z5147 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5426 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1560,Z6516,Z1560,Z1560⟩,(R Z2663 u116 116),(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z440,(R Z5577 u117 117),Z440,Z440⟩,⟨Z1790,(R Z6869 u101 101),Z1790,Z1790⟩,(R u121 Z2958 121),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u7 Z716 7),(R (R Z5749 u102 102) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,(R Z7354 u28 28),Z2083,Z2083⟩,Z3326,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1123,(R Z6063 u28 28),Z1123,Z1123⟩,(R u62 Z2356 62),Z3642,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5452 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1637,(R (R Z6668 u101 101) u116 116),Z1637,Z1637⟩,Z2741,Z4701⟩,⟨⟨Z515,(R Z5639 u117 117),Z515,Z515⟩,⟨Z1828,(R Z6899 u116 116),Z1828,Z1828⟩,(R u57 Z3034 57),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z5790 u107 107) u109 109),Z811,Z811⟩,⟨(R Z2159 u58 58),(R (R Z7529 u28 28) u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3422,(R (R (R Z5106 u20 20) u84 84) u107 107)⟩,⟨⟨Z1182,(R Z6188 u75 75),Z1182,Z1182⟩,(R u48 (R u47 Z2409 47) 48),Z3715,(R (R Z5213 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5475 u91 91) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1695 65),(R Z6749 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2842,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩,⟨⟨Z620,(R Z5678 u107 107),Z620,Z620⟩,⟨Z1857,Z7075,Z1857,Z1857⟩,(R u62 (R u57 Z3129 57) 62),(R Z4954 u91 91)⟩,⟨⟨Z909,(R Z5830 u109 109),Z909,Z909⟩,⟨(R u48 Z2243 48),(R (R Z7746 u28 28) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3517,(R (R (R Z5127 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6292,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2541 121),Z3805,(R Z5250 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5287 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1495,Z6452,Z1495,Z1495⟩,Z2620,Z3866⟩,⟨⟨(R u7 Z342 7),(R (R Z5538 u102 102) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1758,(R Z6840 u28 28),Z1758,Z1758⟩,(R u57 Z2943 57),(R Z4836 u76 76)⟩,⟨⟨Z689,(R (R (R Z5721 u102 102) u107 107) u117 117),Z689,Z689⟩,⟨(R u7 Z1984 7),(R Z7244 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3258 u111 111) u128 128),(R Z5053 u117 117)⟩,⟨⟨Z1077,Z6012,Z1077,Z1077⟩,(R (R (R Z2290 u76 76) u107 107) u112 112),Z3594,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5431 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1579 u23 23),(R Z6554 u28 28),(R Z1579 u23 23),(R Z1579 u23 23)⟩,Z2669,(R (R Z4181 u20 20) u84 84)⟩,⟨⟨(R u26 Z459 26),(R Z5587 u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6886,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u121 Z2964 121),(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5757 u107 107) u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u57 Z2093 57),(R Z7390 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3351,(R (R (R Z5090 u20 20) u84 84) u91 91)⟩,⟨⟨Z1127,Z6108,Z1127,Z1127⟩,(R u62 (R u48 Z2364 48) 62),Z3656,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R Z5458 u91 91) u102 102),Z141,Z141⟩,⟨(R Z1654 u128 128),Z6713,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u62 Z2780 62),(R Z4745 u76 76)⟩,⟨⟨Z550,(R (R Z5655 u102 102) u109 109),Z550,Z550⟩,⟨Z1833,(R Z6936 u28 28),Z1833,Z1833⟩,Z3071,(R (R (R Z4910 u20 20) u84 84) u102 102)⟩,⟨⟨(R u65 Z840 65),(R (R Z5795 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2164,(R (R Z7595 u28 28) u116 116),Z2164,Z2164⟩,Z3433,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R Z6208 u75 75),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,(R u47 Z2427 47),Z3754,(R Z5224 u102 102)⟩⟩,⟨⟨⟨Z263,(R (R (R Z5484 u91 91) u109 109) u117 117),Z263,Z263⟩,⟨Z1713,(R Z6760 u75 75),Z1713,Z1713⟩,(R u120 Z2856 120),(R (R Z4773 u76 76) u102 102)⟩,⟨⟨Z631,(R Z5685 u109 109),Z631,Z631⟩,⟨(R Z1867 u116 116),(R Z7085 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4961 u91 91)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5837 u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u48 Z2248 48),(R (R Z7754 u28 28) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3545,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1358,Z6316,Z1358,Z1358⟩,(R Z2556 u117 117),Z3823,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5299 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1535 126),Z6468,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2632,Z3875⟩,⟨⟨(R u1 Z396 1),(R Z5553 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1763 u102 102),(R Z6844 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z2947 57),(R Z4847 u76 76)⟩,⟨⟨Z696,(R (R (R Z5728 u102 102) u109 109) u117 117),Z696,Z696⟩,⟨(R u7 Z1993 7),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3317,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z1088,Z6031,Z1088,Z1088⟩,(R u47 Z2299 47),Z3613,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5441 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1594 87),(R Z6580 u101 101),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R (R Z2689 u20 20) u56 56),(R (R Z4327 u91 91) u102 102)⟩,⟨⟨Z484,(R Z5602 u102 102),Z484,Z484⟩,⟨Z1820,Z6890,Z1820,Z1820⟩,(R u57 Z3019 57),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u48 Z771 48),(R Z5763 u109 109),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z7448 u28 28),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3375,(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6128,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,(R u126 Z2393 126),Z3677,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5463 u91 91) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1659,(R Z6731 u75 75),Z1659,Z1659⟩,(R u62 Z2792 62),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩,⟨⟨Z557,(R Z5661 u102 102),Z557,Z557⟩,⟨Z1839,(R Z6993 u28 28),Z1839,Z1839⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5807 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2183,(R Z7693 u28 28),Z2183,Z2183⟩,Z3454,(R (R (R Z5116 u20 20) u84 84) u102 102)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6236,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u48 (R u47 Z2463 47) 48),Z3776,Z5234⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5495 u91 91) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1725,Z6771,Z1725,Z1725⟩,(R u120 Z2914 120),(R Z4779 u76 76)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5696,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1885,(R Z7129 u28 28),Z1885,Z1885⟩,(R u126 Z3197 126),Z4989⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5960,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2252,(R Z7765 u28 28),Z2252,Z2252⟩,Z3563,(R (R Z5137 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),Z6356,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2581 u58 58),Z3833,(R (R Z5264 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5273 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z6400,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,(R Z2608 u116 116),Z3858⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5505 u91 91) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1736,Z6788,Z1736,Z1736⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z4807 u76 76) u91 91)⟩,⟨⟨Z657,(R (R Z5709 u102 102) u109 109),Z657,Z657⟩,⟨Z1925,(R Z7195 u75 75),Z1925,Z1925⟩,(R u126 Z3209 126),(R Z5010 u102 102)⟩,⟨⟨(R Z1044 u23 23),Z5984,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2258,(R Z7810 u116 116),Z2258,Z2258⟩,Z3570,(R (R (R Z5143 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5420 u91 91) u102 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1553,Z6492,Z1553,Z1553⟩,(R Z2660 u116 116),Z3880⟩,⟨⟨(R u65 Z430 65),(R Z5564 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1787,(R Z6861 u116 116),Z1787,Z1787⟩,(R u121 Z2955 121),(R (R Z4854 u76 76) u102 102)⟩,⟨⟨Z704,(R Z5745 u102 102),Z704,Z704⟩,⟨(R u48 Z2041 48),(R (R Z7279 u75 75) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3322,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1113,Z6052,Z1113,Z1113⟩,Z2348,Z3620,(R (R (R Z5164 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5448 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6632 u101 101),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2735,(R Z4603 u107 107)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5627 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1825,(R Z6895 u101 101),Z1825,Z1825⟩,(R u57 Z3031 57),(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z5784 u117 117),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z2151,(R Z7472 u116 116),Z2151,Z2151⟩,Z3386,(R (R (R Z5101 u20 20) u84 84) u91 91)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z6172 u75 75),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R u48 (R u47 Z2406 47) 48),Z3710,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5471 u91 91),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u1 Z1678 1),Z6743,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2836,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩,⟨⟨(R Z571 u28 28),(R (R Z5672 u107 107) u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1851,(R (R Z7051 u75 75) u116 116),Z1851,Z1851⟩,(R (R Z3123 u116 116) u128 128),(R Z4928 u107 107)⟩,⟨⟨(R u26 Z882 26),(R (R Z5824 u109 109) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u47 Z2202 47),(R (R Z7739 u28 28) u116 116),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3501,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z6260,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u57 Z2512 57),Z3799,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5281 u107 107) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1464,Z6416,Z1464,Z1464⟩,Z2613,Z3862⟩,⟨⟨(R u7 Z339 7),Z5530,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1752,Z6825,Z1752,Z1752⟩,(R u57 Z2940 57),(R Z4828 u76 76)⟩,⟨⟨Z679,(R Z5716 u102 102),Z679,Z679⟩,⟨Z1948,(R (R Z7205 u28 28) u75 75),Z1948,Z1948⟩,(R u47 Z3230 47),(R Z5028 u107 107)⟩,⟨⟨Z1054,Z6000,Z1054,Z1054⟩,⟨Z2262,(R (R Z7835 u101 101) u116 116),Z2262,Z2262⟩,Z3579,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5427 u91 91) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1563,Z6532,Z1563,Z1563⟩,(R Z2664 u116 116),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u26 Z450 26),(R Z5582 u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z6872 u101 101) u116 116),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u121 Z2961 121),(R Z4863 u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5752 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2086 57),(R Z7357 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3337,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1124,(R Z6080 u101 101),Z1124,Z1124⟩,(R u62 Z2358 62),Z3645,(R (R (R Z5170 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5453 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1638,(R Z6672 u101 101),Z1638,Z1638⟩,Z2744,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩,⟨⟨Z519,Z5652,Z519,Z519⟩,⟨Z1830,Z6900,Z1830,Z1830⟩,(R u121 Z3045 121),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z5791 u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2160 u58 58),Z7584,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3425,(R (R (R Z5107 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R Z6192 u75 75),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R u48 (R u47 Z2411 47) 48),Z3733,(R (R Z5218 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1700 65),(R (R Z6754 u28 28) u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2848 u23 23) u56 56),(R (R (R Z4767 u20 20) u76 76) u84 84)⟩,⟨⟨Z621,(R Z5679 u107 107),Z621,Z621⟩,⟨Z1859,Z7077,Z1859,Z1859⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4955 u91 91) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5831 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2244,(R Z7749 u28 28),Z2244,Z2244⟩,Z3519,(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6304,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),Z3806,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5288 u109 109) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1496,(R Z6456 u28 28),Z1496,Z1496⟩,Z2622,Z3868⟩,⟨⟨(R u7 Z344 7),(R Z5540 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1759 u102 102),(R Z6841 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z2944 57),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z691,(R (R Z5723 u102 102) u107 107),Z691,Z691⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z7248 u28 28) u75 75),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,(R Z3259 u128 128),(R (R (R Z5058 u20 20) u84 84) u91 91)⟩,⟨⟨Z1079,Z6016,Z1079,Z1079⟩,(R (R (R Z2291 u76 76) u107 107) u112 112),Z3596,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5432 u91 91) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1581 87),(R Z6568 u28 28),(R u87 Z1581 87),(R u87 Z1581 87)⟩,Z2674,(R Z4321 u91 91)⟩,⟨⟨(R u26 Z460 26),Z5588,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6887,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z5759 u107 107),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u57 Z2095 57),(R Z7434 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102)⟩,⟨⟨Z1128,Z6112,Z1128,Z1128⟩,(R u62 Z2365 62),Z3663,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5459 u91 91) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1655 u128 128),Z6715,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u62 Z2781 62),(R Z4749 u76 76)⟩,⟨⟨Z551,(R Z5657 u102 102),Z551,Z551⟩,⟨Z1834,Z6939,Z1834,Z1834⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5803 u107 107) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2173,Z7639,Z2173,Z2173⟩,Z3437,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),(R (R Z6212 u75 75) u101 101),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,(R u48 (R u47 Z2455 47) 48),Z3756,(R Z5227 u109 109)⟩⟩,⟨⟨⟨Z267,(R (R Z5486 u91 91) u109 109),Z267,Z267⟩,⟨Z1717,(R (R Z6762 u75 75) u116 116),Z1717,Z1717⟩,(R u120 (R u87 Z2858 87) 120),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5686 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1868 u116 116),Z7114,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u62 Z3181 62),(R Z4971 u109 109)⟩,⟨⟨(R Z915 u90 90),(R Z5858 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u48 Z2249 48),(R (R Z7755 u28 28) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3546,(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1359,(R Z6328 u101 101),Z1359,Z1359⟩,Z2560,Z3824,(R Z5258 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u126 Z1536 126),(R Z6472 u101 101),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2652,Z3876⟩,⟨⟨(R u1 Z398 1),(R Z5557 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1764 u102 102),(R (R Z6846 u28 28) u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4849 u76 76) u102 102)⟩,⟨⟨Z699,(R (R Z5730 u102 102) u109 109),Z699,Z699⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z7261 u75 75),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3318,(R (R (R Z5062 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z1101 u30 30),Z6032,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u47 Z2306 47),Z3614,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5443 u91 91) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1602 u79 79) u91 91),Z6584,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,(R Z2690 u20 20),Z4505⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5609 u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1821,(R Z6891 u28 28),Z1821,Z1821⟩,(R u57 Z3020 57),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u48 Z774 48),(R (R Z5764 u109 109) u117 117),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z2136,(R Z7449 u28 28),Z2136,Z2136⟩,Z3380,(R (R (R Z5096 u20 20) u84 84) u91 91)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6136,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,(R (R (R Z2396 u102 102) u109 109) u112 112),Z3691,(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5464 u91 91) u107 107),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u1 Z1663 1),Z6732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u120 Z2809 120) 126),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102)⟩,⟨⟨Z559,(R Z5664 u109 109),Z559,Z559⟩,⟨Z1845,(R Z7038 u75 75),Z1845,Z1845⟩,Z3107,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5809 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2185,Z7701,Z2185,Z2185⟩,Z3472,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6240,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u48 Z2472 48),Z3778,Z5235⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5498 u91 91),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1726,Z6774,Z1726,Z1726⟩,(R u120 Z2920 120),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5698 u117 117),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1888,(R Z7130 u28 28),Z1888,Z1888⟩,(R u126 Z3198 126),(R Z4991 u102 102)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5964 u75 75),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u48 Z2253 48),Z7799,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3564,(R (R (R Z5138 u20 20) u84 84) u102 102)⟩,⟨⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z6360,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,(R Z2582 u58 58),Z3835,(R Z5266 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5275,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6404,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2610 u116 116),Z3859⟩,⟨⟨(R u7 Z335 7),(R Z5508 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1740,Z6789,Z1740,Z1740⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z4808 u76 76) u91 91)⟩,⟨⟨Z661,(R Z5711 u102 102),Z661,Z661⟩,⟨Z1931,(R Z7197 u75 75),Z1931,Z1931⟩,(R (R u126 Z3210 126) u128 128),(R Z5011 u102 102)⟩,⟨⟨(R Z1046 u23 23),Z5988,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u48 Z2259 48),(R Z7813 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3572,(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5423 u91 91) u109 109),Z35,Z35⟩,⟨Z1554,Z6500,Z1554,Z1554⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨(R u65 Z431 65),(R Z5565 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,Z6864,Z1788,Z1788⟩,(R u121 Z2956 121),(R (R Z4857 u76 76) u102 102)⟩,⟨⟨(R u7 Z710 7),(R Z5746 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2053 u56 56),Z7300,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3323,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1114,Z6056,Z1114,Z1114⟩,(R u62 (R u48 Z2351 48) 62),Z3632,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5449 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2738,(R Z4641 u109 109)⟩,⟨⟨Z503,(R (R Z5628 u109 109) u117 117),Z503,Z503⟩,⟨Z1826,Z6896,Z1826,Z1826⟩,(R u57 Z3032 57),(R Z4889 u76 76)⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R Z5785 u117 117),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨Z2154,(R Z7481 u116 116),Z2154,Z2154⟩,Z3388,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z6176 u75 75),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R u48 (R u47 Z2407 47) 48),Z3712,(R (R Z5211 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5472 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1689 65),Z6744,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2837,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩,⟨⟨Z599,(R Z5674 u107 107),Z599,Z599⟩,⟨Z1853,Z7061,Z1853,Z1853⟩,Z3124,Z4936⟩,⟨⟨(R Z887 u20 20),(R Z5827 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u47 Z2207 47),(R (R Z7742 u28 28) u101 101),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3505,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6272 u101 101),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2518 57),Z3800,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5283 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1469 u30 30),(R Z6428 u101 101),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2617,Z3863⟩,⟨⟨(R u7 Z340 7),(R (R Z5534 u102 102) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1753,Z6835,Z1753,Z1753⟩,(R u57 Z2941 57),(R (R Z4830 u76 76) u109 109)⟩,⟨⟨Z680,(R (R (R Z5717 u102 102) u107 107) u109 109),Z680,Z680⟩,⟨Z1949,(R Z7211 u75 75),Z1949,Z1949⟩,(R u47 Z3231 47),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6004,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2282,Z3589,(R (R (R Z5149 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5429 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1566,(R Z6536 u28 28),Z1566,Z1566⟩,Z2665,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨(R u26 Z452 26),(R Z5583 u117 117),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6876 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2962 121),(R Z4866 u76 76)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5753 u107 107) u109 109),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u57 Z2089 57),Z7372,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3339,(R (R (R Z5088 u20 20) u84 84) u91 91)⟩,⟨⟨Z1125,Z6100,Z1125,Z1125⟩,(R u62 (R u48 Z2360 48) 62),Z3649,(R (R (R Z5171 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5454 u91 91) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1644,(R Z6695 u116 116),Z1644,Z1644⟩,Z2772,(R (R Z4736 u76 76) u91 91)⟩,⟨⟨Z547,(R Z5653 u102 102),Z547,Z547⟩,⟨Z1831,(R Z6913 u75 75),Z1831,Z1831⟩,(R u121 Z3046 121),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2161 u58 58),(R Z7588 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3427,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R Z6196 u28 28) u75 75),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,(R u47 Z2413 47),Z3739,(R Z5220 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z5479 u91 91) u107 107),Z247,Z247⟩,⟨(R u65 Z1701 65),(R Z6757 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2850 u23 23) u56 56),(R Z4770 u76 76)⟩,⟨⟨Z623,(R Z5681 u109 109),Z623,Z623⟩,⟨Z1862,Z7078,Z1862,Z1862⟩,(R u62 (R u57 Z3131 57) 62),(R Z4956 u91 91)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5833 u109 109) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2245,(R Z7750 u28 28),Z2245,Z2245⟩,Z3531,(R (R (R Z5129 u20 20) u84 84) u107 107)⟩,⟨⟨Z1352,Z6308,Z1352,Z1352⟩,(R u121 Z2547 121),Z3818,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5290 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1498,Z6460,Z1498,Z1498⟩,Z2623,Z3873⟩,⟨⟨Z387,(R Z5543 u109 109),Z387,Z387⟩,⟨(R Z1760 u102 102),(R (R Z6842 u28 28) u101 101),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z2945 57),(R (R Z4841 u76 76) u109 109)⟩,⟨⟨Z692,(R (R Z5724 u102 102) u107 107),Z692,Z692⟩,⟨(R u7 Z1990 7),(R (R Z7249 u28 28) u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3260 u111 111) u128 128),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z1080,(R Z6024 u116 116),Z1080,Z1080⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z3609,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5435 u91 91) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1583,Z6572,Z1583,Z1583⟩,Z2680,(R Z4323 u91 91)⟩,⟨⟨Z462,Z5592,Z462,Z462⟩,⟨Z1818,Z6888,Z1818,Z1818⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z758,(R Z5760 u107 107),Z758,Z758⟩,⟨(R u121 Z2117 121),(R Z7445 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357,(R (R (R Z5092 u20 20) u84 84) u91 91)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6120,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,(R u62 Z2367 62),Z3671,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5460 u91 91) u102 102) u117 117),Z163,Z163⟩,⟨(R Z1656 u128 128),Z6716,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u62 Z2789 62),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91)⟩,⟨⟨Z553,(R Z5658 u102 102),Z553,Z553⟩,⟨Z1837,(R Z6949 u28 28),Z1837,Z1837⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4912 u20 20) u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5805 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2175,(R Z7648 u28 28),Z2175,Z2175⟩,Z3443,(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u120 Z1223 120),(R Z6220 u75 75),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u48 (R u47 Z2458 47) 48),Z3762,(R Z5231 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5487 u91 91) u109 109),Z268,Z268⟩,⟨Z1723,Z6764,Z1723,Z1723⟩,(R u120 (R u87 Z2860 87) 120),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5693,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1874,Z7124,Z1874,Z1874⟩,(R u62 Z3182 62),(R Z4983 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5859 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2250,(R (R Z7761 u28 28) u116 116),Z2250,Z2250⟩,Z3547,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩,⟨⟨Z1360,Z6348,Z1360,Z1360⟩,Z2572,Z3825,(R (R Z5260 u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5308 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u126 Z1541 126),Z6476,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2655,Z3877⟩,⟨⟨(R u1 Z404 1),(R Z5560 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,(R u121 Z2949 121),(R (R (R Z4850 u76 76) u102 102) u107 107)⟩,⟨⟨Z700,(R (R Z5731 u102 102) u109 109),Z700,Z700⟩,⟨(R u7 Z1996 7),(R Z7267 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3319,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z1102 u30 30),Z6040,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u47 Z2308 47),Z3615,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5444 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1606,(R Z6596 u116 116),Z1606,Z1606⟩,Z2723,Z4507⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5617 u107 107) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1822,Z6892,Z1822,Z1822⟩,(R u57 Z3021 57),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨(R u48 Z777 48),(R Z5766 u109 109),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z2145,(R (R Z7451 u28 28) u116 116),Z2145,Z2145⟩,Z3382,(R (R (R Z5097 u20 20) u84 84) u91 91)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z6144,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R u48 (R u47 Z2402 47) 48),Z3696,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z5465 u91 91) u109 109),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u1 Z1666 1),Z6733,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩,⟨⟨Z561,(R Z5668 u117 117),Z561,Z561⟩,⟨Z1846,(R (R Z7043 u28 28) u75 75),Z1846,Z1846⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4917 u20 20) u84 84) u117 117)⟩,⟨⟨Z859,(R (R Z5812 u107 107) u117 117),Z859,Z859⟩,⟨Z2186,(R Z7733 u28 28),Z2186,Z2186⟩,Z3495,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨(R u57 Z1248 57),Z6244,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u48 Z2480 48) u64 64),Z3780,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5501 u91 91),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1729,(R Z6777 u116 116),Z1729,Z1729⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R (R Z4802 u76 76) u91 91) u102 102)⟩,⟨⟨Z652,(R Z5703 u117 117),Z652,Z652⟩,⟨Z1893,(R Z7132 u28 28),Z1893,Z1893⟩,(R u126 Z3199 126),(R Z5002 u102 102)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5968,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u48 Z2254 48),(R Z7801 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3566,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107)⟩,⟨⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6363 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2585 u58 58),Z3837,(R Z5267 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5277 u107 107) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1447,Z6408,Z1447,Z1447⟩,Z2611,Z3860⟩,⟨⟨(R u7 Z337 7),(R Z5513 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1741,(R Z6791 u116 116),Z1741,Z1741⟩,(R u57 Z2938 57),(R (R (R Z4809 u76 76) u91 91) u117 117)⟩,⟨⟨Z663,(R (R Z5713 u102 102) u117 117),Z663,Z663⟩,⟨Z1937,(R Z7198 u75 75),Z1937,Z1937⟩,Z3211,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R Z1049 u23 23),(R Z5992 u28 28),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u48 Z2260 48),(R Z7825 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3574,(R (R (R Z5146 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5425 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1557,(R Z6512 u101 101),Z1557,Z1557⟩,(R Z2662 u116 116),Z3882⟩,⟨⟨(R Z436 u75 75),(R Z5573 u117 117),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1789,(R Z6867 u116 116),Z1789,Z1789⟩,(R u121 Z2957 121),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5748 u102 102) u117 117),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z7349,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩,Z3324,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨Z1121,Z6060,Z1121,Z1121⟩,(R u62 Z2354 62),Z3633,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5450 u91 91) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1634,(R Z6656 u101 101),Z1634,Z1634⟩,Z2740,(R Z4643 u109 109)⟩,⟨⟨Z514,(R Z5631 u109 109),Z514,Z514⟩,⟨Z1827,Z6897,Z1827,Z1827⟩,(R u57 Z3033 57),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z5788,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R Z2157 u58 58),(R Z7527 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3417,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z6184 u75 75),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,(R u48 (R u47 Z2408 47) 48),Z3713,(R Z5212 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1694 65),(R Z6746 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2839,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩,⟨⟨Z609,(R (R Z5676 u107 107) u117 117),Z609,Z609⟩,⟨Z1855,(R Z7072 u28 28),Z1855,Z1855⟩,(R u62 (R u57 Z3125 57) 62),(R Z4953 u91 91)⟩,⟨⟨Z897,(R (R Z5828 u109 109) u117 117),Z897,Z897⟩,⟨Z2242,(R Z7744 u28 28),Z2242,Z2242⟩,Z3506,(R (R Z5126 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6288 u116 116),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3801,(R Z5247 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5284 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1472 u30 30),Z6448,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2619,Z3864⟩,⟨⟨(R u7 Z341 7),(R Z5536 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1754,(R Z6839 u28 28),Z1754,Z1754⟩,(R u57 Z2942 57),(R Z4832 u76 76)⟩,⟨⟨Z683,(R (R Z5719 u102 102) u107 107),Z683,Z683⟩,⟨Z1950,(R Z7234 u75 75),Z1950,Z1950⟩,(R Z3233 u64 64),(R Z5047 u117 117)⟩,⟨⟨Z1076,(R Z6008 u101 101),Z1076,Z1076⟩,(R (R Z2289 u107 107) u112 112),Z3591,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5430 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1574 u23 23),(R (R Z6548 u28 28) u101 101),(R Z1574 u23 23),(R Z1574 u23 23)⟩,Z2668,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩,⟨⟨(R u26 Z456 26),Z5586,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6884 u75 75),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2963 121),(R Z4867 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5755 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2091 57),(R Z7375 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3341,(R (R (R Z5089 u20 20) u84 84) u91 91)⟩,⟨⟨Z1126,(R Z6104 u75 75),Z1126,Z1126⟩,(R u62 (R u48 Z2362 48) 62),Z3651,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5456 u91 91) u102 102) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1649,(R Z6712 u116 116),Z1649,Z1649⟩,(R u62 Z2777 62),(R Z4741 u76 76)⟩,⟨⟨Z548,(R (R Z5654 u102 102) u107 107),Z548,Z548⟩,⟨Z1832,Z6925,Z1832,Z1832⟩,(R u121 Z3055 121),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5794 u107 107) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2162 u58 58),(R Z7593 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3428,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R Z6200 u75 75),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,(R u47 Z2415 47),Z3753,(R Z5221 u91 91)⟩⟩,⟨⟨⟨Z262,(R (R Z5480 u91 91) u107 107),Z262,Z262⟩,⟨Z1712,(R Z6759 u75 75),Z1712,Z1712⟩,(R Z2851 u23 23),(R Z4772 u76 76)⟩,⟨⟨Z625,(R (R Z5683 u109 109) u117 117),Z625,Z625⟩,⟨(R Z1865 u116 116),(R Z7080 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R Z913 u84 84),(R (R Z5834 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u48 Z2247 48),(R (R Z7752 u28 28) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3534,(R (R (R Z5130 u20 20) u84 84) u109 109)⟩,⟨⟨Z1353,(R Z6311 u28 28),Z1353,Z1353⟩,(R u121 Z2548 121),Z3821,(R Z5254 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5291 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1530 126),Z6464,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2629,Z3874⟩,⟨⟨(R u1 Z392 1),(R (R Z5551 u107 107) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1761 u102 102),(R Z6843 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z2946 57),(R Z4843 u76 76)⟩,⟨⟨Z693,(R (R Z5726 u102 102) u109 109),Z693,Z693⟩,⟨(R u47 (R u7 Z1992 7) 47),(R (R Z7252 u28 28) u75 75),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,(R (R Z3261 u111 111) u128 128),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1082,Z6028,Z1082,Z1082⟩,(R u47 Z2297 47),Z3610,(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5439 u91 91) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1588 87),Z6576,(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R Z2687 u56 56),(R (R Z4325 u91 91) u102 102)⟩,⟨⟨Z473,(R (R Z5600 u102 102) u109 109),Z473,Z473⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z770,(R Z5762 u109 109),Z770,Z770⟩,⟨(R u121 Z2119 121),(R Z7446 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6124,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,(R u62 Z2368 62),Z3675,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5462 u91 91) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1658 u128 128),Z6727,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u62 Z2790 62),(R (R (R Z4755 u20 20) u76 76) u84 84)⟩,⟨⟨Z555,(R (R Z5659 u102 102) u117 117),Z555,Z555⟩,⟨Z1838,(R Z6992 u28 28),Z1838,Z1838⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4913 u20 20) u84 84) u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z5806 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2177,(R Z7688 u28 28),Z2177,Z2177⟩,Z3445,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨Z1235,(R Z6232 u75 75),Z1235,Z1235⟩,(R u48 (R u47 Z2459 47) 48),Z3763,Z5233⟩⟩,⟨⟨⟨Z269,(R Z5494 u91 91),Z269,Z269⟩,⟨Z1724,(R Z6769 u28 28),Z1724,Z1724⟩,(R u87 Z2869 87),(R Z4778 u76 76)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5694 u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1879,(R Z7128 u28 28),Z1879,Z1879⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z4985⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5956,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2251,(R (R Z7764 u28 28) u116 116),Z2251,Z2251⟩,Z3548,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R Z1363 u28 28),Z6352,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2576,Z3830,(R Z5262 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5309 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 Z1542 126),Z6480,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2657,Z3878⟩,⟨⟨(R u1 Z405 1),(R Z5561 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1773,(R Z6857 u101 101),Z1773,Z1773⟩,(R u121 Z2951 121),(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨Z702,(R (R Z5739 u102 102) u117 117),Z702,Z702⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z7268 u75 75),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3320,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z1103,Z6044,Z1103,Z1103⟩,(R u47 Z2310 47),Z3616,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5445 u91 91) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1614,Z6600,Z1614,Z1614⟩,Z2729,Z4581⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5619 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1823,Z6893,Z1823,Z1823⟩,(R u57 Z3022 57),(R (R Z4878 u76 76) u109 109)⟩,⟨⟨Z779,(R Z5767 u109 109),Z779,Z779⟩,⟨Z2147,Z7463,Z2147,Z2147⟩,Z3384,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z6148 u101 101),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R u48 (R u47 Z2404 47) 48),Z3707,(R (R (R Z5189 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5468 u91 91),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u1 Z1672 1),(R Z6738 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2816 126),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩,⟨⟨Z564,Z5670,Z564,Z564⟩,⟨Z1848,(R Z7048 u75 75),Z1848,Z1848⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z864,(R (R Z5813 u107 107) u117 117),Z864,Z864⟩,⟨Z2187,(R Z7734 u28 28),Z2187,Z2187⟩,Z3498,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨(R u121 Z1279 121),Z6248,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2507,Z3783,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5502 u91 91),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1730,(R Z6783 u28 28),Z1730,Z1730⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R (R Z4804 u76 76) u91 91) u107 107)⟩,⟨⟨Z653,Z5707,Z653,Z653⟩,⟨Z1895,(R Z7184 u75 75),Z1895,Z1895⟩,(R u126 Z3207 126),(R (R Z5003 u102 102) u107 107)⟩,⟨⟨Z1023,Z5972,Z1023,Z1023⟩,⟨(R u48 Z2255 48),(R Z7803 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3568,(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109)⟩,⟨⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z6368,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,Z2596,Z3840,(R Z5268 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18092 ok18092)
