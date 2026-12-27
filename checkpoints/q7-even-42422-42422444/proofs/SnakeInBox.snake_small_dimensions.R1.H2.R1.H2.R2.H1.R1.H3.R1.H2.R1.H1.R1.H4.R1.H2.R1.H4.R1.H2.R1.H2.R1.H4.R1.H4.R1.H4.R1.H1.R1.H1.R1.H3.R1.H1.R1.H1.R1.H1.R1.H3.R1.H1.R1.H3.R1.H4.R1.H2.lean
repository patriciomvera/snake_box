import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s21871 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633995059783214399540) (lf 155653) (lf 155653)) (node (lf 97318390292645) (lf 891817188951375880) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376087639) (lf 972891881472720976) (lf 6376087639) (lf 6376087639)) (lf 112155286831115)) (node (node (lf 3288473613) (lf 8634058111277509328950) (lf 3288473613) (lf 3288473613)) (node (lf 1531963) (lf 7674521155976508391444) (lf 1531963) (lf 1531963)) (lf 13282160193960349040712) (lf 1053942375476805656)) (node (node (lf 10404369013426299748362) (lf 8633995070778330677320) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 57729796874311) (lf 828750302701420570) (lf 57729796874311) (lf 57729796874311)) (lf 8121147447) (lf 6715425576528734748700)) (node (node (lf 55528894275619) (lf 1053962166686400598) (lf 55528894275619) (lf 55528894275619)) (node (lf 6107603027) (lf 104465954029606) (lf 6107603027) (lf 6107603027)) (lf 3162439) (lf 954857684640202796))) (node (node (node (lf 872488965) (lf 8634058110177997701172) (lf 872488965) (lf 872488965)) (node (lf 16174686381) (lf 5903624713299868942348) (lf 16174686381) (lf 16174686381)) (node (lf 7181492323) (lf 8191327260602071187536) (lf 7181492323) (lf 7181492323)) (lf 1080983764853276683)) (node (node (lf 10403111059) (lf 8412670162993851039802) (lf 10403111059) (lf 10403111059)) (node (lf 4362469408) (lf 7674593213570546450452) (lf 4362469408) (lf 4362469408)) (lf 129207784521898) (lf 131948912050200)) (node (node (lf 18143888187405) (lf 9150566955237920948296) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270217) (lf 8191291202118238208026) (lf 14564270217) (lf 14564270217)) (lf 16712130777) (lf 8412553052910864777244)) (node (node (lf 99517413499013) (lf 8634112174264247173210) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564368595) (lf 7969786166841337839658) (lf 14564368595) (lf 14564368595)) (lf 3342703) (lf 954857684774584364))) (node (node (node (lf 188423) (lf 918834384642506806) (lf 188423) (lf 188423)) (node (lf 6863008549520194945170) (lf 693631315408535564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6980149284) (lf 1035913683047514136)) (node (node (lf 117110136283283) (lf 981894675969933376) (lf 117110136283283) (lf 117110136283283)) (node (lf 14295867587) (lf 7969930269934786052116) (lf 14295867587) (lf 14295867587)) (lf 1974385) (lf 116554004594712)) (node (node (lf 1564833) (lf 1053954470104973388) (lf 1564833) (lf 1564833)) (node (lf 128657491845314) (lf 792721502327144480) (lf 128657491845314) (lf 128657491845314)) (lf 3211529) (lf 8412670146501176623132)) (node (node (lf 11879637129) (lf 5534689829625983565832) (lf 11879637129) (lf 11879637129)) (node (lf 5973401673) (lf 111063426596938) (lf 5973401673) (lf 5973401673)) (lf 981870486713761803) (lf 9150620983040286703660))) (node (node (node (lf 42334217805837) (lf 8486421108292781178934) (lf 42334217805837) (lf 42334217805837)) (node (lf 531454995955236886) (lf 8191120057635816423436) (lf 531454995955236886) (lf 531454995955236886)) (lf 1108016365720846534) (lf 1116987273641295896)) (node (node (lf 12282159251) (lf 128649974693952) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696379524) (lf 891813891356016662) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 974899) (lf 1035953265466703896)) (node (node (lf 1319068) (lf 1080980466318360660) (lf 1319068) (lf 1319068)) (node (lf 7449731147) (lf 8191291205416773091360) (lf 7449731147) (lf 7449731147)) (lf 3162395) (lf 7379508371979579588652)) (node (node (lf 129204227498147) (lf 828750301493461000) (lf 129204227498147) (lf 129204227498147)) (node (lf 16644776136) (lf 114361558171728) (lf 16644776136) (lf 16644776136)) (lf 1026919677798285323) (lf 98961818386484)))) (node (node (node (node (lf 286731) (lf 8043735278220454035508) (lf 286731) (lf 286731)) (node (lf 96768634470540) (lf 7674737322161552801800) (lf 96768634470540) (lf 96768634470540)) (node (lf 1827034) (lf 118760007336024) (lf 1827034) (lf 1827034)) (lf 128649974513675)) (node (node (lf 5435957257) (lf 9150611981338590085174) (lf 5435957257) (lf 5435957257)) (node (lf 32438948806682) (lf 7674539170375017906196) (lf 32438948806682) (lf 32438948806682)) (lf 61030076604459) (lf 102260353220632)) (node (node (lf 102814874558611) (lf 8043735289215570313288) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259986953) (lf 828753601236353050) (lf 57729259986953) (lf 57729259986953)) (lf 7986798647) (lf 810733700605444124)) (node (node (lf 11611185315) (lf 1053967664244621398) (lf 11611185315) (lf 11611185315)) (node (lf 14295916739) (lf 972878685722574886) (lf 14295916739) (lf 14295916739)) (lf 3293511) (lf 1080958476085624876))) (node (node (node (lf 2483134469) (lf 9150611980239078457396) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 7674512144379207122956) (lf 3959857203) (lf 3959857203)) (node (lf 15369789603) (lf 8781650092559614853200) (lf 15369789603) (lf 15369789603)) (lf 1117019159478976523)) (node (node (lf 14161240211) (lf 1053944574500323386) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 7674638249566820237332) (lf 1630403) (lf 1630403)) (lf 7584211047) (lf 109956934729752)) (node (node (lf 17594132365324) (lf 8634112164368642523208) (lf 17594132365324) (lf 17594132365324)) (node (lf 58829040083011) (lf 855774099891585056) (lf 58829040083011) (lf 58829040083011)) (lf 136905708208312) (lf 954848888547180572)) (node (node (lf 8412526040113556504708) (lf 9150639022727563657306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118761551708308) (lf 972881984525893674) (lf 118761551708308) (lf 118761551708308)) (lf 94560952975371) (lf 9150539918246993887276))) (node (node (node (lf 9739988966106397196292) (lf 1026920777310011446) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140413874196) (lf 7969714092754625363980) (lf 29140413874196) (lf 29140413874196)) (lf 61029942616135) (lf 810742494416699416)) (node (node (lf 117110136283269) (lf 1080976068271767616) (lf 117110136283269) (lf 117110136283269)) (node (lf 15369609417) (lf 8191327227616722354196) (lf 15369609417) (lf 15369609417)) (lf 62129454063665) (lf 1080980466318344216)) (node (node (lf 1826971) (lf 8634058123372137234508) (lf 1826971) (lf 1826971)) (node (lf 43985633099788) (lf 936849888300892192) (lf 43985633099788) (lf 43985633099788)) (lf 3326217) (lf 9150539909450900865052)) (node (node (lf 12416491657) (lf 7969660047360073564168) (lf 12416491657) (lf 12416491657)) (node (lf 5973385289) (lf 12752191592) (lf 5973385289) (lf 5973385289)) (lf 810742494416699403) (lf 7527091336166825705524))) (node (node (node (lf 95118293049477) (lf 8043735279319965663286) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505322663) (lf 972878683977744396) (lf 135802505322663) (lf 135802505322663)) (lf 1108016365720617126) (lf 1035926877187244056)) (node (node (lf 48929945346069) (lf 1053962166686400576) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630687899719) (lf 101165136936982) (lf 56630687899719) (lf 56630687899719)) (lf 64877763379250) (lf 1053968763756265496)) (node (node (lf 2886000675) (lf 9150566961834990714964) (lf 2886000675) (lf 2886000675)) (node (lf 1712209) (lf 972865487422292000) (lf 1712209) (lf 1712209)) (lf 3195173) (lf 8855247897879028072492)) (node (node (lf 128654404575394) (lf 7969714090555602108424) (lf 128654404575394) (lf 128654404575394)) (node (lf 51683154083914) (lf 1071975470918910040) (lf 51683154083914) (lf 51683154083914)) (lf 100059853537291) (lf 1080962874132135988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855392017465150701620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 7969930263337716285448) (lf 3288719399) (lf 3288719399)) (node (lf 5973352481) (lf 8191291226307494019142) (lf 5973352481) (lf 5973352481)) (lf 1035940071326973963)) (node (node (lf 1543675923) (lf 8855491097756464660534) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454634) (lf 7674566191972782178324) (lf 104466155454634) (lf 104466155454634)) (lf 58830449360938) (lf 1080966172666970136)) (node (node (lf 14698111123) (lf 981894675970048072) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745161) (lf 7674638252865355120666) (lf 57730333745161) (lf 57730333745161)) (lf 16577781943) (lf 819740898383806492)) (node (node (lf 125905692565667) (lf 1080990361923141718) (lf 125905692565667) (lf 125905692565667)) (node (lf 981901281160872082) (lf 891817190964641830) (lf 981901281160872082) (lf 981901281160872082)) (lf 3318163) (lf 9150485875051465343020))) (node (node (node (lf 1122437) (lf 9150639001836842729524) (lf 1122437) (lf 1122437)) (node (lf 12550840499) (lf 6125012663782550487052) (lf 12550840499) (lf 12550840499)) (lf 15772442819) (lf 819740897712504856)) (node (node (lf 29139004497941) (lf 8634112156672061128762) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 936849887495585812) (lf 13624729795) (lf 13624729795)) (lf 7449927759) (lf 1053952271081603096)) (node (node (lf 88521223348365) (lf 9150639012831959007304) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385788735498) (lf 7969741125347505913888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 901214) (lf 1053928081825726492)) (node (node (lf 15503515811) (lf 8855491123045232099428) (lf 15503515811) (lf 15503515811)) (node (lf 52232641470487) (lf 104465954111536) (lf 52232641470487) (lf 52232641470487)) (lf 126450682494987) (lf 1080958476085805100))) (node (node (node (lf 9740205143287027277830) (lf 1116992771199598646) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101167217918116) (lf 828753600296828940) (lf 101167217918116) (lf 101167217918116)) (lf 61029808136231) (lf 900814488306286616)) (node (node (lf 954862087049461892) (lf 1026937269984591936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15369576581) (lf 855771900197208086) (lf 15369576581) (lf 15369576581)) (lf 62129386946608) (lf 126450683002904)) (node (node (lf 999903581619568790) (lf 9150621000632472748108) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 114912724082829) (lf 1071957877122252832) (lf 114912724082829) (lf 114912724082829)) (lf 3244303) (lf 1080949679992782876)) (node (node (lf 96768164659336) (lf 855766401699463176) (lf 96768164659336) (lf 96768164659336)) (node (lf 8120901705) (lf 999907981276201030) (lf 8120901705) (lf 8120901705)) (lf 981879282806915083) (lf 8412535051706494795828))) (node (node (node (lf 112161729912964) (lf 8855392018564662329398) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076626847213796245654) (lf 999903580276899852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731273498697) (lf 837769590141796376)) (node (node (lf 18143619751945) (lf 1117018059967332416) (lf 18143619751945) (lf 18143619751945)) (node (lf 127007083520195) (lf 999903580947988502) (lf 127007083520195) (lf 127007083520195)) (lf 1859795) (lf 1117021358502264856)) (node (node (lf 15235063971) (lf 8634112170965712289876) (lf 15235063971) (lf 15235063971)) (node (lf 7583965257) (lf 1071944679627227168) (lf 7583965257) (lf 7583965257)) (lf 3227943) (lf 819749695953223724)) (node (node (lf 1417261) (lf 828753600028393480) (lf 1417261) (lf 1417261)) (node (lf 122610245001371) (lf 909835989131280454) (lf 122610245001371) (lf 122610245001371)) (lf 918836583665713163) (lf 900818887292551220)))) (node (node (node (node (lf 1335443) (lf 1035926877187522612) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 972852293282758664) (lf 1450033) (lf 1450033)) (node (lf 5906235424) (lf 999907975907491910) (lf 5906235424) (lf 5906235424)) (lf 119852807929867)) (node (node (lf 10134659219) (lf 1116994970222854202) (lf 10134659219) (lf 10134659219)) (node (lf 12819325111) (lf 8781370836397368541204) (lf 12819325111) (lf 12819325111)) (lf 129207851638955) (lf 5771886616)) (node (node (lf 1286173) (lf 1080973869248593992) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 972878684917268506) (lf 114912455614601) (lf 114912455614601)) (lf 66528373178456) (lf 8633895967397272535068)) (node (node (lf 15369347237) (lf 1117024657037197398) (lf 15369347237) (lf 15369347237)) (node (lf 48384216547348) (lf 8191246172719034187814) (lf 48384216547348) (lf 48384216547348)) (lf 3342697) (lf 8486421102795223040044))) (node (node (node (lf 11074183301) (lf 8633913996089433210934) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 855768600991186956) (lf 12282388643) (lf 12282388643)) (lf 57731139264549) (lf 954848888546885656)) (node (node (lf 46732801187861) (lf 9150666026733141884986) (lf 46732801187861) (lf 46732801187861)) (node (lf 15235375299) (lf 936853186030469140) (lf 15235375299) (lf 15235375299)) (lf 131957436268774) (lf 112155958018072)) (node (node (lf 86321998758028) (lf 9150539935839179931724) (lf 86321998758028) (lf 86321998758028)) (node (lf 129207314768067) (lf 828759099197227040) (lf 129207314768067) (lf 129207314768067)) (lf 3252619) (lf 900805693153017884)) (node (node (lf 11879637157) (lf 9150639029324633423974) (lf 11879637157) (lf 11879637157)) (node (lf 5973401685) (lf 1071961176730878000) (lf 5973401685) (lf 5973401685)) (lf 774704900767711243) (lf 8855419034664868462636))) (node (node (node (lf 221195) (lf 9150485880549023481910) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 8781397853597086302220) (lf 1499191) (lf 1499191)) (lf 135805726941383) (lf 981879282806915096)) (node (node (lf 47832447000599) (lf 1117009263874179136) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369674885) (lf 8781370837496880168982) (lf 15369674885) (lf 15369674885)) (lf 16174948529) (lf 1026940568519524376)) (node (node (lf 35736342732817) (lf 981901273039814740) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436465223) (lf 104464342908960) (lf 5436465223) (lf 5436465223)) (lf 3162391) (lf 8855464061865049227292)) (node (node (lf 1400875) (lf 8781325793804024987656) (lf 1400875) (lf 1400875)) (node (lf 136903762026697) (lf 972888582535184458) (lf 136903762026697) (lf 136903762026697)) (lf 1080958476085461003) (lf 8633913994989921583156))) (node (node (node (lf 385035) (lf 1035927976699150390) (lf 385035) (lf 385035)) (node (lf 136901614297269) (lf 909804097522712588) (lf 136901614297269) (lf 136901614297269)) (lf 66528037642341) (lf 954863182198259736)) (node (node (lf 1269787) (lf 1117024657037197376) (lf 1269787) (lf 1269787)) (node (lf 15436677319) (lf 8191327228716233981974) (lf 15436677319) (lf 15436677319)) (lf 2023543) (lf 774704902110019612)) (node (node (lf 15235113123) (lf 9150639019429028773972) (lf 15235113123) (lf 15235113123)) (node (lf 16107839692) (lf 972878685588357156) (lf 16107839692) (lf 16107839692)) (lf 3178801) (lf 9150404810258172526636)) (node (node (lf 26941055082509) (lf 936849886690279432) (lf 26941055082509) (lf 26941055082509)) (node (lf 122060489179290) (lf 108864402686022) (lf 122060489179290) (lf 122060489179290)) (lf 1026922976333217803) (lf 9150485879449511854132))))) (node (node (node (node (node (lf 286725) (lf 8855355988668131672116) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 936853185225162760) (lf 97318390292621) (lf 97318390292621)) (node (lf 778331) (lf 999913479236993104) (lf 778331) (lf 778331)) (lf 5771886603)) (node (node (lf 5435957261) (lf 8855419040162426601526) (lf 5435957261) (lf 5435957261)) (node (lf 3959832618) (lf 7969669061156398088212) (lf 3959832618) (lf 3959832618)) (lf 13282196222757368004680) (lf 1080963973643681816)) (node (node (lf 10537361555) (lf 8855355999663247949896) (lf 10537361555) (lf 10537361555)) (node (lf 44535120453641) (lf 855771900465643546) (lf 44535120453641) (lf 44535120453641)) (lf 974951) (lf 810733699129049116)) (node (node (lf 55528894341157) (lf 1080983764853276758) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 891813892429758502) (lf 6107619411) (lf 6107619411)) (lf 3211591) (lf 94563771875372))) (node (node (node (lf 1409359877) (lf 8855419039062914973748) (lf 1409359877) (lf 1409359877)) (node (lf 16107577516) (lf 828743704692031500) (lf 16107577516) (lf 16107577516)) (node (lf 15504023779) (lf 972891875701358672) (lf 15504023779) (lf 15504023779)) (lf 1080989262411497483)) (node (node (lf 12013723795) (lf 8634031091878768312378) (lf 12013723795) (lf 12013723795)) (node (lf 4362469408) (lf 855777397621211156) (lf 4362469408) (lf 4362469408)) (lf 1957999) (lf 136347495432216)) (node (node (lf 17594132414484) (lf 8486529204579442917448) (lf 17594132414484) (lf 17594132414484)) (node (lf 119311039013001) (lf 936833391868379162) (lf 119311039013001) (lf 119311039013001)) (lf 16712130745) (lf 8633913981795782049820)) (node (node (lf 125906229502117) (lf 8855473103149164445786) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307530389) (lf 104465954062378) (lf 119311307530389) (lf 119311307530389)) (lf 3252619) (lf 8043735273822407524396))) (node (node (node (lf 319495) (lf 954863182198341686) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 8781343810401557757964) (lf 1482805) (lf 1482805)) (lf 15369789605) (lf 1053928081825431576)) (node (node (lf 99516339626117) (lf 1117002666804314176) (lf 99516339626117) (lf 99516339626117)) (node (lf 15369609411) (lf 8191291198819703324692) (lf 15369609411) (lf 15369609411)) (lf 62129856913489) (lf 981901273039798296)) (node (node (lf 1826977) (lf 1080976068271849548) (lf 1826977) (lf 1826977)) (node (lf 1679437) (lf 8781442900588476366880) (lf 1679437) (lf 1679437)) (lf 3227913) (lf 8486457122796149047324)) (node (node (lf 12416508041) (lf 5903624711100845686792) (lf 12416508041) (lf 12416508041)) (node (lf 8120901719) (lf 114361961480272) (lf 8120901719) (lf 8120901719)) (lf 1035913683047514123) (lf 9150638997438796218412))) (node (node (node (lf 80999653353768227677749252) (lf 8855355989767643299894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64874877337622) (lf 765688909446594572) (lf 64874877337622) (lf 64874877337622)) (lf 1108016365720846502) (lf 900818886352863256)) (node (node (lf 12215050386) (lf 131948912230464) (lf 12215050386) (lf 12215050386)) (node (lf 1026937276964814980) (lf 936849887629803542) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 811091) (lf 1053967664244621336)) (node (node (lf 1335331) (lf 1117009263874195540) (lf 1335331) (lf 1335331)) (node (lf 6375989319) (lf 936836690403262496) (lf 6375989319) (lf 6375989319)) (lf 3195163) (lf 7822230229749414133804)) (node (node (lf 129205167038635) (lf 855771899257683976) (lf 129205167038635) (lf 129205167038635)) (node (lf 136354006204616) (lf 1071971072872398928) (lf 136354006204616) (lf 136354006204616)) (lf 1080962874132037639) (lf 981883680853590068)))) (node (node (node (node (lf 286739) (lf 8412670159695316156468) (lf 286739) (lf 286739)) (node (lf 95119165653132) (lf 7969885227341442498568) (lf 95119165653132) (lf 95119165653132)) (node (lf 6376071249) (lf 1071975471321563224) (lf 6376071249) (lf 6376071249)) (lf 131948912050187)) (node (node (lf 3288604689) (lf 8634112154473037873206) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276715) (lf 7969687075554907602964) (lf 105015911276715) (lf 105015911276715)) (lf 60480320979018) (lf 1026922976333217816)) (node (node (lf 120407060603027) (lf 8634031099575349706824) (lf 120407060603027) (lf 120407060603027)) (node (lf 57730333810761) (lf 855777398023864346) (lf 57730333810761) (lf 57730333810761)) (lf 7986667575) (lf 8412526031313100505116)) (node (node (lf 12148056227) (lf 1080989262411497558) (lf 12148056227) (lf 12148056227)) (node (lf 14295916691) (lf 999900283486847014) (lf 14295916691) (lf 14295916691)) (lf 3195211) (lf 1116987273641459756))) (node (node (node (lf 9463472261) (lf 8855473082258443518004) (lf 9463472261) (lf 9463472261)) (node (lf 3557187603) (lf 7969660049559096819724) (lf 3557187603) (lf 3557187603)) (node (lf 15772475619) (lf 999917871512141912) (lf 15772475619) (lf 15772475619)) (lf 1080992560946429963)) (node (node (lf 7748434236364146507923) (lf 1116994970223034426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 7969786154746709934100) (lf 1663171) (lf 1663171)) (lf 7449960551) (lf 981894675969933336)) (node (node (lf 88521223397525) (lf 8855473093253559795784) (lf 88521223397525) (lf 88521223397525)) (node (lf 58829979623499) (lf 7969732118148251156512) (lf 58829979623499) (lf 58829979623499)) (lf 7919747166) (lf 85767678853148)) (node (node (lf 1368103) (lf 8634112179761805312100) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 999903582290165802) (lf 52232775721031) (lf 52232775721031)) (lf 102258473893899) (lf 981879282807259180))) (node (node (node (lf 79791760533807327459983364) (lf 1035927976698970166) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557064724) (lf 8191075021639542636556) (lf 3557064724) (lf 3557064724)) (lf 61029942616103) (lf 819749693805658136)) (node (node (lf 810733704834072708) (lf 1117004865827602496) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13758963845) (lf 6051252714582900473878) (lf 13758963845) (lf 13758963845)) (lf 62129789796432) (lf 1117009263874179096)) (node (node (lf 1564823) (lf 8855419052257054507084) (lf 1564823) (lf 1564823)) (node (lf 5167988748) (lf 972878685319921696) (lf 5167988748) (lf 5167988748)) (lf 3195149) (lf 1026906483659030556)) (node (node (lf 12416589961) (lf 5903633718300100444168) (lf 12416589961) (lf 12416589961)) (node (lf 8120901717) (lf 130854635896942) (lf 8120901717) (lf 8120901717)) (lf 837764092583575563) (lf 7822239241346715402292))) (node (node (node (lf 112711552835717) (lf 8412670160794827784246) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 999900281742016524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076870067985174806694) (lf 1053941275965161496)) (node (node (lf 18143619768329) (lf 1080983764853276736) (lf 18143619768329) (lf 18143619768329)) (node (lf 98530627489893313900199942) (lf 1071957876451164182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651) (lf 1080990361923141656)) (node (node (lf 11208532131) (lf 8634103163766457532500) (lf 11208532131) (lf 11208532131)) (node (lf 5436448841) (lf 8781623044573571514400) (lf 5436448841) (lf 5436448841)) (lf 3227941) (lf 9150395803058917769260)) (node (node (lf 128655344107691) (lf 720650714149552136) (lf 128655344107691) (lf 128655344107691)) (node (lf 51683154083866) (lf 122058139566174) (lf 51683154083866) (lf 51683154083866)) (lf 100061329932299) (lf 1116991671687970868)))) (node (node (node (node (lf 1204357) (lf 9150539922645040398388) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 8191291192222633558024) (lf 7449485359) (lf 7449485359)) (node (lf 6308954192) (lf 936857581124190278) (lf 6308954192) (lf 6308954192)) (lf 1053954470104891403)) (node (node (lf 1812111379) (lf 9150666024534118629430) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454618) (lf 7969714097152671875092) (lf 104466155454618) (lf 104466155454618)) (lf 131407411962059) (lf 1116994970222805016)) (node (node (lf 14698373275) (lf 1026930672914841672) (lf 14698373275) (lf 14698373275)) (node (lf 14027399367) (lf 8191147086930162090010) (lf 14027399367) (lf 14027399367)) (lf 136356019617974) (lf 7822239228152575868956)) (node (node (lf 125906229436579) (lf 1117019159478976598) (lf 125906229436579) (lf 125906229436579)) (node (lf 1744981) (lf 972881984257458214) (lf 1744981) (lf 1744981)) (lf 3178857) (lf 7822338316140471222316))) (node (node (node (lf 10000375941) (lf 9150666023434607001652) (lf 10000375941) (lf 10000375941)) (node (lf 12148170915) (lf 6272586616372495335436) (lf 12148170915) (lf 12148170915)) (lf 15772442787) (lf 85766202163224)) (node (node (lf 46731190542357) (lf 8855473085556978401338) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 972878684514615316) (lf 14161600707) (lf 14161600707)) (lf 7449927727) (lf 1080973869248479256)) (node (node (lf 720662262378037388) (lf 9150666034429723279432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 120410282221763) (lf 747685506053357600) (lf 120410282221763) (lf 120410282221763)) (lf 2040049) (lf 1080949679992602652)) (node (node (lf 15503646887) (lf 9150639028225121796196) (lf 15503646887) (lf 15503646887)) (node (lf 52232641372183) (lf 972878686393663536) (lf 52232641372183) (lf 52232641372183)) (lf 131948911722507) (lf 1116987273641639980))) (node (node (node (lf 13490004101) (lf 7822320307239519846454) (lf 13490004101) (lf 13490004101)) (node (lf 101167217918100) (lf 7305658327697637818380) (lf 101167217918100) (lf 101167217918100)) (lf 131407143526599) (lf 918828887084204056)) (node (node (lf 7822230220957683957892) (lf 1035944469373550656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15369674957) (lf 7674566193072293806102) (lf 15369674957) (lf 15369674957)) (lf 16175194321) (lf 128649974693912)) (node (node (lf 1318945) (lf 8855491109851092566092) (lf 1318945) (lf 1318945)) (node (lf 13758980237) (lf 936853186835775520) (lf 13758980237) (lf 13758980237)) (lf 3260687) (lf 1116978477548617756)) (node (node (lf 101166211170440) (lf 7674521149379438624776) (lf 101166211170440) (lf 101166211170440)) (node (lf 5973286937) (lf 108864000032838) (lf 5973286937) (lf 5973286937)) (lf 1026915279751708683) (lf 8633895980591412068404))) (node (node (node (lf 112161730035853) (lf 9150539923744552026166) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651826838) (lf 7453376395475658784780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642343) (lf 100059853537304)) (node (node (lf 48930482233365) (lf 1080990361923141696) (lf 48930482233365) (lf 48930482233365)) (node (lf 13423403202) (lf 104463671820310) (lf 13423403202) (lf 13423403202)) (lf 1859763) (lf 1117024657037197336)) (node (node (lf 11476983971) (lf 8855473099850629562452) (lf 11476983971) (lf 11476983971)) (node (lf 132505178579145) (lf 828753601907441700) (lf 132505178579145) (lf 132505178579145)) (lf 3309863) (lf 8043600165833586163756)) (node (node (lf 26941055131685) (lf 104465953783816) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410684874907) (lf 936857586895552582) (lf 120410684874907) (lf 120410684874907)) (lf 954865381221548043) (lf 8043681235024925491252)))) (node (node (node (node (lf 1597587) (lf 1053941275965440052) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 8781623031379431981064) (lf 62126769446957) (lf 62126769446957)) (node (lf 1859683) (lf 8781650087062056714310) (lf 1859683) (lf 1859683)) (lf 126450683002891)) (node (node (lf 10403094675) (lf 7822320309438543102010) (lf 10403094675) (lf 10403094675)) (node (lf 12819316918) (lf 7674584206371291693076) (lf 12819316918) (lf 12819316918)) (lf 130857656139978) (lf 125351036977176)) (node (node (lf 18143888236565) (lf 1117002666804428872) (lf 18143888236565) (lf 18143888236565)) (node (lf 119310502125705) (lf 999900282681540634) (lf 119310502125705) (lf 119310502125705)) (lf 8121139304) (lf 8855256896282189807644)) (node (node (lf 12148056197) (lf 8486529214475047567450) (lf 12148056197) (lf 12148056197)) (node (lf 48384216547348) (lf 8191327237512327004198) (lf 48384216547348) (lf 48384216547348)) (lf 3244399) (lf 8633995055385167888428))) (node (node (node (lf 1220741) (lf 8855274924974350483510) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 7453178237092054122508) (lf 12282388627) (lf 12282388627)) (lf 6980149346) (lf 85767678558232)) (node (node (lf 83418980732527781374738436) (lf 918844280247222336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13758963907) (lf 972881983049498644) (lf 13758963907) (lf 13758963907)) (lf 16108085482) (lf 1026932871938015256)) (node (node (lf 87971467526284) (lf 981896874993303628) (lf 87971467526284) (lf 87971467526284)) (node (lf 119860459299010) (lf 855780696961450016) (lf 119860459299010) (lf 119860459299010)) (lf 3293443) (lf 9150485866255372320796)) (node (node (lf 12416508069) (lf 9150666050922397696102) (lf 12416508069) (lf 12416508069)) (node (lf 48934106603593) (lf 7969930285327948841008) (lf 48934106603593) (lf 48934106603593)) (lf 837755296490422283) (lf 8855464070661142249516))) (node (node (node (lf 352267) (lf 7822338321638029361206) (lf 352267) (lf 352267)) (node (lf 30239925518358) (lf 7305676342096147333132) (lf 30239925518358) (lf 30239925518358)) (lf 135805726941351) (lf 1026915279751708696)) (node (node (lf 10256632912558071889926) (lf 119852807929920) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1026937276964864194) (lf 7969732112650693017622) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 132507124760752) (lf 1053962166686400536)) (node (node (lf 4362346525) (lf 1026937269984608340) (lf 4362346525) (lf 4362346525)) (node (lf 7449747535) (lf 7674737335355692335136) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 9150620974244193681436)) (node (node (lf 58827831877675) (lf 828747002958528520) (lf 58827831877675) (lf 58827831877675)) (node (lf 136354006204616) (lf 999910180299456586) (lf 136354006204616) (lf 136354006204616)) (lf 98960341893131) (lf 8855274923874838855732))) (node (node (node (lf 647179) (lf 1080963973643943990) (lf 647179) (lf 647179)) (node (lf 16711622839) (lf 1071933684510949388) (lf 16711622839) (lf 16711622839)) (lf 62129454227529) (lf 100061329932312)) (node (node (lf 50031738724379) (lf 7822338331533634011208) (lf 50031738724379) (lf 50031738724379)) (node (lf 15436669122) (lf 972859989864153110) (lf 15436669122) (lf 15436669122)) (lf 991351) (lf 7822194192156302082076)) (node (node (lf 8338730055520019054755) (lf 9150666041026793046100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16107839688) (lf 972881984123240484) (lf 16107839688) (lf 16107839688)) (lf 3211569) (lf 837764092986343468)) (node (node (lf 26391299309604) (lf 972878683709308936) (lf 26391299309604) (lf 26391299309604)) (node (lf 120410617757850) (lf 1071965575716913222) (lf 120410617757850) (lf 120410617757850)) (lf 1035930175722176523) (lf 7822338320538517733428))))) (node (node (node (node (node (lf 548869) (lf 9150503893848021368884) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 972881982244192264) (lf 95119232770189) (lf 95119232770189)) (node (lf 778327) (lf 1071971073275052112) (lf 778327) (lf 778327)) (lf 119852807749643)) (node (node (lf 2214731785) (lf 8486529194683838267446) (lf 2214731785) (lf 2214731785)) (node (lf 3959832602) (lf 828747003763834900) (lf 3959832602) (lf 3959832602)) (lf 13282196226605860044872) (lf 1116992771199516696)) (node (node (lf 12550643867) (lf 9150503904843137646664) (lf 12550643867) (lf 12550643867)) (node (lf 57730333745223) (lf 7674566195271317061658) (lf 57730333745223) (lf 57730333745223)) (lf 974935) (lf 7379508363183486566428)) (node (node (lf 10773132750418740527108) (lf 1117012562409111638) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107586627) (lf 909828290939273254) (lf 6107586627) (lf 6107586627)) (lf 3227975) (lf 981879282807078956))) (node (node (node (lf 2483101701) (lf 9150566944242804670516) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 855765302456254476) (lf 1466419) (lf 1466419)) (node (lf 15772459235) (lf 8781623070961850581072) (lf 15772459235) (lf 15772459235)) (lf 1053968763756265483)) (node (node (lf 14161207443) (lf 9150539925943575281722) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 7674611227969055965204) (lf 1597507) (lf 1597507)) (lf 62129856929895) (lf 918844280247222296)) (node (node (lf 17594132414476) (lf 8855464086054305038408) (lf 17594132414476) (lf 17594132414476)) (node (lf 972891882211819656) (lf 8781587012478017601562) (lf 972891882211819656) (lf 972891882211819656)) (lf 136905775325369) (lf 8855274910680699322396)) (node (node (lf 125905692565637) (lf 9150621008329054142554) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916693) (lf 972878685991010346) (lf 14295916693) (lf 14295916693)) (lf 3187075) (lf 8486457131592242069548))) (node (node (node (lf 581639) (lf 100061330014262) (lf 581639) (lf 581639)) (node (lf 3557179428) (lf 828750301761896460) (lf 3557179428) (lf 3557179428)) (lf 15369781412) (lf 1080949679992307736)) (node (node (lf 117108525670533) (lf 954875276826345536) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369674947) (lf 936830093333495828) (lf 15369674947) (lf 15369674947)) (lf 62129856913457) (lf 1026937269984591896)) (node (node (lf 1269911) (lf 1117004865827684428) (lf 1269911) (lf 1269911)) (node (lf 44535388921869) (lf 104465953980448) (lf 44535388921869) (lf 44535388921869)) (lf 3260681) (lf 8634031075386093895708)) (node (node (lf 12416589989) (lf 828743704423596040) (lf 12416589989) (lf 12416589989)) (node (lf 5973401625) (lf 118760007991384) (lf 5973401625) (lf 5973401625)) (lf 1053928081825431563) (lf 9150666019036560490540))) (node (node (node (lf 81000833945388945089052676) (lf 9150503894947532996662) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 7969786150348663422988) (lf 105015777091751) (lf 105015777091751)) (lf 1071983720075411622) (lf 98961818288152)) (node (node (lf 18143619768341) (lf 136347495612480) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026937276964864132) (lf 972878684648833046) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 811059) (lf 1080989262411497496)) (node (node (lf 2617548835) (lf 8486484175180238897236) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 8781587015776552484896) (lf 7449731143) (lf 7449731143)) (lf 3244315) (lf 810742496698466348)) (node (node (lf 129205167022243) (lf 7305631303900850290696) (lf 129205167022243) (lf 129205167022243)) (node (lf 1794139) (lf 999917876880851032) (lf 1794139) (lf 1794139)) (lf 1080962874132037643) (lf 1026919677798383668)))) (node (node (node (node (lf 548883) (lf 8486457135990288580660) (lf 548883) (lf 548883)) (node (lf 96768634421388) (lf 8191246156226359771144) (lf 96768634421388) (lf 96768634421388)) (node (lf 6376071201) (lf 130854635290728) (lf 6376071201) (lf 6376071201)) (lf 136347495432203)) (node (node (lf 5436219409) (lf 8855473083357955145782) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 828750302298767380) (lf 105015911211163) (lf 105015911211163)) (lf 60480320978986) (lf 1035930175722176536)) (node (node (lf 120409073885339) (lf 8855392028460266979400) (lf 120409073885339) (lf 120409073885339)) (node (lf 48933703852041) (lf 7674611231267590848538) (lf 48933703852041) (lf 48933703852041)) (lf 16712130791) (lf 8855247889082935050268)) (node (node (lf 15369281699) (lf 1117018059967332438) (lf 15369281699) (lf 15369281699)) (node (lf 14698569923) (lf 101166210678822) (lf 14698569923) (lf 14698569923)) (lf 3260747) (lf 7527172396562072010796))) (node (node (node (lf 10000343173) (lf 9150620987438333214772) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 8191020978444014092300) (lf 3959873587) (lf 3959873587)) (node (lf 15504007363) (lf 8781650096957661364312) (lf 15504007363) (lf 15504007363)) (lf 774704900767711256)) (node (node (lf 1220629) (lf 8855464078357723643962) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 104465953882132) (lf 1728707) (lf 1728707)) (lf 7449960527) (lf 1026930672914726936)) (node (node (lf 88521223397517) (lf 9150620998433449492552) (lf 88521223397517) (lf 88521223397517)) (node (lf 99739700883462732043010058) (lf 828753601639006240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 966766) (lf 1026906483658850332)) (node (node (lf 10847144907794593103878) (lf 8855473108646722584676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232775720983) (lf 104465013997610) (lf 52232775720983) (lf 52232775720983)) (lf 4295163915) (lf 1035922479141011500))) (node (node (node (lf 9740205138888510980100) (lf 1053942375476887606) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517816152213) (lf 7969732107153134878732) (lf 99517816152213) (lf 99517816152213)) (lf 65427989127239) (lf 837764092583575576)) (node (node (lf 954848892909928580) (lf 116554004594752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369674953) (lf 6125039690877872898070) (lf 15369674953) (lf 15369674953)) (lf 62129789796400) (lf 119852807929880)) (node (node (lf 1826967) (lf 9150566957436944203852) (lf 1826967) (lf 1826967)) (node (lf 5369339916) (lf 999900283084193824) (lf 5369339916) (lf 5369339916)) (lf 3244301) (lf 1035913683047989276)) (node (node (lf 828759099600830600) (lf 6051207670890045292552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973385241) (lf 936857586492899398) (lf 5973385241) (lf 5973385241)) (lf 918828887084204043) (lf 819754093999734836))) (node (node (node (lf 112711552966797) (lf 8486457137089800208438) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 891817189219811340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129454243941) (lf 1080962874132037656)) (node (node (lf 48930482233367) (lf 1117012562409111616) (lf 48930482233367) (lf 48930482233367)) (node (lf 98531217785703672605851654) (lf 891817189890899990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023635) (lf 1117019159478976536)) (node (node (lf 11476967587) (lf 8855464092651374805076) (lf 11476967587) (lf 11476967587)) (node (lf 62127843418185) (lf 999887085186564128) (lf 62127843418185) (lf 62127843418185)) (lf 3162407) (lf 819749694476828716)) (node (node (lf 1053944578930204834) (lf 8781370829800298774536) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 51683154018330) (lf 1071978769453793374) (lf 51683154018330) (lf 51683154018330)) (lf 1080963973643681803) (lf 7527172400960118521908)))) (node (node (node (node (lf 1335429) (lf 981883680853770292) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 936823496263729160) (lf 3154468903) (lf 3154468903)) (node (lf 6308954144) (lf 8191327255104513048646) (lf 6308954144) (lf 6308954144)) (lf 1080976068271767563)) (node (node (lf 5570207763) (lf 102260353269818) (lf 5570207763) (lf 5570207763)) (node (lf 104466155389082) (lf 8191075026037589147668) (lf 104466155389082) (lf 104466155389082)) (lf 131407411962027) (lf 112155286831128)) (node (node (lf 120409073868947) (lf 1035937872303800392) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564270279) (lf 909828290133966874) (lf 14564270279) (lf 14564270279)) (lf 2039929) (lf 819740899860201500)) (node (node (lf 12148121765) (lf 1080992560946430038) (lf 12148121765) (lf 12148121765)) (node (lf 48933972369429) (lf 104464745562150) (lf 48933972369429) (lf 48933972369429)) (lf 3211625) (lf 918828887755554860))) (node (node (node (lf 11074117765) (lf 837769590544482358) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 6493947545257412608012) (lf 12148170899) (lf 12148170899)) (lf 8634112179769926238370) (lf 900805692213133336)) (node (node (lf 46732801155093) (lf 9150620990736868098106) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 999900282278887444) (lf 15235342531) (lf 15235342531)) (lf 110620845065368920025317422) (lf 1117002666804314136)) (node (node (lf 87971467575444) (lf 8043735291414593568844) (lf 87971467575444) (lf 87971467575444)) (node (lf 129206375243971) (lf 855777398426517536) (lf 129206375243971) (lf 129206375243971)) (lf 2031856) (lf 1116978477548437532)) (node (node (lf 127005875298467) (lf 9150666049822886068324) (lf 127005875298467) (lf 127005875298467)) (node (lf 4353854988144777773126) (lf 909831590145245232) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 136347495104519) (lf 8486484153190006341676))) (node (node (node (lf 13422895236) (lf 900819986804178998) (lf 13422895236) (lf 13422895236)) (node (lf 99517749035156) (lf 7453232280287582666764) (lf 99517749035156) (lf 99517749035156)) (lf 131407143526567) (lf 954857684640038936)) (node (node (lf 954862087519248516) (lf 1053958868151468096) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14295867525) (lf 7969714098252183502870) (lf 14295867525) (lf 14295867525)) (lf 16175194289) (lf 131948912230424)) (node (node (lf 35736342732825) (lf 9150639015030982262860) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027432077) (lf 972881983854805024) (lf 14027432077) (lf 14027432077)) (lf 3293455) (lf 8486484144393913319452)) (node (node (lf 101166882275464) (lf 7969669054559328321544) (lf 101166882275464) (lf 101166882275464)) (node (lf 8120901657) (lf 1071965575314260038) (lf 8120901657) (lf 8120901657)) (lf 1035922479140667403) (lf 8855256909476329340980))) (node (node (node (lf 918828892453707908) (lf 981884780365398070) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 891789699013197836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129454243913) (lf 900819985864507416)) (node (node (lf 48929945329673) (lf 1117019159478976576) (lf 48929945329673) (lf 48929945329673)) (node (lf 126457260597442) (lf 7969930271034297679894) (lf 126457260597442) (lf 126457260597442)) (lf 1728691) (lf 6641602571436743295004)) (node (node (lf 12013854883) (lf 9150621005030519259220) (lf 12013854883) (lf 12013854883)) (node (lf 131955422757064) (lf 7969759141945038684196) (lf 131955422757064) (lf 131955422757064)) (lf 3326247) (lf 8633895976193365557292)) (node (node (lf 26941055131661) (lf 891813890416492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 122060489244874) (lf 972886383914582086) (lf 122060489244874) (lf 122060489244874)) (lf 102260353220619) (lf 8633977045384704884788)))) (node (node (node (node (lf 1597603) (lf 1080962874132316212) (lf 1597603) (lf 1597603)) (node (lf 62126769446929) (lf 5534689831825006821388) (lf 62126769446929) (lf 62126769446929)) (node (lf 6913040483) (lf 8191291228506517274698) (lf 6913040483) (lf 6913040483)) (lf 131948912230411)) (node (node (lf 12013707411) (lf 900822185827434554) (lf 12013707411) (lf 12013707411)) (node (lf 532528) (lf 828753600833699860) (lf 532528) (lf 532528)) (lf 130857656139946) (lf 126450682822680)) (node (node (lf 18143888236557) (lf 8634058121173113978952) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335817) (lf 936853186433122330) (lf 14564335817) (lf 14564335817)) (lf 8121139288) (lf 837755298369716252)) (node (node (lf 15369412773) (lf 8634103167064992415834) (lf 15369412773) (lf 15369412773)) (node (lf 5704925204) (lf 999890383721447462) (lf 5704925204) (lf 5704925204)) (lf 3285391) (lf 8855355984270085161004))) (node (node (node (lf 1351813) (lf 9150422830154240180278) (lf 1351813) (lf 1351813)) (node (lf 12550824099) (lf 7969687071156861091852) (lf 12550824099) (lf 12550824099)) (lf 57181383442468) (lf 981870486713761816)) (node (node (lf 99516339626131) (lf 954873077803057216) (lf 99516339626131) (lf 99516339626131)) (node (lf 14295834819) (lf 104463537602580) (lf 14295834819) (lf 14295834819)) (lf 16108085478) (lf 1080976068271767576)) (node (node (lf 1319067) (lf 1026932871938097228) (lf 1319067) (lf 1319067)) (node (lf 128656552321218) (lf 7674638256163890004000) (lf 128656552321218) (lf 128656552321218)) (lf 3318163) (lf 9150503880653881835548)) (node (node (lf 11208532105) (lf 9150666053121420951658) (lf 11208532105) (lf 11208532105)) (node (lf 66526426882133) (lf 8781650074967428808752) (lf 66526426882133) (lf 66526426882133)) (lf 85766202163211) (lf 9150611975841031946284))) (node (node (node (lf 614411) (lf 918834385313693750) (lf 614411) (lf 614411)) (node (lf 64874877435942) (lf 7453250294686092181516) (lf 64874877435942) (lf 64874877435942)) (lf 131407143297191) (lf 1035922479140667416)) (node (node (lf 10256777027746147745798) (lf 125351037157440) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 954875284611940484) (lf 828753600967917590) (lf 954875284611940484) (lf 954875284611940484)) (lf 974947) (lf 1080983764853276696)) (node (node (lf 4362346521) (lf 1035944469373567060) (lf 4362346521) (lf 4362346521)) (node (lf 5302214727) (lf 891800694129475616) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 9150666010240467468316)) (node (node (lf 90068884478223274941366282) (lf 6051252706886319079432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564360392) (lf 972891881070067792) (lf 14564360392) (lf 14564360392)) (lf 900818886352863239) (lf 900818886352961588))) (node (node (node (lf 9961593105863934033926) (lf 1116992771199778870) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16711622837) (lf 5903633724897170210836) (lf 16711622837) (lf 16711622837)) (lf 66527500738633) (lf 1026920777309929496)) (node (node (lf 10404224881745549475850) (lf 918844280918343752) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1646665) (lf 8781623039076013375510) (lf 1646665) (lf 1646665)) (lf 8121147495) (lf 8855211860285916020764)) (node (node (lf 1351717) (lf 1026940568519524438) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8191327236412815376420) (lf 1728595) (lf 1728595)) (lf 3244337) (lf 837764094462738476)) (node (node (lf 26391299309580) (lf 999900281473581064) (lf 26391299309580) (lf 26391299309580)) (node (lf 999919527894007962) (lf 972888582937837642) (lf 999919527894007962) (lf 999919527894007962)) (lf 1080966172666970119) (lf 918833285802065972))))) (node (node (node (node (node (lf 155659) (lf 954862082821095476) (lf 155659) (lf 155659)) (node (lf 96768634470564) (lf 999903580008464392) (lf 96768634470564) (lf 96768634470564)) (node (lf 6376087639) (lf 999917877283504216) (lf 6376087639) (lf 6376087639)) (lf 126450682822667)) (node (node (lf 3288473609) (lf 8855464076158700388406) (lf 3288473609) (lf 3288473609)) (node (lf 3959767066) (lf 855768601528057876) (lf 3959767066) (lf 3959767066)) (lf 1925227) (lf 102258876825624)) (node (node (lf 14698127515) (lf 954873077937373256) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 7969714100451206758426) (lf 48933166964745) (lf 48933166964745)) (lf 974903) (lf 7822230220953321111580)) (node (node (lf 10773348923200854310916) (lf 1035953265466703958) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698586323) (lf 936849888703545382) (lf 14698586323) (lf 14698586323)) (lf 3260743) (lf 1035922479140831276))) (node (node (node (lf 1409392645) (lf 8855464075059188760628) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 7305577262904345001996) (lf 3691421747) (lf 3691421747)) (node (lf 15369789635) (lf 999913473465630800) (lf 15369789635) (lf 15369789635)) (lf 1080990361923141643)) (node (node (lf 12013756563) (lf 1026922976333447226) (lf 12013756563) (lf 12013756563)) (node (lf 5033746499) (lf 7969759133148945661972) (lf 5033746499) (lf 5033746499)) (lf 7584211051) (lf 954873077803057176)) (node (node (lf 15944663597068) (lf 9150611991234194735176) (lf 15944663597068) (lf 15944663597068)) (node (lf 1663051) (lf 8781650062872800903194) (lf 1663051) (lf 1663051)) (lf 16711884985) (lf 9150422815860589019164)) (node (node (lf 125906229436549) (lf 8855491117547673960538) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564368533) (lf 891817191233077290) (lf 14564368533) (lf 14564368533)) (lf 3219847) (lf 8634031084182186917932))) (node (node (node (lf 1122313) (lf 981884780365217846) (lf 1122313) (lf 1122313)) (node (lf 3557179412) (lf 855771899526119436) (lf 3557179412) (lf 3557179412)) (lf 1892455) (lf 1116978477548142616)) (node (node (lf 117110136348821) (lf 112155958018112) (lf 117110136348821) (lf 117110136348821)) (node (lf 14295867593) (lf 8781587009179482718228) (lf 14295867593) (lf 14295867593)) (lf 62129856716849) (lf 1053958868151468056)) (node (node (lf 1564827) (lf 8486484170782192386124) (lf 1564827) (lf 1564827)) (node (lf 5369339978) (lf 891813892027105312) (lf 5369339978) (lf 5369339978)) (lf 3293449) (lf 8855392004271011168284)) (node (node (lf 11879620745) (lf 7674512142180183867400) (lf 11879620745) (lf 11879620745)) (node (lf 66526426882073) (lf 122058542874718) (lf 66526426882073) (lf 66526426882073)) (lf 1080949679992307723) (lf 819754092523339828))) (node (node (node (lf 81000834017453136398098442) (lf 954863182332723254) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802505339063) (lf 936849886958714892) (lf 135802505339063) (lf 135802505339063)) (lf 1108012517094375590) (lf 1026919677798285336)) (node (node (lf 13745439023113) (lf 1035947767908483136) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 999900282413105174) (lf 1630279) (lf 1630279)) (lf 679987) (lf 1117018059967332376)) (node (node (lf 2885984291) (lf 8634058127770183745620) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 8191327234213792120864) (lf 7449862223) (lf 7449862223)) (lf 3277083) (lf 8043591158634331406380)) (node (node (lf 102266125508770) (lf 7674566185375712411656) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232909840411) (lf 118759604682840) (lf 52232909840411) (lf 52232909840411)) (lf 837769590141796363) (lf 1035926877187342388)))) (node (node (node (node (lf 548899) (lf 8634031088580233429044) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 891787499989942280) (lf 3288719403) (lf 3288719403)) (node (lf 6376005665) (lf 7969930297422576746566) (lf 6376005665) (lf 6376005665)) (lf 981896874993221643)) (node (node (lf 1204243) (lf 9150620988537844842550) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 855771900062990356) (lf 102816351084699) (lf 102816351084699)) (lf 60480320782378) (lf 1053944574500093976)) (node (node (lf 12550627475) (lf 9150539933640156676168) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 8191120065332397817882) (lf 57729796874249) (lf 57729796874249)) (lf 16712130743) (lf 9150395794262824747036)) (node (node (lf 99517413499043) (lf 1053968763756265558) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698569875) (lf 1071957877524906022) (lf 14698569875) (lf 14698569875)) (lf 3293515) (lf 900814489246040108))) (node (node (node (lf 11074084997) (lf 8855491096656953032756) (lf 11074084997) (lf 11074084997)) (node (lf 12282405043) (lf 666609717644263436) (lf 12282405043) (lf 12282405043)) (node (lf 15504007331) (lf 1071978764487688286) (lf 15504007331) (lf 15504007331)) (lf 810733698323546136)) (node (node (lf 29139004465171) (lf 9150611983537613340730) (lf 29139004465171) (lf 29139004465171)) (node (lf 1859779) (lf 891813891221798932) (lf 1859779) (lf 1859779)) (lf 7449960495) (lf 1035937872303685656)) (node (node (lf 86322065875085) (lf 8855491107652069310536) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291179273090748661770) (lf 855775199403229216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 966750) (lf 1035913683047809052)) (node (node (lf 12282290339) (lf 9150621013826612281444) (lf 12282290339) (lf 12282290339)) (node (lf 48934106488855) (lf 8191327239711350259754) (lf 48934106488855) (lf 48934106488855)) (lf 125351036649483) (lf 1053936877918928940))) (node (node (node (lf 9740205143286557491204) (lf 1080963973643763766) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973625493) (lf 6272640659568023879692) (lf 101716973625493) (lf 101716973625493)) (lf 57731273252903) (lf 94562295316504)) (node (node (lf 954862087519248530) (lf 981901273039798336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 14295834757) (lf 828750302432985110) (lf 14295834757) (lf 14295834757)) (lf 62129789599792) (lf 125351037157400)) (node (node (lf 1827007) (lf 8855473095452583051340) (lf 1827007) (lf 1827007)) (node (lf 14027432139) (lf 101165808025632) (lf 14027432139) (lf 14027432139)) (lf 3162383) (lf 1053928081825906716)) (node (node (lf 101166882275492) (lf 828744803935240200) (lf 101166882275492) (lf 101166882275492)) (node (lf 66526426865689) (lf 972886383511928902) (lf 66526426865689) (lf 66526426865689)) (lf 94563771711499) (lf 8043600170231632674868))) (node (node (node (lf 112160656171140) (lf 8634031089679745056822) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361651925142) (lf 909831587729326092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500755045) (lf 1116991671687872536)) (node (node (lf 48929945346057) (lf 1053967664244621376) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217821735768159698950) (lf 972881983183716374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023603) (lf 1080992560946429976)) (node (node (lf 12013838499) (lf 9150611997831264501844) (lf 12013838499) (lf 12013838499)) (node (lf 7583965261) (lf 8781650066171335786528) (lf 7583965261) (lf 7583965261)) (lf 3211559) (lf 7527091331768779194412)) (node (node (lf 128655344099490) (lf 7969732104954111623176) (lf 128655344099490) (lf 128655344099490)) (node (lf 50033282596890) (lf 130854232637544) (lf 50033282596890) (lf 50033282596890)) (lf 102258876825611) (lf 7822320306140008218676)))) (node (node (node (node (lf 1597573) (lf 1026919677798563892) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 8191327221019652587528) (lf 7449468967) (lf 7449468967)) (node (lf 6308888608) (lf 972886378143219782) (lf 6308888608) (lf 6308888608)) (lf 1080980466318344203)) (node (node (lf 1812127763) (lf 1080966172667019322) (lf 1812127763) (lf 1812127763)) (node (lf 102816283967642) (lf 720657311219318804) (lf 102816283967642) (lf 102816283967642)) (lf 131407411765419) (lf 116553870213144)) (node (node (lf 981886983818403986) (lf 1053952271081717832) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13490512009) (lf 936849887898239002) (lf 13490512009) (lf 13490512009)) (lf 66528440295513) (lf 8412535038512355262492)) (node (node (lf 11611185285) (lf 1117021358502264918) (lf 11611185285) (lf 11611185285)) (node (lf 5906276434) (lf 1071961176059789350) (lf 5906276434) (lf 5906276434)) (lf 3309929) (lf 8412634126500250615852))) (node (node (node (lf 1155205) (lf 837769592020877366) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 828747003226963980) (lf 12550856883) (lf 12550856883)) (lf 1876069) (lf 918820090991050776)) (node (node (lf 29139004465157) (lf 9150639005135377612858) (lf 29139004465157) (lf 29139004465157)) (node (lf 14161633475) (lf 101165002719252) (lf 14161633475) (lf 14161633475)) (lf 132507192090855) (lf 954875276826345496)) (node (node (lf 87971467575436) (lf 8486457149184428113996) (lf 87971467575436) (lf 87971467575436)) (node (lf 129207314784459) (lf 8191120068630932701216) (lf 129207314784459) (lf 129207314784459)) (lf 3187075) (lf 7822320292945868685340)) (node (node (lf 126456052375714) (lf 8855491124144743727206) (lf 126456052375714) (lf 126456052375714)) (node (lf 1777753) (lf 972881984928546864) (lf 1777753) (lf 1777753)) (lf 136347495104523) (lf 8634058105779951190060))) (node (node (node (lf 106507) (lf 8043681236124437119030) (lf 106507) (lf 106507)) (node (lf 101167217803412) (lf 747674510937079820) (lf 101167217803412) (lf 101167217803412)) (lf 127008828350631) (lf 94563771711512)) (node (node (lf 1237015) (lf 1080980466318344256) (lf 1237015) (lf 1237015)) (node (lf 15369609349) (lf 720658410730946582) (lf 15369609349) (lf 15369609349)) (lf 132507191877809) (lf 136347495612440)) (node (node (lf 2214830105) (lf 9150666036628746534988) (lf 2214830105) (lf 2214830105)) (node (lf 114362968260748) (lf 999903581619077152) (lf 114362968260748) (lf 114362968260748)) (lf 3195157) (lf 8855419025868775440412)) (node (node (lf 101166882259080) (lf 675614717875765256) (lf 101166882259080) (lf 101166882259080)) (node (lf 66526426767385) (lf 936859785516154954) (lf 66526426767385) (lf 66526426767385)) (lf 1080958476085460999) (lf 8412553066105004310580))) (node (node (node (lf 647185) (lf 1026920777310191670) (lf 647185) (lf 647185)) (node (lf 12416639157) (lf 8781541968785162420236) (lf 12416639157) (lf 12416639157)) (lf 66527500755017) (lf 918834384642424856)) (node (node (lf 48930482233353) (lf 1117021358502264896) (lf 48930482233353) (lf 48930482233353)) (node (lf 126457260597442) (lf 8191291199919214952470) (lf 126457260597442) (lf 126457260597442)) (lf 135255098540210) (lf 6715389547731715719196)) (node (node (lf 12013887651) (lf 8855491114249139077204) (lf 12013887651) (lf 12013887651)) (node (lf 14027423944) (lf 7969786163542802956324) (lf 14027423944) (lf 14027423944)) (lf 3195179) (lf 8855256905078282829868)) (node (node (lf 24741897609229) (lf 909828288926007304) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060489244826) (lf 999907981678854214) (lf 122060489244826) (lf 122060489244826)) (lf 981886979388424203) (lf 8855337974269622157364)))) (node (node (node (node (lf 106663500726404) (lf 1116991671688151092) (lf 106663500726404) (lf 106663500726404)) (node (lf 11216124826914795126800) (lf 5682263784414951669772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7181475939) (lf 8191327257303536304202) (lf 7181475939) (lf 7181475939)) (lf 1035947767908483083)) (node (node (lf 14161191059) (lf 954865381355978810) (lf 14161191059) (lf 14161191059)) (node (lf 532512) (lf 855775198597922836) (lf 532512) (lf 532512)) (lf 130857655943338) (lf 128649974513688)) (node (node (lf 15944730714125) (lf 8855419050058031251528) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399305) (lf 7674755346455666966554) (lf 14027399305) (lf 14027399305)) (lf 8121024600) (lf 8043618171436002656284)) (node (node (lf 15369281669) (lf 9150612001129799385178) (lf 15369281669) (lf 15369281669)) (node (lf 5906276372) (lf 8781650069469870669862) (lf 5906276372) (lf 5906276372)) (lf 3309935) (lf 9150503889449974857772))) (node (node (node (lf 73735) (lf 900819985864589366) (lf 73735) (lf 73735)) (node (lf 12550824083) (lf 8191048000041778364428) (lf 12550824083) (lf 12550824083)) (lf 6778798116) (lf 1026906483658555416)) (node (node (lf 117108525670547) (lf 109956934729792) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369576643) (lf 7674737328758622568468) (lf 15369576643) (lf 15369576643)) (lf 16040935654) (lf 1117004865827602456)) (node (node (lf 1319063) (lf 1035940071327055948) (lf 1319063) (lf 1319063)) (node (lf 1053962173263995074) (lf 7969786161343779700768) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3178761) (lf 954848888681562140)) (node (node (lf 12416589991) (lf 5460866824533992112136) (lf 12416589991) (lf 12416589991)) (node (lf 48934106603545) (lf 108864403341382) (lf 48934106603545) (lf 48934106603545)) (lf 918820090991050763) (lf 8855473077860397006892))) (node (node (node (lf 1155085) (lf 8043699250522946633782) (lf 1155085) (lf 1155085)) (node (lf 64874877435926) (lf 7969759128750899150860) (lf 64874877435926) (lf 64874877435926)) (lf 135805189808295) (lf 1053936877918584856)) (node (node (lf 10256777044238822162438) (lf 126450683002944) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026932878649868420) (lf 104465953898518) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 974931) (lf 1117012562409111576)) (node (node (lf 4362346513) (lf 1053958868151484500) (lf 4362346513) (lf 4362346513)) (node (lf 6375989323) (lf 7674755349754201849888) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 6715425585324827770924)) (node (node (lf 102815948431523) (lf 6125039683181291503624) (lf 102815948431523) (lf 102815948431523)) (node (lf 16644776148) (lf 999913478834339920) (lf 16644776148) (lf 16644776148)) (lf 900818886352863243) (lf 954862082686713908))) (node (node (node (lf 1140957193) (lf 8486484158687564480566) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475188) (lf 828744804740546580) (lf 136351858475188) (lf 136351858475188)) (lf 66528037642313) (lf 1035927976698888216)) (node (node (lf 10404368996933625331722) (lf 8043699260418551283784) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933703852103) (lf 6272613645666841002010) (lf 48933703852103) (lf 48933703852103)) (lf 8121147479) (lf 9150359765465805717532)) (node (node (lf 29140078338083) (lf 1035947767908483158) (lf 29140078338083) (lf 29140078338083)) (node (lf 5839167571) (lf 828759099599880230) (lf 5839167571) (lf 5839167571)) (lf 3350935) (lf 900814488306450476)) (node (node (lf 24741830492172) (lf 101164197412872) (lf 24741830492172) (lf 24741830492172)) (node (lf 1826911) (lf 111063425941578) (lf 1826911) (lf 1826911)) (lf 1080966172666970123) (lf 8043699249423435006004))))))
set_option maxRecDepth 524288 in
private def p21871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11bc4924ceb87020faa664c4790881327e20f843e89c3086c14e426399920baa12dc25b09c2098a50fc021068a0192314c03901a1189e22e81b681fb025c07e45438a861532024c087009118960488097143d187e0208c9e8c370d9422482ec8c230a340f3460780c20d322fdc06d027517561bf83b90731170e20e843c81ab065412840cf81aa004c06745b1894e14b2092c5d50b86016402b85b10249175602e80590baa340430f45d58c0e34ac313805700b633ac02c805b0bf6043469586270baa016402e805700b6349c51981e31a1a18922eac61b0c52348402c805b0baa04e408685fb850e17ea2eacd2d0baa01b43084d2d9a32181a693c05d00b604bc69386251a5634343134d2b8c3614cc3144d278c3618a42998d27066e0fec2788d29897a126a693c6270c23017402b8cdb0c2116c60ab85b09a4b0ac417a4d2380da0832172c4e5087d0b6e16d801705c9348629986269a3f00dc1a98d1d85560b7268dc3870751346602b805b19d1068e0d1825499df13ec6774d17844e097a68ac4f1088a00f415682dc9a27063400f4d1183c60a5a687c3ff07ed3436253848e9a17109424d4d09866e0fd2683c10d07ed341611282469a0710a400f4d0188060fb267fc4fb0a3933f61cc84df0a3933ee0ae841889bb137421d4cf98852109c00f461b8c3633de27f8cf587861472679c38707e933c627f851c99df0edc28e4ced818e0952675c5d519d3086c0fe4ce7833a0942672c1e30939338e212844499c3078c1484cdf84520a2266ec05d00ae336e1b7834899b3016402b8cd782b6049266ac41f0921334e154831505e5334601b806e999f0a9c1848ccd85da32ac01f4ccb8856126a664ccab00950776015806e82cf07cc0b381dc94f312f453c84ba996f10cc65b445987ca1022229c01b013a027c17d82b588a6116427b42b3856a0acc27b4cc7917e0b72662c22f04a1327664e80649987107421f4cc1819a035404e8250997f12f425d842b094115fe2bf8574997b22fc1704ca38422112c26284b4994310942504a798856119a539ca73089e29e2649c229050530c615482f28af30aa416e421f8422112c26285790359083e15482fa83bb083c10f81dc941f006405182530351150e2a18048917f0abc15684f68b4f089c122434786da0d1a2d1c381072d09ce1d383dc84d709ac27782728b43328c17645398086324a29bc2110a710d7e02285368663017419842ef86be0bba2cfc0571941166645f8c3082d308540b4404d861a283a01fc03f0099012601f8048809f00fc027404b807e012a07ec05901f9077602d81dc81ff016407f410180b20402176c04505d9018e02b8062865f017419742eb808a0baa06fc04101bd037602080dc81b7010406d432d80ba0cb2032c05700c9019e02b80668ad7168c2b5457f8afe16822cbc57f0b3116462c8859e8ad316442cb453b8b4e15a2008c53b0021318e01c8c6299770ac41794c578062315a65cc50909d132de218801e996b026407145a5880a1eaa2b0c5a50ac132ce04880e501b532c600d82e2995f08a42744c51806231422a9c5050a5906b602181ac80fb154c03e4cad8706311a655c5810a7d160e2b185828b17169c2c54c9f80fa327c06e4539810e0d8c2278538995300fc07580dc866312241984539861200fc29c4c93992606b2028c03f00a1167601f859c994f05b41044ca5857e3132650c03f00fe018c0258c9d8a8615323a2c38308020faa363c13d027516262c480b1016a1d122c4c6c70172190a2aac55500f9161611482468af714142bbc4050a5d15ce237851a850b08b4142457184520a122b6c229048915462d185708a87168c2a1421f8aee15ec10f454f805a01522a5c5a70a9505a602d804302d232840ee856f0b4e15da29ec0431941020604081f9043d14de2b685730a6e14f429f8589193914e603e854f0aa214dc29c853f0b0a327664e804c994715cc2c88588994305a40d642ef854e0ecc177457b8b4e15ea2aec5a30ab9327e2ae85a30aa1327600282ec8ab316942ac4c918082009404280eb0b3b012403e8c910a7d159e2ce856699370c4c16f4c998b4a15b22b1c5a70ac5325e0b681ee8b0316942c0458d8ace16742c64c958ab2169429f45578b4e155a649c57300fa14f42aa4c918b4a153a647c4fb0a593236281852c991713ec28d4c8982ae1052643c4fb0a5d321610c829c990708bc1294c818a0e14ba63fc15d053d31f60ad829e98f7036412f40a98152029c27b4c7985260a5411e81e898ef13dc63ac019003610d2639c17903d131c6283825c98df0eec636c37f072d31ae009801b05b931a60b7816d052d319e14b8c6582da07a2631c24d013a032a508c2b10675282e1588340941328245088301141528265078a15060a28222bcc21f0ada16942bc4c6189ee115c17d4a0f86160bfc507455f8b3a157a62fc23104a105c60b7817109ed317604f839098b714342944c598806105a62bc32100a9315604c80cc989f0aac6274c5385520bd2628c31f00a9313e1a7833a989b069c0c9801e98971404624c3d50a39311e19583e8988b05cc0f34c4386560fba620c4ff078e147261fc5010a3930f61c4838b003d30ee28e84e1048930e610d84d0986f08b41414c3582e606da619c40107060fa245fc3c307a222fa618c8e50782230a0fdc21b03f5) (q (ReplayFast.packedGroup 6 0x50414940d383b20c9c06983f709da13c43a7848f0e421c8c40584bb1b9a0ccc0ec83270b120b24179846b1a1a2c1c4b94723901e3434408472183b20c9c39188a30a661c8466a8dc319ee25ba6e1ccd512b5228e0ec880b9926228a391c1d9064e3764405448f81a61d3c6e683f709e213b41be83270e46123c6e184bb1bb2076466a84631a1a2c1c4d64dc38e4207641938cd50a66375a247c1d9064e370c24782c91a1a207463787f69b8707641938dc30e430d3c1a987209b8733546e1472381a61d3c3918dbe9bb3372c0f7472383b21c8a454c929125d1c8e45487230172175263dc0b918f51c8e64987229153324c4544dcb82da11123a7c3f7071e0df43a78dca8eb30ef4678474f83be07646ed8333064e1d3c6ef8dd90b111d3e6ed8333064e1d3c6ec8cd51bca175405c8d0d0eb1379666a8d0d13151d3e00f874f01720b2c1cc83c90772245a6f1c0b91a85376e2998333064e007c16b8ddb19aa375c2bd895a9baf37846eb857b0e9537862bd898c9bb7376c6efc57b12bd37761de8c3e9bb7209c6eb874f8af61d3a6ebc3cb1ba302e41cc48278af6265a247ccd5091e129c4134dcb87ee077c1c781d91b7e0ccc1938cd5003e0b5c6e1c57b102d36fe2bd881a9b7b138c1cb4c9782fa092a450c3b9132d1f5e05c824a81a70d3c069458999aa34344b640d387e60c9c08980d30b1203e40ec880b1b7a335466f88a081a7044c1f980d30b1316246e747218e42136c10084448e43135464b820c8b1313ac144c1990889034e6e580d307e603e40ec8327027a0a246e785891b7e1f5c66a87210172375c6e8472199be1c823ebcdc30fad162629085231bb6162234dc1570d35376e66a86c515920f341dc86ce85130c9c07c81d9051116262c48ab1151a103c55a4dd985ae007a6ebc0b91bab056c0914dd387920ee43f8462f82ba18ba6e8ccdf18f622626e7c17703dd37360b981ee9b9700540f740d38136034a6e4c15b11f1371e1e483cb0772246a6e2c3c907721aa26e1c0b9073d37061e186c09b7f0f2c1dc8cdf115536f666f88a29017202c66a880e95932a4c560840f159136ee1cc87d989ce091a3ebccdf0e450a263ec849109ca107c14487d68fb30a1c3ec4db987920f2c3fc4db7958610345484d5f87960f34337432f86c20cba507c099141d13f623784fc8a8b02242a24d21894e357a0c2c02503090cc62378d2085df0d841984045808a0bba2cfc0210b3d36d623685c2996701046594db384620a42639c49518e536c66d580709b5f0aac19e45f9981e17e26d6c1cb09b536ae00a81e887df138c1f74da9821a0fe26d3c10d182f0fdc27a8296981f016402d8cde960f10842484a49821a368a51ec4f308cd285627a827086bf08c4149400380060d7a504ca3d14922c1a23fc47b08ea11fc4d749298952129c494492d925a2822026c92d142a013450c492d982e303a492c46d08f611e44964923924e24944914da583c2082a6d1c38707ed368627b88bf1b3f10bc00f4d9d82e607a26cdc431066a126a024c023009136660b581b69b2f078c10344fd89fa146a6b4c22709d116362288d68865b0cb42c680fe9b2b04b40374d93896e119230fc08b0c3d28f6090811b1479364627684f504e9363e1d980dc9b1b0d3c6278d1b05b9362e2548c8c9b13361c1bd4c17860e0c241818c228a7b085429e4c1396920c0c5a34c0f981e0c341878c16981f303c1888c128a73108c222446982be14e2232c46909d611926c3c4d903a9361619b849a9ae305946b84ccd854e0cb21cdc1830881003e1bf839a8007003c0018ccc9b07107421d4d818a0a14ba6bfc30317a135f605a839e9af7140c254852a985f27ec07689ce983703944e74c19983203ac0788a7e98332a340738ace93a7274c07289c6973f03ac5a64b9d93fa2b9c0738ab4973330645ce8b9908922e7a60ccc2f1832112c60d4c2f889e11446174d79821a04d26bbc0eb01e22a026bac42308cd161e05a85d48a8b15142c3830305d600140254d73892e12642304d71842214e21afc35f035935be27884f502f535b611b82929ad705946b4c217035900ae01580548b230d4c2c7c2ab06750cbe19784b50b22163a080c3e70201037e04b80de9acf0ae427b474180760b7c17183a7064915562aa84b48927124c385c2b906791b1638586c50c7e02d43a046c5816202e4362470b8cce1c2c059880a9acb19fc237867c9ac701840944d61883e10ea6afc3e909c6122a28cc4fb0a313576271843e9a3b111401e8d1c9ab708d4060825487d3100c1f44d5980da08226abc2bf05a2007a658c0131961355601b80749aa7065412b4d5187a214726a7c509084213a26a6c22d1a550db61b684ca9a970dbc2094d4988f2146a542c19d0889288e5468a85023a288a6a3c5010a3535161138d409a87089c1234d418162091a2aac5910aa934fe20f843c98f70f2c67e450b8a1631ea69ec37f077e0e6269dc32b0921333e0be856c960700841ae8cce950f2c0c5434d338702100c6234b039a662a3c08f8a46950f2a1c5814d3988060faa69bc3cb187d34d61c08398950f2a1c0908a389a67046c08e8a249493047c5244d31992a036a697c03700e134b62558c8c9a57076c141417782ee05e427b418582ca0612100c2011a4f05b40f3402f805e0152690c47d08f224aa492c47308ee) (ReplayFast.packedGroup 6 0x24741b78941930224be20283c1082524061668403120224bc1a6841700be054c09b813b01f202b43ec83ea925f0dbc1b5892e92030b34169895312020dc420983c1128125562998955135223dc498840306d6105c0ae86f09d230b341698e911d6233dc67f83d112213ac66ff832b19fe0f0c1e888fc9d2313ec7484eaf894e14c2756c3d50d9930761b58c1c9d5714440d9842308c53aa620288da9d4f0cac6d84ea5847e13da64bc0ad192d06d611b84230a2213dc61e81b51d470bcc2334ea1829e31e22c4c9a310fe25fc25385070b113a7e0de84649d3b12ec6f44de580c23792729c21b1ca53a6e20284129d3312a4267c21b099d36ae6d38d131b553a5e4b38d7b12e13a5600f823d1b4132262028c889d27140c25485889af7100c6bd4cc983063322748ce110a393a3e25f84da9c17100c705499f933e1c8c4444e8d8a2210bc27b4e8b880614ba744c1e9052d3a1e1b5841287d3139c1f440d381a6202a742c147052d3a0e0c1843e9d030a540ec84909cff13cc1484e7d9a3639ee1558e7980760b7a73bc47d0a3539d66d888f49ccb10a40c684449cb710a40c884449ca332ec23248178076032a333c6671882205a682c0ad1a09392e0568d1a9bf7350c61f80ad076e0ea2069c0d3070e044c1fb4df5807a37e26f6c18305c937ae11b850f09ed0cfe155833e9ba733fc1ea86c29aa30f0c4ae4d03990221ca65cc381190b0dfc4c242e585ca0912069c0d310152dbe07c81d9052d257e25585030a5523561e485a2917b060c61d478189de13cc230473788062dba394c369104d1626202852a8247089c65c40d39b5e048c06985890592344c39b85330e761d222c4c533064e048c069878111aa1ca46d381d90b111e0609180d31b5e1cfc08683f709ea0a4c0a08299026e0d4414e82190f02209e25184da8f0314b46fb84fb10e5034e2998daf01a6048c164878111b21cec45e47819b5e034c0918e4306660c9c3c0895f12f236c4413897492bf36bc16484fb12be3544485495f9b5e390c1998c6f02fa257a637c44505ae340a4afc34f064e0914272848b0946234664284da8f0336bc06981230592204c3f7873b89f63542069c53301a6048c63e873b0f0231bc46c88d112bd31be67f88d891a3335c468473b9ca2048e29981228543141c2bb41239b5e0a8468982c9024637bc39d8c6f0ea5344e08683f709ea0a4c1a988c3828204da414c2370ed71444138424982fa1112091cdaf05420b246f7876b0172048c193853311ee230c1e483991b62139c47a8e5b0491048e3b582a1017236bc16485331b8e056c0918df507311dae6d782a1059220a43b587dc905336bc6f782a10592374c0ad8415080a14cc40f48278a720b5c68945d58a22392a150cdef054214cc41342a19bde0a840698327105217546f58cd71cc937ae299870e905314cc6f045d59bf6369a150c0d30542175463d88291bd6060c3eb4deb8a661f0a414c5331365175606982a110520c9c2ea8cd503b202e46f58cd78306327a2eac0b90a6617544c6482981a631ec150c2a10a6637b2150ccd705411dae63787e0854314cc15087c71a6e1faa150c327105233540ec8c1701f21dac1508d370ebd335e29983271052335c66a476b85421daa66bc1d91c610a860ad8cd703ea0a82414cdef105139ce28485729ce3060c6614e6f806a01d2736c22718e139ae2518e6986d2086426d4e67894637da732c5330dfd359e0c185a6856f0adc6b34e638a72398623281b909b5396e0be85389beb0df407c83f69bd714cc60b8deb0f1536c621084ab091536ae72d8dab1b6204346fa4e5f8946119272ec18303ff01840ff4e5b803207a21a5c0610695396601a806e9caf089c723495f8786257a39fc74909f614741e1873e9cab0864729c15b0545394663e87de9c9f08841034e4d8432081a725c1b308cd38d61108e349c9302e47204e4782fa09126f6cded106139160eb81dd83ba0832721c38f022a0fda720c7d9073938fe1dc89889c7b02e467e4e3b877238ea069c0d31b5d38ee20284149c730ac419e4e3789ea0a4a71ac199040d38ce1c184e881a7034c4054e31846e0a6414847cf987e1f3a717c57b0fc138b614b81470521034e0698113182d38ae03582089c53144c27b4e2780aa0742712cc3d07520aac05f801e9c471414710c4070a5d387e287827b0a5138760ab84189c37100c643469b8d361cb270cc3d11c2f0f543564e15858e0f82709c15b0c8538461e883d50d61383e1d4809b1c1b0aac00f4e0b880a25f2704c09b0195381e66984649c0b0f0c61f4e0385aa007a700c0f919bd266e255899a9bff100c1f48dfd89be14ba4adc3c312b537ee0ec8cd49bf308841064df78a0e14b26fac0d1027137ce00d801701a10ae615c83409be30dfc4c143ef87de12426e5c1791b95376e4048ddb101d37be1e58cfe9bdb33fc1de881a9bd703e46ea4de9884637626f3c0b91bcb056c0944ddf883a11b421d4ddb9a4220426ebcdd712ed376628684609baf12a44b8492b894e12ac4954dc5894e12ac4b94dc3880610144ac4d39879a3712496cc5d09ed228e11084da809b24b402640d381a6202e15583408e9f11f4645472388063202390c15b0829162666a88d0891f0e0469c40d381a601b4247810702720fdc1c781ef002a0342247c06d021a04dc1fb84f508d7))) (q (ReplayFast.packedGroup 6 0x1dce11887728d6f08c43fa8e911a661adc222477384fa339a35bc1091949123e763848e87930f2464246ab8ff62024407832b1bb50f261e482d70a660b0c355817f036a1adc3b1880f0fde20443b987de8d6f0f2416b853305861aac0bf86b710421d9c41187f30fc61dce1b884a7099d1ade76c8c688d573b24257c2311d0a36ca1e4c1b5095e0f2449a88fb118a100c36086ab0d6d0f26257877311fe0f24636893a8ee712bc46a88bb080634e435286ab82ba1052257c1b5095e1aac3b9836b0d82370c20946c187820f4c360477392160cac690853312191aae0da834302fe1dcc1188ecd01f2123c257c1b50d5612bc46746ab8f6a1aaa3fac0c3034e0952355c6ab11820f340ae84150f6f101448847b5836a05fc3b9836b07922504118839706fa0dfc1cf80ad04aa069c74884f70a1a34b44bf47738ee61ed4407832b0a66376a3dac8d512061fd23b9c8090fe60f24636881482ff090c0bf46c3802a00640684663821a3baa2c4ced3006e04e2257c9090d8612b61b5895082ff06d40bf8469821a0e467508daa82ff06d43db8469095a111c21183910cc616240bf84a7095e37dc42344af9bee1dcc257885e82ff220c3dc862111d6089c0bf85a68b13224444044ad88d21edc48f882b095a1ed4696858890c3129c6fb47b59bfe100c195895f19022182256c1b5120203e4256894711ce34b44d187b5094e12be1b784ce895b37fc201848f0656257c49b44698a66247a0bfcdf718e20a7c0bf84af095a11a2440cdff091e100c1958c8110b51ede48f81b50f6e0e442118881112303e47734391923e108c0da8deb0cc624040848391084637ac0da8d148cc7108c16b86628f6f14cc0da8929123a25dc3db889101f236e4774491d836a31a407c82c9123924a629981b51252240407c89770f6f123c4a489a7134223a43db836f1d3124a616482371d0e03e40da891d92ee123c4d389a111d224743db8475125122064b3848f11020a844c0496792ce1c8c4374da98a062452494c21b187213341b889289af7005400c8da8912322044488d7b11153bae27a838f1d1200546d44ee98492169a480c2370a1e3a2400e89009dcf3a1c22282251c8d31a616b8c6887230afc1c84ee5864e0d22771c4a70a0e14aa770c4a70a553b7e2bd89989db702b409a491f990a043448f8edb1d0e0afc27a8edd867a0fea76dcc85123e3b6a6d5c10d1b560fe276dc1b5021a36e468e8d1507f534ce743823d047e355a642c91f1ba634cc0da8969190a0ee44c24c85990a0e5a768c1b108cd34ce7688edb11420ee469989449db7168c768c1b51da1374e70d8def1ba5239e69688e6928f34b44a34dd3836a374a76cc0f9091d3b5e0ae82a29dab02d435a4ecd9d9a3a22769c07102713b464bc890312713b3e25384ca9d9b005400e82dc9d2310a42138e908cc70b0c3314c699b7211141618c691d21198e33184449d2f0f2442c49779d2e25da718c2270a0209726dcc4f308523a226d4c0d11d6d344e4bc8d2d12e9248649087f90792204a490cdb907a21fba48fc91f1242344c6d4491f9c6206d416b82c3123d38c616182d71d9238c2611cc2316d2103c615490180320e444804ecb92a60a426e3cdc71d2a1b2c1e289629d93372c7484c4385e6119248fc9531d220064214839109ee144c0c6853890570b5c1618e9100320b0c0c68c6e8cc70634748452592c60f0448741b5858a0b6476482d3059a310c2998375123e0b6416281b5081220ac76187ed0cc630841d08e91120214945ef4c4385b20b146218ec98462031c12a81931d21310e621891f870e043448f83fa8fdb0dbc1b887ec98870b1416c8953036a0b341698c431d8f03e4743ce891b960a5a621cec51d86310c74387f512061fca621c7ff0ffa0e0c6214ec59d8a0f441e0881e9d8b1fe41e187f09d3b20941e18814983b10042094a0b89761182331ca0b0cc60f143f84a0b87a60f04332482b9d8620ac60e8a0b1d3930764018823105e1fdc1958c1c9057200c411882f1d4e20aa614c4a718523b0e202840310293b0675d8cfe9d7f200c4118903105d3af62bd881c9d770f541e186649887200462187fe9d732074620866c9d6f0a4c75ac1410269310e3a28c430ff93ace4a982929d6319841e287b29d4b1b7c1e289849d2b0f541e183d10d513a464a9801f184b04247444b57984a300c2088b56984b10342058b529777103c5dd495596aa30042078c0692a708f411f801e929f14744a6c50109fe21120dac1b512972924490c10d1d41247e1698dae836b10240da4903865637fa480c23d085213da20cc32b1a4106d616c82cd058a0b4c7488901036a0dd448182cd083224842028505078214ac253891e92430b3448883d30d99106649082cd1296104c202841892970dbc1b5891e8833248416c82c5069a106402f8153026e04ec08483a5074e260c2538c25097226142868e9492430b6416682c505a625344a588ff094e0dc449d8405078230a461084b90742108c2868ea51d29240e2018dff0656248475782cd05a6240c1e082d312852486201895f059a0b4c2098921094e0dc4295850511f924861698957129e250c28283830a560ed425182e71bd106d629981b5129a2484476836b0dbe25461e98cfa836b100c6ff895f065625440da8c8110c9240674882cd05a6255448089a71292) (q (ReplayFast.packedGroup 6 0x2eee21284d51a3a342a4c2c98519c52cfe5bc8a6903f22eca56acbbb167d2a0e0b681ec93ab08c41294985884a34744d1466b930a19ac4cb489b8796226a4e4c9d5152627240758a8293d3024406e49d5935227540788ad49353039407389e8934f09c40a5826c90a709142b68227107920ae201882a87a30f4442947cf8a0a1f3a4d2c5071a2d268e21289a1894205b44a14989982627824c1c38f02163b724c0c10707ed25f605f81091d6d25de25b8d0a90a7214c1e5885892b7313449d895a92cf144449b84f692b702f41294959880a22aa197c489065d25464a181ec91370f4444d494b84e2029427b494986020c3c4fa4947888a13cc128494383ce12824a0c44509e6109c2148255127b02f400f493b846608d400f4931858a24c249bc2390476007a29bcbfd140a2edc5c9853717e924d648184088a6f017429b4931818e247a494cbc308222d1248fcd5b04aa08cc00f48b7916e12ac45a491d9b9607ba407c525101d244661e801f017e0ea2412c813104a23543fc490d8a62323420189a4921701b41ab49099d2e21ca0dacd390369240e08383fa9203100c47648fb8a1e23ea47fc09d013e13da252c4fb094923ee11d826c91d3109414448e7871e0fda401c1e31006043460b88cf829e0a52401c8e7119d1fde401836b0fed239e0f1806d0332082a467c1e3118b10942c784a0901f203c46c45258a4a0ef429283cf0d3121be01a807090630e3419e4525919a0f1c34b43bb8a4a0f341dd480f91ca0efc35143bb8d6a0eec36b47d3821a0fea3e7c50313251eae0ea802f039d1e9e23889ba8cd70cac4a2465f870237c2266cc6d132d1296282850710f911a623684a5099905fe234865f02fe19ac4d987ab078626223cdc3c30f4d19ae3cd894b0cd611a40bf8cf712fa240c67f893d07a20b1c48947a787aa1b3a3bac3cb12b511a6234823f047a13d432f87cf0f4e1dd41db83a9018a1f4c70882bd12a51f4e378801f07a60af4498477588d21f3c3e9880f046e089412281830ee9203e3e987cf0cbe37b43e147d38f9e11a4118865f0fa620c23d3c7cf08d208dc118866b0f560f2c407886f1ace1e9a3e9c237187e1f4a3e7c8c50cd6107c23482370f9d231623482311d8219aa3e7ce8310021f3a3d1c7a319fd23060388136917b10b46cf48bb885e3b42448c10d052521d60be843e88d319ac70d846890030f541e1865687d7091407c84e707d51dd661f87748f9f33c461f87708f5733fc33547a38786357c403446988d2252c335888319fd11a633584fb08d21d9c28e83c3079625623b3c10d0d730a6414944698ece19ac35c88750ece19ac35c846910021e8c3ac87aa8ecf19ac35c865f0ece252c74e87ce8ecf19ac35c865f08d21d9a43ac94b1122200467a87aa900320041e18d6710e91d9e3b38e9d10011ae635c879b8cd637bc3cd48a1987a0ea2448c4ff0a0221d2441c3c31d591ae606382550cbe1ae40cd818b110230f41d482bd07c122060c5819b003d1e6e335879b19fd19ae32f857b0cd631fc36b485f8af621f2417c17d193d20ae20289849013100c36f4801917a1f3a266cd3f099a07cc3f947ff833609523fdc1d9094612323d7c0f91db51e6e1ea8dc08db709e43cd46b980323092355c3ff0a5d198e1958cd48cbf1aac32f86630d72240c2bd87ae8d731ae436d89030af6238236dc4031b02231a331c65f0cc61b6c366c57b18fe1b323d7c53313291ae620187af1b021ae23d7c40302ba10541e2853312851e6e06382528db714cc475465f8d56198c32f86da89bf137c1f546db8ed21ffc4048d8111c1197e33186db080613843fd879b0f5e197c1b788208ff7100c690832b0ca6206c3ca46db8ff6200436d4821878a104a404c4031d5d1ee61e68d7c8f63100c2984785816a092a3b0c27d0a511aae35580f90a66198c3b0878510121ec43a287b8901316943fd87451d5e1eba3fdc5a50cb2206c3d547858f061d143c247618d5603e433185330ff6202440a87610dba260c40dc15d078a105240ac403080a260a404c8010db61d866fe83ea8db7086c76b86cd0ec21b6a400c21b1dae1f8a3fdc5330ff61da43ff874507d6238426f8ee08fff236c3b088e88ff7238c3a288ea8fdf141428388768ec3141477046b7894e1fca2d2c4030b491aae3b086ab1a0a1ada3f1c403080a1b323b4c4031d511d8633186ab04621adc11f85330ec20b1c3f747619b7e1024111837b09761fec3ff87610fc61da23ffcec31d7a129c10d8bbc8ff71fa43ee87e386e230a235bc135028231e2355ce89052e14cc1118d9d002a319c35587e3058e389a331c6b70ff60e1c33147fb821a3a8468347f3883e123235bc231021a1ada3f7c2cb01a11f8e6bd8e888f6b0ee46364773816a350a360c2b305f51ade63386ab84fa317a353c135026e0e4601980d0836b1b0448383c50d4d05fe355817f021a06d41c846ab82fe04341188e868cd715ec4724349881e0d22247c0a501c50f2610d8ed682ff374c1e482c9091e05fc0da8979135222842d1417f879205fc33586b7104119ae29981b502fe1dcc400880f105e0dbc335881b079a3072247c3c90592123c642817f0ee61ffc355853310451aae253836f0ece133c3f1448f87920b24642817f036a1dcc24785330d55123e1c0848f046e1ed42998ebe8f6b100c6238ee30f91) (ReplayFast.packedGroup 6 0x47e549811f13dd2ebe04d809f07ed2e9613b8cc4960312dc6654a93824227ba545c9930dda0efc4ba44df8806137c2954a3794562a2c08e8a9293df291408d8a36823f047c58049cd985e03dc0758ae48a8b273407b8544939b27bc07689cc9743025c06e4b9f82ee079a5bac3f10b1d2d5e1f2858e96070abc16f4ae78976118a001c44f00052b6e010804a92ab0c9c1fa479f80b60164519479d803a006c12088be8e5f19040ae872e8f332d5c4aa4797827e04d23cac02d01a11e4e071801300a91e3615882fa86b71014130c26102ba056c31d42618d32055c395404386ce0d6c20940418082010c1304653866e0fea1edc3db0f3e194c67887948ca71e541ed86530f3d1dbe01e81a887b71e541ed82a10edd0f6e13d853315ce1e543ce878d08f61e5c23a87990846101456d8c810f261dbc16283da95cf14cc3ce879515b61e4c1ec8c5b0f3211b4166879695b71014282879d077224324a3c27d033a251a329c3c70ca52a160638c828e1713c438583fa8db708bc36d4a5f83661444526c42b08c526160ec8c9292ef0ce41fa4921807a383248ec35106f1243620984c30a55226e228844b17a5209601180930236021407f882500951f4e1d689e8854f0d7415382ea8b4b0c4c61845a1812603fa2c6c425093915160758ada8a6f10ac672442995ce2e7c4fe42d786ca059416b43d1864e126a1ddc49706790e8607d8744865f08b412e432d99ca078c73f42f586b21512159c2b318c10b5e22885a10b19098e07585450606157c654800d0002098a15cc03b18d6033213ac1990a71099e7328d5684cb08a46a0421588462a12081cab313f6039c57240a5814a03f60ce844509e61fd44a040a585ea029406fc06d033237e2052c2f505a60bd406f82d71cca0b0c00f80a509e21094211844301fa239c08583fb1a3e050c5de40fd96ea07b427584f309e2007c17b8103057210246e3808f07c60d0c08c80fd179e2f945ec8b1906c60a9c1f3832c81fb03842048dc707c60d0c26080ab015a099c13284bf04ea2ebc5cd821501f909d66e383a11055099e2048dc707c609d40df826706aa29342d28c0684cf10246e3835702622552052c0df014a0bd473282d70586007c1c7810b07f60cdc1a788e707fe0cbc1ed8266865f0ffc2228267029e038425f842909b5099e1f1827f05362f1464083d0814b11140be80df0776037c17a82c307c6243473282f505ae0b0c00f8267014a028c0708e2884cf0bd416182f701be0cbc48e844505ae0f8c3e9893704ce13b462e8eb504de06ec13a4267881211141f18537005e13dc134826717122f9c5728be5179e27ec22783b30612245229bc44507c6202c5e281c9037610a420483e3181214dc60343bb92420eec2b6889a923b399417a82d70586040c00f490d87b61f4e13f856585362f12214c1c517490cbe73280df1742371c0f3849d094633fc48640fd975e30546168c2b1736307c22782a7065d037e17a8e6502fe0b5c16180df066e1f4c1c7801e81bf05fc17a82c305ae0b4c1f184250502399408c8c1d12a6007c0848eb7013223fc6e3840901be25dc68f8c2481bf0bdc289825904ce2b9458c8bcf17ca03f41d985650aba037a17ace6505ea06641108e35088a083427984eb084e109401b8cc712fa24721edc51103663a8a1d0ccfd1b850bd61ed82c505b23994488842905ea128c1ed83a707420b1416c8e6508463b4c00f80a7121313dc27c852c85eb0bd41bb84da88530bd41ed8909130a31e217ac2f50a7206e41ed82c509aa310a17ac2f51212297c0f583db058a0b6458180bf126e10a400f4ba584d606e422284f309d609ba581c2d90d8d10a6214818d035e05ea17acba5038a06e40e3818d033e242452f81eb07b60b1417a83b712210bd603886c7017e0e9c17a8e0d16051b1e03886c71da52e961ed844505b210a45bac1b704fe01540e94a5f87b624244c2c425088a0b1416c8d2f031a304c4d189111c1a0e9c473810b028604ca412c5630a811f3e27d87ce8af3116c27b43db904a0f6c48489850af231e21edc909177634bc0f583da8af314e421181b310a6067c2bc43db94be067c22181c70372071416e8d1d05520f6c6e38b0397ce2f3c5d28a6913f62f645c4835d0612113c03f82150005297e22284f309d6331c01d89358d8e04e2412cd1512122c0c682817d088634745ba8dc7126a297c4124d05888a13cc2758cc7006209fc0eb4b0398d624246978d0502fa067c221818d038e06e40e28d1705ba347412082a9117e144c223846509ae0f6c5348be717b22f3c4fd8bdd01062c0a682c539088a13cc2758429198e06dc0188d0490a71444233482599fe214c4124d179242169c1e84d0584fe074a484c17f084a11140cf818d12120b144be4cf59d2a33fa4bec95312f924260bf8425088a067c6358c69020a3b4a1e8c3d1121124c616c893092fb25f400f4ca5896e07ba642c13b026e026c3144c7986ee3a3a634c03b01a130a60a08132984b051c4614c1d803e04247594c1b86d63a6a4adcd2b132d069e0d3895a983330644f08c1b1389305e25b849c9827163c4d14ba1884a14e425b89a3093a2dde6228e5096eb268c6714a658292053c1494a5f9a2a36bc1fa4a4d949a2e8453281f716ed293652681f303f2297a526ca4d03ea2dd25decc6f021604da473c10b11cd)))) (q (q (ReplayFast.packedGroup 6 0xbd2796c4f507513cae1f2833a9e5306546764bf7833a338a5cbcc0d172e113c5fd4af197ee2bc2448c23111213c9e5fb8aee97ff079414b48cf83c6233a5cfcb9f09412eb66068bff09122eb25b6cdcd040d2ce65b68411184d2c6e5a784c9167128ee02b805d147504765a68a6b023a2c6a081cdc102052fde5fb83b3075a2fd25fbcbf7075e301a792c2f10f013c8e27b8f21871e0e3400f4eff9dfe2ce245ec4f111792cce5b88b5d08a22cca6ffc2191bfd3c7e202898a9cfb0f8473e4d25862a349278ec43303c2127250ec0ef14392dae0778b6a966303bc5984a3d947a27ca78dc1e30411045608a838f0155288e0b28a2297430eb45d04c4381a633ca553caa716c6102c6114aab805a310a553c40d1845226e5f7889b171907d63128aa703ea2aaa336ce990c8a02e43364f199e323c6c34283bd0cf53c6e1df83cf10f93c6633c8867078e21ca78bc29b17853c5674a83c50d69296e02d805714b53c4e0f1858c9e2313d41c4838b110233b2787ce950dae0f4c48d4aed87560eb45764e9789de13cc2314ca98a063a2a5b2c0fb0509270607689c09027396c6ab433186622f9a337c189032e007a01fc2fd007d02ce3378ca9016602c4409466f8d96191c05c866e917b02ac45e4b439d2e1bca59ecb43167a13145b24b438992130c5a14f0d955a2d140728ade9b9f1a840ad86449b9337243ae411b82360a7a687c0f91a1d357e27784f51b9d0ed6053811687070e0c20383b4999b0ccc6af4adb86ba33323e9c07f15b503a607487d28b43046c2d04f0b82623132784c3230a9d1e7e02b879e929708ec4a54ea58a1a118a441c8831d49283e0098a0e935303a44d44e8d84723a3232ac65503a93c1e18983769e0b08445114f038036038a780c03705560d4c16f4e2b87e20d0250ac4ed1429384e06280bf1179326e1548c9a8e63384c0ab815d0e61384e709869e899712a4265428f851e38ac4a94eff898e2d4277ec20f06493bee116850a9df332141064c3988f630e277bc76319e53bd62388d82865f0cbc0b48c3693773bd44dd84ab13793bd625384a91371367e6cf89f29de70434769442f885610bc0f7424181460902778c2c901493bbe19b8c2b071e00ec0664eed874e3b32494c92917893bae0f2817a998b2cb456e80eb13e109e613c8cc49dd3321c67f8ee7881a0a7a272c4e508793b8651784f10ca53b6e1938cf29db30c8416d426386b2098a412c0f110493b4611d82391aad305e60b81169d9b00ec6f982e09d93005400c80cc9d8f00ec65e4ec1826e00cc09a4ebf807200d409c4ebd83c638b2626c03300dd26b613c8c828f4f0e3c1c68c4c88ff24ec27b4477894216441054331866211fc3d3847d08ee26b23d3c47f136a10dc23f87a69d5f00740f3499d83c6082a4cdc99b1339068606181a09ae72c044f78a111ae53ab628785289d5312dc29b4ea1832a2e920d0c1a114493a7600d801701953a6674c80b3016a1c3274cc747016220426e0c3d51b8135461e58d509d2f1d7405888329b830f141e6896294ff2b8c55880e713f1273e202897e8207370436583b90dad03d60818e9714fe03d44e74e9781de03a44e24dc187963702581c4ed09ea09ba4e6cd0b1606126a324c9cd0c91068e11a80bd03453a461138e4719c53a3e12f83ad19013a1e18e83a8905f20bc1064e8594ca341a741c013017a3b4a614c1e3094128be19b84a0945b0684064825494570b0400f4a29819e3062492c3211221248e0a38c288663248c19889251265289e01b8e0c944b08c412a412780b2049a510c31d06ed186e184861a943b28ac06e49bf87ee0d0222fc45708be13da2bcc4550af118963128a291d062884512814f081e28b2312c9bf145e18940428e848c4b18945138309144a28747438a2b992a0142312c625144a28760a0814b144203ac50e46258c4a28aa567c4d706f518965678a2d0622014429f8559144a052c0a38a1d075a189406e4e898856125c2314e878296051c0a78a1d0c4a363c5164e8594423a0e0a08a249c9b117417d4a2b99a628aa68fc53307c12b3e0a78a249447113c0d649e1892e12fa4dfcc51137d1d8e1a78dae8aff15fc0d646fb84a2320c01c80cc8deb088468f411f823e288a32acd9903ad19265a589e101de2b3a316c0ef01ea03dc53e45678ace18b437d80b50de918b605880b30ec5159e32a862d01721922200c55f0ace037420080fe9c77044c1af4a4d896e2932713c00d05d538461108dff82fa365a6d4c5051b5137f601880549bf306346714df1836607526edc155053d374e13b8c82946f128c6474a09941228da6dcc3d519fd36ce0ae8e3a99cf09dc1178ce69b5714cc1114d9f968a03ac56f4a3d81ce2ab22c1c4ef147909b62cb8574820314440d9846709e609b2022c0450b0604026bec1d11af700ac1064d5f871a30aa6a0c2031d0934fe00f81151d6534e600d81e3047e328414b8115067534ce0f1806f0415347e0ca8206995711ec1b6422b845602bc12344e589ca0912153ccab054d345e1e786649a0b059467ec211035933c61aa8cd0998f19bc0c186e699531d2405a870e98f3207c05a86d6905b1bb405a882c98c310ac24e4c5d83b23932621c8ff003d30be0a5827098570fec60bc14907e9304e0ef8296977b0bf474a4bbb84fe073a549c01d002a3b2a4f7c42b182d) (q (ReplayFast.packedGroup 6 0x1f46082835e8e2308840ca86f50e22373418c84d308c91cee11082750e751df65dd8775986a081a3b6c3191d3d011604b80448ebf01a46fa41dd8442077437a471785923e2a38acb6d1775077661a819503b9044e0898f5e87f3044c38983f909ea2992389c11307f51c465b681d084130884106820903123292380c01b0026043c75946f781a60fe2345c46f0d9d199e081851c802319d47b780108cbb1fd40ce89408a17100c4e740118a161c04008867519fe0b1c34586f70cba199c7b146f7818e1bda32ec46f0e220f5432e47119ace19a2380c0110a2e33fa285c6751eda0b3467f80110d16220c380846f0a1612ac6fb47018df20f5434e46f99ed20a7a333c3d50cce353c371468b91060f546b245179aa211bc3ba4115847e0452285cf831dce23ba008c0111eda33fc1db8acb0cea3db467f8011059a05fc1db851711063aec28585850ada02b468d83a906fa32bc21c8f5c8a171a2c36c8d67044e1934285877c8def34bc49a46d9878620da35dc0c704a61a1e16782bd12750dfe1bf867283fb0bbc0cd818b03f9120628a810285df094412b80c3127507f649e893b04a500460088215090214540fe888319fe040c2d78c81053a37dc1ff82ef0432128c77b84da8b5f36e4318448183fa220c3888c4b0c6507f663e8011110619d40fe83290ace140428e83b70a4a0b1c640852d07fe128c3b48d1b1dee33cc6d682bd1c721d020fecc7d0cea220c24081fd0ace1404640852d07fe128c26d8ef70ed1159e6dc867283fb120410c81fd0a0214741638567037e320429683ff0946119471c8cf30ed1159e14d8161190210345a2448189021404292851c890337bc42143bd83b62cd21bfc69f0c9e353434341fd8eda20d442681db03fa01841638840865308c462f8329028e319a194c23118be319414842ef98961f8a057c2331e750046441867500220b2429c817d05fa111c2608437090216542c580af1b7e0bbc28082cd0a3a0ef43ef42ef8f921c043af84fb069607fc195832905de14b2057c675002214e40be82cd110602bc2d387130eb21c52057c675002214e40be82cd0b4e05f444187d70e2d004600880af016f140428e8cf71dce1f82057c883008333dc3e64011802201040578f8d0e5902be6b38f8d0df1010600888830ded00463e8837f0ace089c22384c10cea0bf427484810ad230fc12383b7015a02c405780b7048a346c00881651c610046113850100820042274c2270a020e1612284391bf613a2008c6bb0dc616bc36c840300220e1462347d191061f4463e88488fa3220c6f6871999ee1dc238bcc7d10851bde38b871919ae1bda2b3c675058e0dfe1bf87d10a0214742b387df9dce1f7a2b3c37f0fa2169c1bf87d1044e159a3e8c88309f6312433c45678ace091a1bfcd3711060dfc3e88717193e1c623e8c37f110631ec6df8c9f0fa10dfe441837f0ebe392437b437f91060dfc38081830e2d0dfe44183cb06fd35f637a8195044230d46be4f8d9dce33fa6a7c2271a9e37ee1be8dfa9f1708840cc8f8999a208327b3cf67040d1cee0cc8e35186a2eea33ac6750a021cec7c4851c8ceb1cec44186749dcf3b9c6404f898a2a3c3a7c3c2c504663d424a4c94913f20c245e64f85909231fc33e4f83909231f438b437f872e0e7c1bf80b90f993e067908f7f82220fea456cd4d115907760ee81d09efb23fc0664f7b884635d41548ea29ef3129c2a94f539ea614727bbcf2107e93dd629c8f739cca067c00f49559b620ffc4aa4f71813e31a2441c88319ea3dbe1668f6d8a2a040c67f4f6b862e06f46ba4f6982b61cba7b3ce59041133e667884da98df0b6467c4c41858631ba453cc7511fd1a2e45383c70d15196e31f86bb00c2196a334c66918822062441c8831e9d3d961108d969ec70f0c4c3488388de220c67f83d507861b427b0c2bd12213d7e79083fc9ebb382c2974f5b870e30aa2b3c6c50306159a7acc38709ed384e2788e131d0d383e68b8e0e9ea303247a84f5782920fea38fc4f11c260ea238ec71d080e1c7a746cae301d627e268bc03b07510ef61de8d169107220c67b8e8b9b721a62441ccf519fe145c67b83d50a2a040c4418c7d0c75220e28a8e8d1d16220a7aac09b022d3d4e1ea83c30da93d46060801e9d1b0e1c74682cf058e0af400f89670856260a7a7c79b19fd3d3667b88dc9e9702641384dd186fe37427a4c19b1e8f319c4ea8f158136033276ac3ff19012246448814f1e291fe676a87f890b33c4442c85070aee246a7a1c33909353c4633a8f0f187d2b2e0638aca9c2f01b409b4b2b99162cac23c8f4296571ab4620891295973c441d44a2b95de28140758b5493bb036457446758cea310442a4817975e205a2a2c0ab1c0506862a281a1165603bc56541a18a8a27720c7c06d027204240d08a25031e28aa493ce17124d3d1606389d485bf1e7416f4f4399ee24627a0c1b11add3cfe6fe81d28f2f05143cb4f3d818e374a75ac1471d693cee76482549e7301b410544dd89ba146a79bc14f1b453cd60a78d089cff078c73f8c28893f127c1468652893f0cdc517849f085612f2799c337028e0fe24bbcf2112ee007a78ac1a11a0d332e65d8cca9e1f3c547874f31829a05146d14d079b4e341c0ef8f20927b030c49e4f2f83c630a42798e2c9e5b0f7c192455f818e3cb467642f58abe) (ReplayFast.packedGroup 6 0x1d6389818b033634dc08b80750036062c0cd819d0536058478186490ca101d6389818b033634dc00d8c3d033a05843cd83a70582306403a86351c1a30aa601c50d07c11e6e7818d368e27045c0b0825704a2356c06482330f36300c7c38713136232d432447138536194661c8c5b0ca238341608f5b06ea1af42048712987313fc33086470de6394c3514c03874e095a389c7e31805045e389819510d61c4c06a8235046213d41198d53019234dc763811701c63bea5eac23112763abc6fd47139e1e066c0ce818b0e26384a5bbc9ef160212dc5bb471393621c4a58cce190dcd1c4e38985331e1e066c0c58d37058210c461e8b19046213dc2898b01096e0ac41bb8e6096331c4c2998f0f0316066c69b801b187a058476380e318711c4e787818b033634dc2188c3d033a382c11884f7136230f458c83390e252c660b0837b04462c6428686549633006c071892b07c219245ea82c11631382e0cd819d13623b1c00d80e302c2382c1608c1900ea18d2705c01b01c610c40b0824d1dee13dc27c8c391c161f8c2974e0b8a1a102421488151c1530e614d892b07c21924788463f828a052c14946358536058408b8659150e18cc31a86450c7e1af461c4f3b9ed21a72787cf0f10d53c4620487e3180d2d4e4958bc496772cec2648b529e1f094412b809d18be08cc7a88ef7022e32d477dc40902a132e665c83989def0ce47ad4dfb89e63a3c49d45b18b623aec2028996999b333400f48159bf6205276ec4a90a593b1e19c8c2a9d7712942974e9f82063a661ef896588122592747c335094125964158be490d321a439189649c8b15ec3684e3f9c7e382e4ff8b4f01d62ba26fdc50b08da382a51ec815085215ec36a42d7982a2e6c16b8b7c943b079c5b449bd8f8a26f445c8d4d1125196632587230cb126c60178055005a095a456ca3d15bd1eee3dd8887115a26c215cc2b90099025e04b8a1c85730e9c15c49e9992a27a23bec0c70ef92416499836f12091a96359836f0d492f6627a83891ea2095258cc4090d7a1f8c610404597ca2b945e78be917b2011458c46b19bf627c2198c92b0661194632886b09257391478748a9925622a269bc93b1a6d1af61b583710d79391674a8d649c7f1f8c5f54e1d86e22052709c2e10556006c21884a103ce03344ea4bd596561ad25c7cb8f0896113c5ea4b8f970611245c7404588a201126fdcb8306062e1a5b4c4bd09392bee65b849c94332da450c80eb15f537d601d82e09bab01fc0428a449b9b006c00b80cc9b7b18c477186448f6f100c3db4d7f8046008431246518ca21aca6a7c1bb1d4525264a48d4e9adf0e9c3bec2c10ef935961e983c10dad354616983749a9f27fc5f0830317a534de7a882528ca31abc32884690d591b8623a86e09a1f1b5c0ab8752997b0dac4ab4ca59afe2f7a4c7c25104a600e462a488b8dd2222c06c898e92d738fc4b5497192e20ee46c5898e92e3362c4b849958af62652435c86b04ad311e6de843a97b70dc470e4a37870e28dc15583fa823715c408d858496db204c0524b359d6a307251dc7211a1e37523bec77d04a528de1c38edc8dc71b8c3724a2d83b230da4e7ccd90b8d26ae706890a90d321b46548868914f26c46c589aa8d93229c06641a3834635f2336c66d1d321b220d1c7170346204a317c15b0c5d24c661e81df1add22c60ce89308e67263c3748efb11611cb60ae87328d371cb40ad869a9307220c6b2418f818e063a4a0c5151e210e0e282838284c702141314925874a3dc248fc01b130523be02c8a3a8df714147474401845e1bea177c0970801000e1848002834f069c1774877996a1e5a396c72d02ba18fa435c03b198121360f7820a909307bc79c4843867a3d6a420c8bf0fff00ec171467d8cfa147a3facec70ffe32f23efc18b0336093c45047d7833600ec12b479b9ea2220412b477d85aa24ea388c1b3134d1c067a48c5e8cfb351c1e54675974a030444044ff99160046441867d00220f1e1e58cfe802319d4441801108f219f443b84ff078e147233ec5010a3a004433e87008dc72184371467d8cfa19d616686748023004444187108e77038c65a838b07511c4638887159b721a0a388c50100223d4a36ecb650db906260c48c3c87970f2c1e188668cfb14540818c3e878f21dc1e3867c8e0311e43cd4637878621ea0c4c1df1e8105ee56f80ef13e50476441887108f221aa008c67500223db40bd811d018e0b3c15e8195123d0476441867500223db408e817b058e07720bdc11d1eda004433a88830a2a088439d877d032e062413f817b0c6e006c4928d9903a918de33a801104421454441811d0efa1f7c7b6417b987a05ec63a82c71ece07bc11f8e288413144c47f4151853605840a8411d8cea04741638f6c823b0044110811d146e136a0bdc2bd003d04760088675023a1c4433a80110a2a04741108f6d110605ec3af8715031230f474380bf0fbd05ee441811d002214540bd8e59044208247b38dcd0b4a11920bdc2210e29047600882211eda04740ca8231145a0834794806e823b004433a8f6d023a1d7c709863703be06240d8823d02f518de15e897c823b220c28a86751eda004411087d71ece1c040a0814f01a609fc1468da31cb233fc1ea87e3023a2f6c31b863d0656190a380c7010fbf0af433747d78442220c28a827f1c89))) (q (q (ReplayFast.packedGroup 6 0x94460181bd1aca038c03ac075022e1bc20e3c431038e126c06a83231af9094e3e089b91a9a223a0e3c017003600740f38afa8373007412b8045038e366c0dc825305861df415d86510b6222a4321847b08e226dc3df88b31a9a22322d8c5b10f75194614d8bca8c8710b40da8c468b63129c453442d9b8a375a129c195109106e60e382bb04ae071c6cd84ff0536094c42c82a908ca1e0412881b91aca0f845db8c0b1812131476f4253885a0aa46ec41c78552007432886430b62094c0e380d5032a13bc14083210ec1071e321804504ae19442d88253003600746ab86bb05560a6c0f686710ec213bc128817d01c61a04119831f038e1a1c3dd896b175a129c60284c917711a1e64f897113291a066048c0b15de045c5fa8449111519c600d801d0c86355c02285b10d763b6411945b18ca2190c15784ff04ae3764792846101aa13e42d889bc8cb3112c2248b908c870a6c022865109fe095c15786710c8622c44a389bb0cb119c66ec85348cb30f8c6e38c0a8ca3095c326c4310556126a12bc04504ae07f2266c3dd18b5095e154825686ff0bc41bf4257808a095c266864d0a66134c1ab877d03fa0aec3288858846b22bc44482350f790e5e6ae83968ca300ac1f1804c8c9b01140fe804504ae133429a864d0972316c6b782bb07b919363eb81fd003a006c15782bb128606544d58acf1a4518d60fe84310b3f3abc74742578c6a14cc31a8947099a011432686bb0fae0b8c15782570ca206542868467188a32fa12bc6350c9a251c02286bb099a32c407187d705c60abc15682fd04ae094427785290642075c11184bb03e20edc056829b0942080c2cf812b02860fec5e3839f1b85167e08c81371b3e041c0a487e3140e167c53846519a5212e2326c635128e190e02287d705b6031c6a986c68c7b10c44a14635808a18d4565879a8c6b01141f086bb07bd142e0de8948899b011415581fc88d3125c0f643b59a06100c4b44329896e0ca21bfc2b11a510c8e1588780863726d46c589ae84a713fc4dd8c8d04a50a060db81d284a713fc4dd8df7111d09362668978846b35344d9417b9156256c3d9415186e22412089c0ed053d01d60bd8bc4808b1a1c43581950336011403a823113aa3c545328c67052614cc0ce89d5033603340be81131e6632c2089c11302a213e4191415182261fba03ac075008a21ac0cd8195049a094c2998281033a06540c581ed046a13cc27784f50536066c0b08151199a30ac7378e3914161594371831b01f20a14348868f0c9a11a4346431b87ee2a1c1ff8dbd0c85054618d81510ce10a0627984ef09ea0a6c0b08b9f12762f5419c8e6f076a2a1c31887230c7909364358075032a01140cd818b0d0e033412681ed0a660dfc2b28a4b050235343998d8b0ddd0dfe5258c5b076e027c056831b175e0ffc640837f147618c218dc29b08121f8c32c81511756076c340424d90d6066c34380cd00ea011408985330aca054476a8bae82a31f8c64041138a1a10ac7be407590d6066c0ca868700ea044c1188f46822701d418d804510d60584343829b0226094c11a80e31e19044e299819d0336033463a809f1e2a09340c581131e4613e435583f682270a6c31a40758636011403a886b033606740ca818b02fa1a1c0a8823113aa06dc78a8a65052e14cc4ea80cd02261d8427c8e4306471db42978651083a142a089c4bd0466088c0ec89d51b9a0bec0568161076e0c8c426811309323df427c87a50d3621a45998b3d1e3e14ba434c987054222123d2c7a5171e170a3d2c39f12e61e940fd88d2909b0edc056876d0ca2138c20e839910d11fbe7be841b0ca21db63f78f5c8ca310f440a865082a30c6c022886b033606740ca829b02a2094c27a84ef09e614cc49d8b9f067218d20a8c31b10d61a1c0cd8f1502a118d6204863482a332d40a883ff0ca314bc28285070a0621e218dc04500ea21ac0cd819502c21a1c2868c5b0a661db418d824d1e2a319c328431b84a608d40718c19037a0c6c2c14651832a0a6c0ce819b02fa058465a8f7d0836367c0e38323087e19423b6c42b1efa094c11a893b01c60bc460c81bd0b050116435819b0d0e213411889d5019a2994022876c8a2f145c28d476d87be040c5f28e430fc50a062bd8656808b2134118868710d6066c4ea8f150a6a0654633829714ca18fc1408075031605843b681b707be040c0b086491e2a373428982fb1556125424c804517111db625b83df0c92071c3b684da8f370a6c3cd4b5399fe3204342484d85361a1c426879a90d71a1c4354a4b8af61a224d8ccb51eaa3bea426c68707bd1e6e0818bc48e03058434d865b14951a1e03a87010d0e094c0c58713857a3d42380c0750d0e094233fcc81111d15963418d8b0cfd08ce1118654822f2ff45d48489181501d603a80d509de08c408b856507ba045e03a80d5032a08c41198d53022e03247a882c100de213203ac11700ea1c4c11887008e2701d408b879b0e26094c27785658a521592389c713005a3304066819d00360b82389c7130a6615966e385648e270a6c27f8161196a19243898c5b097206d45aa8c0b0e62129c6e7479b80ea0f72328c29b02c21a6c3dd8b3b16b101d608b832900ea1944299829b16a51c4e3498685045a13fc33086931a561bc2328cd1f00eb045c19489b100e918d65e48815178d) (ReplayFast.packedGroup 6 0x2402087c0af018e0b1c08a40c7815e00cc14d804504fa216406381b9066e1154087816103120f8c79883a719e60ffc33f8b5308e213320dcc04504fa24ac0dc41dd991a06520dcc033008a09f442c80c7133e02bc14d83e10311065636386ec831305845aa8c09076a11c47b4410f9eb6371a063c04504fa21640638bbd08fa00cc022827d05360f8460440c782f230fc7c240af865200cc4f78b01096e311419b8e971a4e26c412a40338652062405781a3015e1d2427f818906521bd461a8195044228942578045046209f401988911e5224f41528a65097e031c17e81d109b63c2418c810310560b5c6164033815e0ca40c481dd00660b1c063c0af065206246be4033815e065451283290442083401984af0e920624022827d1b9a033421a8208815f08c4057865d015e05fc0578231021e33b4063818b03362cd415788bf055613e43b6849a821f02bc08780af037228940cd807112461f420dcc0af018601c43e881051185043e118810f1c5a079416582bb0e662cd2087c231008a09f40c485130fe902be0c480af097e2fdc0874179924e0f5c58c410f821e02bc1188e2d092a07942518189008a09f40bc823117b224220bcc19b0d19043e0c4804504fa043c512817d02f206e45458cc30d0d06e627d851682f3043c512804504fa05f405784a319fe06e41cb8686821f0114056827d015e128c0c4810f073e3234545410f83120452057c0af021e067467182cd05e5043e0c4804504fa043c27f875b0d1e34b4398829e821f02bc0c48045065209f4087817d049e062c0cd81c509b605e461e8e8682f304543218687072e330c545411589f6145c28e410f808a09f419480af0462289408a810f00a636b478a80cd06d2027c53283f70206129428e8666822b0624022827d0dc5043e51280ad008a09f408783b719fe0e7a087ca250312373405783290ffe0dcc77e40af846202bc0ce8ce31cca1932057c10f04621a04022827d021e0624118864d015e04547168179003a005417085131eb10b8627f8360822b30d4716410f86520114118863f0646093c0c5819b038a136c08a82e1187a313c24d89cd086232dc0878544822b066c08a8881196e3d0a170c2db1b360b82191c04504fa06241188a250646356c0648afb196e079424d8f510a260ada191c32314490d861a08360876b1a8c0ab87348313011413e83b509fe06241fe88910af10ff60c483b502fd06261948215076a011413e8231031219c40ca82210dea12bc512820d03b200cc3be84a30e26058427f8dcd07be040c78a80cd013e29944df83fd1056267c5b387f30e611df626d8373189919c60c483b50462011413e8e2d18ca07a4179801d058e0cf41fc84ff0af320ac75d445b905614ba22ac88905422632179c231015e19320c4c32904620bcc338819504420834512802b0066074422d857908aa06247be467184620ed433882f31c5a07a400e8c731d4613e43b6c4a30a590bce19482f3032a088467c820c8c9b07a471642f384620ed4338804504fa0bcc1f087df008a09f472883b509fe08c451280c906c22994679436187c224ac0b0863f081220ac5cd8c1f185a2d9c5be8af900aa085c02e83611922285a179c04502c209f411883b50ce2119427f863f1b8e0f8c179817d049e07244e486cb033a1932179ca251b9a0bca1dac329008a27bc58084b703ca1db43be8a250e260ed2333c82b08250ed60228329160212dc4f7876d0efa1e6c3338a2504fa07941188a6502060f7c0b0803b1c1a390c41583b516ce31b4687479b808a0ca458084b70eda1df451282ab0e651df611881c50376136c232837305e20cec5328e431101199e194876d13de0794512871309f6011413e86668edb011419484b7160239440df89ef03ca06ec3b684db144a2fdc19187331b360dda3b6ca251ab6032470644af83be12ba347c68f0dd91d86210848c8eb723dc69688f48e6708c4399893c8e9308c475e473383ca38b2371c2310182032465b8e2d03ca1a32363c8f50d1f376c3ad468d987a38a2343c69b053e23c2340cc651c5919e633c80f701da274233cc9e301de2b42338cd9d1c59194639386931bb62262326c3970dcd0e7e1cf86438e9223646ed86ca8b630e9c19144cd957a2bcc0728b58889b1bcc27086a28653011413e853485030c84140411182220fda191cdcd1be9095e21589a084a71bc464f86e684a33c841fb411797ce2d3c0768ae880eb14cc2894045808a01d40fe823101aa05fc08b864c846b04341c6833907f507de33d81c78f6a19e208bc117008a07f415d80750462035462f8045020a1f440a0819b118106e66fb8872822f011403a8f45022e14cc26684bc822f01d411880d518be062c29a8329036e13543d54075808a07f412b81b9022e071c2d881b9022e0afc29980450536095c08b81b9038e00740f6807509fe08d415582a9057634bc12888b704a6107421d843f08922fc45d38a6d091207dc3e14251853630345fd8323089a14b203ac4ff0d76006c1788f250556119412881bd0206038c1ef8074838f005c00d801d15f6079c06a819504423c940db81ce822f06e412b81c7022e16c606a8d5f0de9045e02281b90a66029442c8257038e13fc00e829b03da0aac15482af022e08d42d888b71dea094a2d8cc0d08e20c8e12988b4822f006c232878108c2)) (q (ReplayFast.packedGroup 6 0x8562188e8e8413003c5dd41fd851a3cda0eec3ff154d06e640b8d1a833b12a41b6419b9c1a3dda0c5c36d068e128c1e84189818a24d20bdc2d1057e30720bcc2cd0149057e07d8822822b078c23b410f9a6600dc4ce40c399c60042060c3c5191102f64008eb0815f1b7c19586be808b232c47b832b11d9010e0858e82806713cc45e400f801e02bc019822f0a221c42007c04304fa003c11880330a1e02f445f81fc801f010c13e8947008a02f40198ea10db614cc2878dd304f202b4061817d031618d40fe852909720edc0c480c1085a003c1cc83810cbe266c6da897e818310245f7881517d902f60608033017a043c021850f045e09f44a382f302f20452087c0430a1e09f41d385288183010c13e8947006608bc29980c1021e05e470f840902c2263c1908e3f102a10a429785031c89043e060803305e6010a064c3d91c3d030602180330a1e08bc13e80bd018203240af40bd808626b40194043808600cc13b8c831d4208c40228535017a07f40bf8d9b066a134c1ab812f0d7102f601980431d422e940c5823103361932021c043008a05ec08780331d4209dc6e98ba5015a030c05e818b0372040c0fe825f03133c84199890280870114021817b831200cc750810f03360b8405681031a260e6400784e702f5066e0c4803304ee011408782e102063bbc74c419585d21ad20c4c045032a062c0cd82e10182333402282c7006609dc087892b07c2259208acdcd1d92085206ac3d317b501160578115041208c462f89d51e8a067406a81dd0089035605782090462035408a817f015e04541048f45021e062474f4209822a02bc022822f19ce374c79e81dd022a02bc0228f3d19ce08240878ba502fa094c0c58dd3018602b46e0825f1e420b5c126895512bd097e65c8d1284130454057810f04120114750822f19ce374c5d280ad02fa062c0fe825f0a6618f408183df0f1a0ce4204882b197230544ba896f12c6170c224855284bf05f405681dd0575082608a80af150a00ca08ac0af022a097c104804484bf02bc08a8c5f04be27540c5819b04620354326826f008a102428785331cde06740be898f04e205840de8a3d1c7e205421487011b6a3912137c0c1187a32dc6f5803284bf043c0578115046203544ea80ad02c20a94204882b04be05745a64179808a08bc2878e1f07b2263c200826f190504561708115015e0114117817906320adc0ca819d06350c6608a84ed185605e4155833d185505e61708115015e0114750822f17ee0c640ca819b02f2283c137cbaf029e09ba18cc0af17ee0454170831909da30ac19c87fe865313b40b34323829a0fda18dc19b0d910c6602283871d8e19d215cc96312ea0ba44874271808a08bc4c78270822b02bc022811505c20c644a3850f05721b240098400857304540578045063214cc28782e1045e269c0ca81bd1c3e0f64360837505721edc4548da90a550c66087882b0f9e14ba0eec50f1081045605780451d422fdc08a81950336062c0ee42bb85760c6a179c3dd1c3d045608780af008a08bc17080c9018232dc08a850f09f2116a170c0af05c10bbe0d78a1c85c3320c02242d793261ed44ba42bb887e138c20e839d12e90ade42182b71eb50abe6bb89d2854b1a8c33086bf1bca191a12fc78b0e6a232c1da8d6284bb06fc10642558d7a1a92087c10f033a093e67184fe845b14440d98a4c842b10d44964209853238ea0eeccb105c6248431e41b9996e167c00f4167828e053c1fb410f832a062c0be810f006602bc0b3888319061c4c2208e188347220c28d4195974a00ca0c4c23503f905e60c58f211d8e22020b3c481021d057e65b811589ee269c0d78c3c821f00cc441851e818f0a140638c36815f09dc01940439c2a2b2a019c03300860ca410a81a28067010c0ce844509e61974022827d00863994019819d19c607b427f829b015e31fc0b0878b11ee22641da83bc815f13fc03ec1150d45010e03e804504fa010c27f8329015e043c37a81d918fe30dc342410f80fa31fc022827d008613fc05786f10cc2353434240af80fa011413e8033008613fc0bc407d808a09f4019804309fe0ca447b8851113201f43c58a2d0de901f64288d4d1131010e022827d006602bc194807d0dea0764087804302f230dc34283c510f9010e0af81190085057e63f811598fa191a087c851186e2262057ccff07aa0f0c34c83d5076e31f477383cb159618c203ec0af008a09f4087804504fa045401980af0232059c021c85f02f208b4283829f0a5a14bc14e815d02be010c10985b70b6a01f412f82ef050905e663f869282cf2144283857711c90456057804504fa33fc087c3b71596040a063c1d901f23b82057c487008a09f4019829b0652130405780c70d0e194442f822d050607644f78195083a142412e810f053e0a7404581670a5a112c21e410f82c20ed4296844b16b1031e06384fb053633fc6aa810f0a3611bc37c8db90d39043e0b0869b148e0f5432d40c79602031c25b89ef188a11945088e8909f2058414d851d076e040c68d82cf19360c5c65a84db0cf2086414e8cf70d31031e42c8b77018e1a1c77a8194818f13ec42c8e7702f21472057c04504fa02bc06382c7021e045415d84551dde0654165841d127621d412a4115808a09f40578329018e043c1b981950a06077429784a311a2) (ReplayFast.packedGroup 6 0x318c7a540398a1e08e42998039035d0aee798816704d5073602483e105f2143c11c853307ba0db416082d5003e24dc61788fa835f088c0e640498092065628a83e11d2a10d2024c2bb05d2088421c853307c224ac1108bb312ca06cc02481950ebe3b340d78f211c4a240a0cac92b07c2065474e82f7179d01264b28d1b1566012405942e9857614cc49583e103660ba40e081bd00562f9c59f83190f790ba615d853312560f844b281b3035e0cc417c8bcf057200e45bc842d05b60f841c38e7d1e620fec09e86488573346c55982e905710cc649583e105f22f3c0ca833505720ba47668ab285d31fe441682e918f1065649583e102c22d2c1da8d0f02ba06547b442bb857611040d983311c3e0d8422a8eed03660cc470f83dd0f2e10f41c3816707ba1e5c21e838706ea116c60c82551785116e0a1898088ab0cc470f83dd076e16c40b0837508aa3cc417c8c191292095474d86a888ab314c1b6443d86ea102421e8a7f173a38743db436d82c20dd4204843d08aa1edc4fe8ab501e22d321b0c1b30662387c1b683610883070421cc1bd1af50db6776806d12690d860d983311c3e16c40d983311c3e0f7416082f7035e0d841b6837b12910db60b0836c86c30cc42878361070e10e4701436d881211043db89fd156a03c41b64455881205844c4835b194a27f21b6c36d0d5d114609e8138857737f415d4441969e20545a640498f2e0122198c3e106610aee0d7876f057510f6204837504aa1f8c5ef4439847631da21ac88317cd10b66638660872b13b41ca404995ca27ec12c80f5156601240488d3088532cf45b18b71098e2d02200c5030aed0ff672d801f034a31020cec47503390f7e28883de87c70f0460d43df83663dea0fac0b3019e07d21edc1eb092a11a44a843d78dc21ab21e8c50f0a72108c0d98d7512960aa47b943cb8a22269a1dec1830f090e7e11b829919c10e760d9800f063618a43ca81d28733252c00f43818aa622aa191c1b30702051419183978a1e0e5627a89a6870b0e040a2800f0f2e0c6c09f86a6870306cc1358a1502cd0db63548e930d650d861c382e0868f316c0d9842b19a6214a19ac2c105aa244218dc23b01320b4218cc79108e21f020a8c151197a24ca179c66f12610b8668481490ca50b5e19b8d2885a306cc3b54039807206a215dc22303ad0ade26c8356854b0784138428f83be2a4a0c4c069031108e611c81af134d09f613f8bc884f33db4645847d058e2502129c06d0bf6094c09b427782120a5a138c8e712ed094e04d8c6882bf0cdc1fc41598b0a1ebc2b8411d84a63072020c00f0081031e52b845114e902de5fc84511729010664580b7018e13fc243811d02be010413881591cae09ba0acc46f08f209dc6b385d70bb2056213bcd670df909c60af8c8b08f202dc237827109fd010664580b708f2031c27f811d008209dc07d877684ef11e4118c183046109c624385e50e1a178c0ac415f991602dc063847909fe04743f4884f1ace03ec3c440b7818e13fc08e815f096e2c04754827106e6136c10c829d09fe057c0638ea90ace02dc6b38e050f0509c627f811d08563614645846f08fa11e42438e51035609c413b8e6d0e0a17742ef815884ef386c42b42718fba20fc6b3877e82bf031c645843702be3e3427d8c491305057e23784ff023a212c3f38d670f0e03ee0f1826f1d7a085413840c784fa057c07d8c8b08f213fc243811d04ee09e4215828f018e0a9413284790db90a9623784790bfa17fc0ac40c7818e3514348428f912e2d944758985145d09f60af80fb191611f44a084ff023a0dcc13b8279096e10ac26d8d8504320a746b3827d16ca33dc46d427d84421dea13cc11d191611f44a0827702be3ba423782c718f6234a07dcc8b01f6010213bc15f191603ec280847d128211e427f811d04ee1c9406387571c421d4213bc46f04ee09e44f781d9186e1c7464042798e461d5213bc46f066e2c0416387431bba1d3207dc4790b5e03ec41d82650d0503ee08e846f08fa25042d784ff06e609dc19b80fb04f212dc72a84da84f3386c43f40fb906a211c07d8745108909de23784ff16020b1c63d886c82bf0474645804104ee13fc23e894102be3b0c640415f88de11e40af833716020b1c4068759103109de67b870884e308fc337415f8fb6031c0af828484df078c6cb899d042a01ac4a98d411d95097e0f18215065a338414a84d5051d048e20e812284a707947654213866e30a473f84f11e690476109811d02fa0b92118cc3b0b4e18da08eccf7049e04741188c7d0e9508c6127811d1e99087e11e823084130c9c0ec84a083030df4657411d823a220c26e411d8302003c6458209043e13a412782090a02047210fc4790e29082623c8eb883030604645800f0a2a087c12982271ace0f6c1108209035631c2129ccf70ff9087e67b885c8303322c109825f044e33fc6b385a70302094c14e8c711bee0a7c045821e84a71404129852484bf322c10984ff19fe159c12f89ef03b216bc08d86d91eca397438c425f88de08ae67b88788427003c05b804082b30a7c14e8159191e321c10983670aa9047623c8cff04be235c08e87470c2e0a7464082271a8a26946fb822b053e1bec10983670c3d097e7208e49072a1c6c6b484390b4d094e1138384849b220c645423188663baa117c0131f01))))) (q (q (q (ReplayFast.packedGroup 6 0xf72153c3bb06aa0d3c52882a71709025e1d38b89012e2e1c1f9c41108162cb41efc1431715025e1ef83a71e0e2e245c183f305fa0c7c15e83fd189e10e404b8b8b1b4604f4124c40d1659025e4f88b8904922c240a1814d165a2b74042809688730ebc1d58add029a2e2a1fec3f3063e27c41ef8f0717060e9c5c483a5170a0ff45c584359eae10221fec3bb075610341538b2d1e1629421f9c3df06ed0a9e18382a70fa50f7e62882c71b110f6e368868b0dad0f2e09f8adc87770eec596814117010eee1dd89f107962b740768b89035f0c840d743cb829a0eec4f88b8b18a20e521ddc04702a603dc5c480f1153a33141dac00f072f02640d54395881e2e1a1c7cb09028a2b721c2c15b0c710e062998ef086db04e40ec8e0086c304340f18360864709ec19142a5841a081c03482a4868309e46e742f785ee3cea06fc0df1c2e17ec04d81991881037e47480df06da0b0c1fe83410286239a1b6c90b05920dea1b0c8cf1b4d0d6614f829d02a608642fd8c971a4505660ac829e868f15b40be829d18ba324a0acc15302b10cc614e8219199e348a18dc57b1325039e0738f2684ff19dc1b7868284930fc419d40ab89e213cc05541ab874e31a20c9c7e508da1fa20bac1751c5905c6313801d1c9904560218444821f109440181e3022a28bc087416b884614346a740a58af600e60c9816b122600e448a81ab113a05c425184a90956246448b8f130f1e14cc0528739123605ac489858d03b2338c0be81ff11fa0b4c4838dc71c7905c601c8170835700e46d4852d02d6244c01c89150956245c0c6c425049215b20b8cda90a5905ae01c8da9122a05ac2b9891a82d714cc48c80391b16245201cc1710a2a06340b58855001e09ec01c416b9cce05aa0c9c00f0fe105c60c6819302d612dc2998170831b0f7c29c817d10aa003c2d387f082d7063442c81ab123208b40b541ab831a246c00787f103561e3c13f8cc9122509fe755818d1236003c3f88855049f089c6458e47018506ae13a84c1031a064e595891a831b05ac2158ccb1bb105ae0b5817189fe246a0b5c917001e05ac299891902e2218442a417184f601220b5c50d001e1fc42118eab08c621540d58e6c811b0c0c0dc4075926a0582001c2ab06760aac03a816b09b6124c299833d088a12dc01e8003037a1e340468f2d05b9023603a816b011a136a001c07502d6136c001808d82e2128c6d183ff0a61000e03a816b09b6124c22282ab067a12dc01e82dd094614cc0c6819304fe093c5e28bb117022f0c5e48d25064208440468bbf13e60d64001424f9bee3c620c9c445007a14cc3d3851308fd06360b8807502d6136c2498445007a0aac251893703260fdc27b83ff09f214aa0b8c53302e224ac166810282e30aac03a816b09b60eec0c68493088a0524299824f059a05c2127c445007a3b2c007844502fa136c29984a3063624d41278cff0fd631f4387431b975e31a2127c56d19fe0e020c6c07502d6136c155833d092611140a4818c848306940c8801e83eb024406d41b99afe012a0b5c1b902d6052415581f51c863dca0fac2ab0372080426a858d067906e610c83270a72093c6718533053a39d447b416b837205ac22241b9884a1c2a0b5c4d5055605aa0c9c38f1ee505ae19e8425093a00f475982008223154c31d40759b5e338c2c7831b06ee063403a816b032624842768110832737e46d7416b99c600f415584251da20b3418e8533032613dc791838f07e605ac0b681911b22163426b813f0c52040c0998c091412220c0fa86fe83271e9c23f416f82de09020c6c03d1a5e39640c8827080eb36bc18d858f00ea1094671803d031a3c8405383f680eb0ddc6d78ce30b1e0c6c27681930626364c03a419382d604444904171814a368c1c383e11c1e064c0dc40a789ee05c405389208637163c1f884d319c600f41558425093a3acc1448d26863304ec09b809b0f290bde0ab872e84f3055c39640bd8a2a09e4008888308fa10ac4f784b7017a2934230817310b20b3c18a8f60817b13e413c80bd0a3909f60bf81ea84f313fc1168519076e12dc58089ef0a2a0bdc18c8e2502da07942af829b04f902f61db85150022220c4f78b01096e09e418c8e251e3a05b42af83d5078602f46f686648633031468b8d1b09da35ca17bc33502e60b1c72842bb93ee27f41f389da80870c64021803d05920aea021c04305ed05ee007827e80870c640b68d5710de010c0bd810911850ba607680ef13d5010e18d886f063205b41748d57007a0b344d18c4f04e2010c0a18c8486370c640b6831b02f608041ed84da863705b4308803d0282230218cc533014a0bde0b6800f0edd0ba60bf8a82857705b400781a8857334442798c2883b719840ed8692847315642c083b306c6389c6c741cd939218b40e689a901e6272a0e6c62d1382270a0cac6791455039e5768af081672a444f380e715a501260ca8039809200e40e6851118b608e44958965072a02cc18d8ecd1a2e0ae2059cc5b1256259468d8ab3070a02ca0e6c03900920734174892b12ca0e5415d8ecc85d300e470f42b99e62066c0a7826a839b387c495896505720be45e7403980920f842998039068e0f2c25d8e96807300e402481af805e3cfa01cc04900723bb43cb8eb504d500e602483e1072e143c1ee82bb039a3a7401c81d30cde) (q (ReplayFast.packedGroup 6 0x19ec35d83d502ba1f341518dff187502f667b8501008208ac21b85151a923d4c05e8c3f07aa0f6c6a342318a2a33dc1188837189607fa118ccf7046231fc33d423189fe121c0d185011ce60cba115c67d08f211bc67b822b034637bc44f87a1001e0d1c403422b9bde13fc0d18cf712ba258475487a0834713ec11581a3008108ae0078c8b110611bc23c834d068a08ac05e82308457359c115434d991611e423783451d7202f43344345801e14543d1824d1ace0f1a199c73d02b6232a157ccb706660c4a059c2af01650cce1558c28863b329c10642f5803a078621981e105e90c4e00f895318250bd619d84a082af18bc0ab870285d715b404142e9914614d2131ca1905d2098a147c28f02fd0b762b68a4a854f0f04052426393ae03dc56b424981061614525404d98a60132120c00f103104ee23880a4813b006404e864c80bf105c0a9813b00be0d3211cc2a31cd2105a025c04b159908be4f68b6b15b108761c286968413003c40641ff8d2633dc344409181220f820fdc27b001e07a6064804883bb0d1c04141b9853a087408141b59ed614e20d7c013093d06a600c822e834f3ae441941a588620dfa0c8c87715bd062e2c681d903f504d6732827b0a1e10944748ce3002a0f4417789a305560e62090ce6503de38d2087c2291a55040e1138df71902169c63883671ae103a621d841b0315033613d83d0818f07fc104834a817714ac1ff8edb09150226044810e815f031c53d409791561a4c06c883c8127121c36f803d186502461ec8cef0dae02440498405076e08842a987290825024e67783d9059a1b9c00780831bda1982048ccef07b20b1c35f86f3076e352c67783d9080a1b5a047c79d1cf101ae1c38d14807b02bc3784015807a1112009c15f07f2003c009833300d6034c00a8e2b029e07a414a408d971e226a035c0d3066e0ccc715814f1d65004e1fc822100260ccc337820d040e01ac0ef801e8027023419980190026053c69f408d87f2084c00780d2811310946148191034a34e419c801e810715ec332406580da0db479c4017803a005c0d4404b9662277a01bc145029a0fca018c1dd1672308a005c03100160c4c5c3808d00620c5400540319862002e0188b2d027e00dc0058b85170601942ad858b15b603345c583e7009501be14681ee80cb2e0c56e8065153a0244037404b9612051c5c0403795ba00dc5c3834300162e145c1835d00ca2a741dd83b516fe31444f88023010e012c5c4831d1b0e0dd2025c307075e012c175853e806f0d0c0058b8500622cb41a28a51006e33446ca81191612019454e809100622cb40058b850106156c2b180ff07ce0f7a041c065153a02445c1806f80622cb41dd8d8f07bd00c60d38395006231444f883e5171900c60188b09028a069c0328a9d07762b7462889f100460214025853f04720f2a018c1a700162e140328a9d07ce20940814027892e07aa005c03100ca2a741dd800b14a20a9c5c1806f170e009c0418121165a315c4f886b1037214fc09f8add04720f7a037c2630061002e155803100ca2a741dd8353006e01bc08c809713e2008c00582fd063a2e1c044804b0a82155c04782e30726024c05d408f86a634bc72d8a27006e01bc2c888e7021604d2005c35300160ddc5c3400b86a634bc01b806f05560b7478084370726019454e809713e2008c08c8031054e2e0c0f883bb0606022402585410aae14ec05d808f001609040c38b72812f06bc018c1b517162e2404b806500620bd204bc1b51716025c528832713e203a41248087170e2dfc1a883b589b20de20dac09714a20d4c0da413580ca04d20dac1b5012e29440328cd1026b050c09a438f92a60a5a0dac09714a206d45c583f10b2106d60da83b4849327c404480e8836b025c5288cf1012e29440a48b8b171204b41244097871e2cb42058b8b012e0e3c5968065153a04840da8026871f0c9c1c783fd07bd0e3e032803117122e1c0a1838e881710345c443fd93e201fc074cb89170a0bd45c48065153a27c401183bb069e0ddc17e804b0a7e15640748add02962e021f9c48f07ed0f9618483cb8b4a2e0a013c065153a024c013438f88162e2a013cb87004e02361f98b88804f2e1c0418065153a009c1dd81af13e202345c28543143d02360d789f1076e2e1c0418065153a009c02f83bb054e2e0c358808d0a7e15042b0855701760e3c1538b83076e0f2c20a438f970e019454e840f171605242d185a11611024e0488093071d0f2e1dd840f04720f2c59642a7862a32ea131c34f144106d60328b89036a27c4018c2ab00620c7c6c641b580ca2a742088b870b4a313c5c183e5060e2092081cc5113e1025e0a48b0880cb01940da8097063a0c7c189826313e22e0c5c48add075e0a9c1bc85330205098e0da8065012e0c745c481031d5a32d2032c06517122e1c2088b2d04c60f7a175c5810ab20bac00680dc876b2e2417ac40b170d098e5c3806508162e22032cb8700ca2cb413183b515b9098e0da831517060c844f882630766069e5c580cd829e2e02032cb87036a0bf404b83bb00760c8418a89f1170601940a180cd18aa2e2c0478add07660bd46c74065970e27c404483bb023204c40958a51161200843e9853f0a8215842a58065143e0d0c5c282ab0e82069c0d5808f16ae03fa0dac3fd012e06d45c443fd812e) (ReplayFast.packedGroup 6 0x338c0be8245044a3af4048408986361bcc6ef86e680b310ac02d805900861bcc03281ff011228446148091889a1982044c0070856111c007808303721754342404380ca07fc02d8059001e020c0218b01096e3aa4508866101121b9c6b3822d0d0902266278e6280870c6c03281ff001e020c0218f6502fa169c1cf86848087016c02c80430cc2003c0418e710dcd010e33086bf084a338c0be88c5018e010c3234065801e020c032856d068e10b202cc08900b2292a044c05b0dbe003c03e80790de60e0404481e3085a024411b805b0dbe003c0418809049602b41f58eb681231c8c342408980b6022404980910939024e36f84f305aa0a5c36580f9101233aa048c05b00f61b7a044c21512a638b203dc4a30f6101e6260853480df0b4c3654065801e0634041405d815a019202dc53500b207fc02d805d00fa04340bf8235084a005408a838e80bb01640ff801300b6022402e891f16d901760098f8a80b701640ff8013001e020c373805b0cc20b94708805680b71b9c0078ded0105016602c8661001e020c1148d2b0de215b40be8ce30859016600781dc80af016402b86ca80b3090c37886d70122024c1c38d1b146e345c056809b0196043412440578f6a1b5a013c82b17320c6a004c22f01da03dc4ec4007804e093401380090a02146c00380c302fa017402c80571bee128c78985a700b5001e02e8007004e0024280851b08e6049423c805900ae174c733853680bb02bc68c8007800e00260138cf70bd5001e02b80270a2a140428d8df71902128c0038447089601742c68c3502f6002a003c0af004e30fc02b84870012001c03d8079096a166c2ae8551035a096c1d6811301b9017601385010a3613f42258e3100b9016619d80af0bce37dc251805700de01642128d0b0b1a00541558dcb020e31f42dd4107804e30fc1db8515122217cc1e781fe80df01040134059801e016202ec00f0bc101662fc85e080af13fc013c0590b5a003c2ed8057004e02c4093405b801e172202cccd9004f009c2de80590b7201bc2998d190b8d016602d802700b201740838d010b81041e66c805b00b20174680860480b7016c057c57b0c05016e66c80af004e017402b805b042616fc0838cdb0b8d041e299806e80b7009c02c805b050e16ea057c06f00ba016c29980af0c12343430540af80de009c29980af031233642e240af939e009e013806f8c1a31fc2db4027804e07842bd8618804f009c057802700de05fc0af81070a6604242e68cdd0bb10426299805d00ae016c67485ed0c2a141c2978349053d041e037802702fe0784302815f0c0214cc66e860a815f08dc3b34027815e009c13d805900ba2c540a38bc0815f009c037805d053602bc19d85cb0a6617fc10d8223176902be02c85ef050a17a2013c02707fe01bc0078107015e0422083c5ef181e176a057c533067617fc10d8ed70b55009e02d8027015e041c02b8a61025a2cdc19d85ef02ba16aa084c52f0a0a173a057c33b080a17d2013c02700de09f2013c06f004e311424c80af1d4a04943c68b98815f01bc0848499004e31147528c450f1a02ba084c06f004e041c097812d04e214cc1118109025a10a41024109804e14cc1118c45081e10340a281eb15aa2b2457a80e5021107ae29385211d1204943c6808c821316a42d6821b0b65041e0378107004e01bc08381eb00de016402b8109147e2c9c1388b210a66088c58984c70a5e141430e4109820e01bc62281091b56121c11882718a662472118c00900f601e402c80571462290c5208a351946112c2bf410980de01640848b250a660814111833f16210426083849900de14cc0848205880a1872084c36f0212346430084031b0a1812084c5cd1b0a100c2e8410780b2016c587879f0a662474586805900b6103c57f8141161501be037810704e101be083810900de016402b805b020a28cc0f1880a80df017402b805b14ba23bc79781df00de29ba083c10900b2015c0838c2514710426299820504e20424102823100da016402d82a50572078c48e8b0d052a05040a78aff081e2c3a152c05d19ba183c69086128463016402e8d010c410816084806d06f2081430a82a5014a0dac11842a5821201b41bc820500b2016c197810900da0de4102806900ba0d8448f870b0c560c4c6d881250a1a0bc4505423180da0de40348059163a0d140a78d06840b01b402c805d00b608c41a68b1f161a2c741028203029e059c1528830869b016402d836f050e17c219fc4c5164508c61b0805d00b633741184109820e042219dc05900b60a1a084c10904e3016402d81e1050e17da0f0c05900ba3402084c1e100d2042413882f5996e30a2138c53300da0bd402c805d00b6337431583ef0c41078619f814900d201b415581e104e20cea0f0c06d020e078219fc53300da016402e805b05ea0cfc66e862b0bfe337c66a85e501fa188a19fc10d067d0d1602c805b19ba0cbe14385fe85eb017402d86150463343430940af824a015c02d80af05ea293c52989e108922962057c1250462015c02d8a6313c202ba17ac0570896113c53b849714b508c602e805714e629520c4c05d00b6343205ec38b070e0e2417a8189003d01063a78941017a0f0c020894e817b01044a680bc8457003c3f040bd98921a62020c4ff0082068c28a822b046202f467b877102f6))) (q (ReplayFast.packedGroup 6 0x10442841db80821ea20dcc0410f8906be020878a835b010445c41a9808222920d1c0410ef1067602088928303010439a416f80821c9a0b3c0410f65057e020870e826b01043a94125808225ea087c8e7024d03d61c38126808333d47b780411e9d03a61c38e84814f0b0405340d5842a19ba063c3f5024d02ee6d1812681630f8c05240af9af2049a053c2d512f901f61d28df480d701ac4718533014101ae00787e1014e237403e80a508f601ac1cd878280d701f40528371014e237423d800f0fc201ac46384d109ca08640be8d230e56035434c407d80d6231c16380c3001e02bc3f0406b8456029c46e806b11c203a4052807d018602be3dc869880fb0dbc05083d9019201f44228d43015a346c093869901e63162035c36f0142107c25384191d9e32ac093846d014a00e403588450d32141c3b980ba814f028405788c7001e1f8405388e101621cac0638275019a1e0c42282271a5605fc44a40c7814214cc47188e1094e031c01c40bb8176030a063cea7024e108428187610a5607641ff8db11b4e0c9c44a818107e902c6050853311c602bc463800f0fc202c401c819d014a0b3409240b1814203344228d450d3102be00787e1014e02c43958e49015d02c647080df02fe1e0c0878894815f0b4c06140a78142029c16480a50a66238c057815f06e21da420983d30d3102be058822a814f231c00787e1014e1cac671817d014214cc47180c706de06341258895015a02bc3b4805e818f200c2b688948163063444a40a799c605f400787e1049602c434c40a19d16239202ec56d0b0a05f402e407d87b2352c06488451a86392c3b4406b801e1f840648e1f01860edc34c8323016a34d409340378536040a013c29d03e60a0a001c12700fa109400a80031cca3c840b34003804e0afc0638425002a338c01b8003194205b469f88e903cd00de01382bf084a005473282891a7e2872013ce65018e01ac0138425002a383421a8976804f031c035842501ea0fd467183f7014e00dc28980c7003201ac07a83f5084a00540138ce307ee029c09a80a1065209aa09ac425036e09a4144800305dd03d6063806b01ea12f4063814f00063dfa07ac8e9018e31ac00c8425093a126c07a800303fa079a07ac425002a0be40dc80a4818f109400a8ce305860cdc517816d0352007a03ec12700fa09d46718425002a04d407a82c51ee6031c5bb80370a69031e4a980c6826b109400a8ce305860cdc12b8e651a7e3c840d740f5884a01ac68e8c2a80fb049c212801519c60afc03e8e650512099c07a81350f0231840638d26826b00dc25b853481eb3c84007817d062a0c5c09a82b508a6254c0b780f505d6292a09acf2118c204d422f8953188904d663081d51d2e0804063ca651c8500de0d68425002a3994474853304ce0afc0ed8a1d084a00547328f2104ce0afc0ed8533026a0a6c4748ce313460b2401b850d18b6031c05388ff062a1e0412885890946050c0398a87022100de21280151cca3c84474853319c606b41648267057e076c09a803703ba268c28681b5014e23fc0d141dd884a005473281ad04ce0afc0ed853311d228720edcd3f029e390a0d6c425002a14cc05281ad05ae0be40dcc37500aa25220d6c425002a399479085330a1a316c0528ce305c23dec66983750a15068e60c858902c1049e3668126833711d4052418b82fe292a0c4c803002104be20d843a81d311ec07440898112022a093c57b11b5049672480c2824303040414091810a024208ac405012b0a9c20a40898a0610746b48df71a862694640829f053a025425984b101ca0ec404441139b16001a084c10d146d041e11e8bfe8207039c01c80b7816e2e5a06ec0110241031e211850d1e4500460638a650021031e27982888023004414440279c86066a008c0dd0e2e037427980270a663e2c11081990026031c1f0820d012633c401880111056301a06ec027084e396c3af8c1c804f13cc21184eb09e2034c72d86c10a660fd425f829909fe06dc01340c785a6371a049c13d08d500e601c895d001e20643dc86d08073024c4c382cd0072237c063893f095a1b42063c2410126261c06380df0e9a03744ae80b91b7603744ae83cd0da1037604982d3130d024e04980dd049a0c6a06ec6d101ba257400787b910310376049800f086e09ec0f4409391be21e4007881901170a7414f808b0125031e12080dd13221eb4063898719920c6c0818879073611ec01c80c90da20ef44ae4103818e261c6b387ac81bb14cc06389870f5a068c18d40c7818e1b443d6853313220f2446f40c78636003c06388188083093402040c7849a093c43c40b78cb202da061c57b119902be0868ebf1de5001e00381b88127001c0814091800e1672044c0070c3d01f621185d51d56108c28882f108ba252c7ba406f8fda1fda032c36f099e338c251817d0315016e2bd894480b301846f34057851e3072021cbeb089e2f4201ec6a3001e020c021803d00fa0d6402b403d8086016c33080650d7e00f402c834b0c8d016602c804302fd0166021805b00ca00f4378800f0106292c0ed80590ada2c1c373817d0a720c6a032c0430de21984007808300ca05fc0878a4a80cb003c04180650dce191c724806e80cb010c3788661001e335c04140598cc2003c041818305b9010e007808300ca07fc02180590112) (q (ReplayFast.packedGroup 6 0x8b417381550aa503e607c857082ab06cc72f40c182aa004c0f2800f0212062413280c104590626009818883cb004c0c0822504ca06320aac1e5044e01040aa800f1bda057a0f2c301035d077601386ab017506a6132818080f30f8417e4061804e06a40ed84a700f214ac1ff840301aa05240308ee483b7099c11a41b981ea259a0d6c45917bd06a61338204834703d41468435051a052607a80c6820b03d40a440d5880a059a013c535001e04240d180d5020a08a42b681a9004e076a0d4c56d04521ed4013816681ab0354053823681ab068c06a873f0482056c28284050a56105c73582a281ab392406a4105820a004c0d183470351068e00781e9020a030a0a4c149031d05be0ad816e81a70e8c09580d3018d06760ce82d7014a27e20cec2ef13fd063e19e828e80f3154c09a4013801e14d40088079002603562bd8134802704240098c7d00d5004e20285530946004c407815b0471004e3908dd10185004629a80130a6a004403c81e3065a338411f818f01aa08847b3418f83c6135410340c1818200f20c6c00f021105560aa829e82eb271c56082a5158905b64e38ac505ae2afa0a4c09b067a305a094cae317ba03bc2a789f8824b08f40b68e2c820f2d845af83e7160901660fe82430372016402081830ada06b405381f304b6018412b812880b3016408381f280b3086c0fe81b900b20b340a8860680b301640924107814e06340d641058f7200f207ec06b046a13840b340a7814e100c75d807902fe03f4053840314be128c29840fd84d232a405340df80320074219801f03ca3cac25040a7821a01e40bf80a7020e037c7608c1d003e053c08740df8286050471b8126814f0a14143828e80cb068c0ce81dd00ca084a03dc29f018501e606f804100f6079c20f8079021a14d4008829309ea0a3c1938e8080f701e408681e3052a004429a4079814e01e468884f300f6339203cc0fd014e037c02081e700f200441af8d6d02120414195823103fd041620f8e8080f3079c07e807903fa0cac06f8041083e0fa408240a7814e14d2082c1750469029e07c80a7020a100c0a4818f19d608520c7c00f00b905260088148820b004408281e702930cb425184de820b0cac68040fd814e14d206fc0fd0a69034e1828bd6814f14cc00887d10a66004412f80a701be034c0a481431c2d037e03680df06ae04141b98ecd0271029e299801104be063c053430d835a003c10d8331034d0c2e55b8c53155e0b5c6fe89c486130c245ad8b6305ae279a184c30905c202944f5430993ca0b6c5ae430795c603945a4430597be0f9c58b43038d360a641a0430198fa07aa06ec8e901b90bfe1668d5085fb03d41d4422f858e0de2004c009045e2bf40758a1a85df0b845f042a7880a0a9c390404f85fa013a028c2fd00a1091617e824485db0bf417641e185fa0782052c30101490bae17f80a485c30c0c05242dd860e029216dc30f01490b5e18480a485870c2c05242b9860a029215bc37101490ab618680a4854b0c44052429988f60292093c3f7024d0a3e1fd8126851b0cdc09342878672049a086c10d024d0a161c6812682eb1414719417382e605d203ec2ad00f905e6299817884a309446b0427783d23b1439084050455094616380a505a611ec0204189868e05ba074c1eb02b606ba026c04d0149004e00780e88023004c0088e4e808b0dac0524011802600444f782690a0614bc29683ff094632a467281270862390c3374011801e05f40f380110089016e11f8276808b327c02040138442078c0f381d9001e00440208013024e335419383f88027078c009800f0022010402281e703b2016c02e82da80b7198c02d4013808a02940f1828d0282385c0078013024e029c46a80c318fa1cfa02dc26b053e07fa022c00f03c6079c0ec80110082107c0228373050901160f181e70022010420f828d03b2016c0f38491029e1bdc0938045065609ac14f405b8ebe078c0f380110082107c0ef828d03b2053c12881271a76016a07ec0fd03110a16413848c850702ac65b4267925e0292126c3ff1886099a074c05d0af602860508c7d0269029e06e81e700820174009840901a6029c6788c9f02fa088420f84db0ff6081a053c2b7105d0176074806d00ba004c20480d3056e0c74053405d81d2017411b410b8216049a11bc57b0459017602e81098af608aa074c0e90212089e2bd806a821315ec1158347045903a607480dd00820424113820d046302241094227821203a406e8041044e08ac0448230844f089c52483ff103600f2113c1e7024e099c656410981d212940f380dd0082107c0f481dd00d6089c0848e33024d03a606e81e70082107c2bd81e7040a08ac0508347045a08dc074812704ce093469d8b6f07d90996132803c84fb2924093415582aa00f20f3c57b03cd01060208de084e301044ac405b8082016a01ec041007909ae0208332812f010404b426980820c6a022c04100890546020815084cf0104415425b8082372212bc0411685093e02089ba849b010433542458082120a120c04112c508d602089988463010443e422d808222aa115c041103d089602088988437010447c4215808224e2109c04110c908360208804840b01044a241ff8082232a0fec04112ad07ce020875c83d7010437f41e980821faa0f3c041132d0786020848483bb) (ReplayFast.packedGroup 6 0x2a0455c85271582053c561814717422a2202cc0590002072c4e381c51536009401f8c3102d9016600081cb138e021454881411571014e00880530649015e00880538a4e0002027cac5138e021c21b8ac102ea0afc0238a8101de01442a38569048a111c17d4047958204fc0a68db68043047402b400d82161c1a002c14f024d0006010800f000a0004029800d027e058409e81430282043c05d80d1024e13d45818eb71e2d003600880010042011c0068f16808f011c0558bdf000a043403b404781562f7c002800f017601dc08786a6801b0c8470f400180220084002800f0002020c4fc804707b2016412c800d17be01dc087804f16921a9c0428145021a01445718a4b0a7e08a42ac81f5048d013e0068021000a011c5ef8077021e016412c89f9000204fc57180c91562008c0fa8c95009d032600781aa801b00340a18b48801b00441ff80c9004201642998259008e0f644fc8be10002003c04280510a7e16042ac80d3073a37cc0a684bd05f62b8c5f18bcd01b6003430d40d384b22ac43cb8cb315c5032600880210a66011c1ec83b7001e2f840b080a116920984282890c80b30164055c14f178501660108059179a001402389f90002003c5ef8077021e06ac0718ab115c6008c1d989e9009d01de0b0835b169101660108315008f004462d8efc804300845ee8047179a0ae45f0404798a6004462d802198622f3462b819c800b100c0d6400181e627e4000800519760162002c0051692000401080f314fe04a41ee81610286034a010c0d7000b003c07989f901ee03c4746800517b9000607989f90002008409f8ae301de0c545ee40218022003c07989f9169203c474680471562051406480990d4e033a002c397156100060088bcd17c200042248be3088e14cc25e4001802203cc19283d901d62f345f089f9004210dc16482450b26165c2c0854900020bb400280e9007e299c0428d2f1692204c144813f1e1604b4055400180222f84079832507b203ac0108437048a165c2a485950ac60b2408c8bcd13f201dc1b1835d007e2f7c5eb800108b22dd407f8b1681d7003c07989f902c2033c5a480f1156100860798325001e27e40108ae3072e2ac407880d7827e2d22010c011023203cc19283d9001e27e406b80eb14fe2d240988df30e82299c1a1807f0042327407440f381e60c84079812302560c1c1398ab0825703cc190812b07ba03ca095c011028a003c079812b02462d241ec802b0f2607ec0998533019a0d0417b819b17c104ae00880990f2a0f642a740f38022048c5a48bdd01da03cc5718ab11c3e32d2091c1411785011e02380f11d1a32d4558412192a6077c148411b98fa01ac0078120822b09ec008410b98fa030a050c66d01410426061896110ce044c40341058a66004207ec1830f7e048c3bb40f98a06141401c40e980fe00fa06ec44b1ad6035613681e081830304372813b0dd5030614c83d68163190431d8e930c89029e0ce89f500b3067402c8bd28143003c0b08341019e2a3204bc81d05421f5204acc7f11e501e6008850d1ef501965758bed075a2fa2030cbe9081a2fb202fc40500710176008850d0369016616d8bcc8083030c0ae821c807b04ac0b040278972069417d40139822308416e8a128023003c29a801301ba0042009c00f0022004c013803d03fd009e009805d00d5004e020805f002608ac058820c8027004c02f802700f2010404a801300b2004401380ad049605f429c82c504d2338c01381e7020a09344af405f804e0b3400840598082009c0088059059a054202cc041004e004c008805904d2108c02f82cd058a0b640dc810903b6044c032405f8082017c0f38095004e004428282cd00c1017e04a805f02cd01660098027088e140c02c81e7049e1084245832702920ffc2954059808201641158e93034d0166008802700b2132c166819a812b004404a8ce3004e004c0088097021631bc04a8444812f004c0208027002203d4162818e812b009c00882c50026010404b80950216043c0a1886f0265025e01380bf012b3dcc008405f826a394c11a40138026010400880270806029c02f8205026a056c20b82cd0089017e0098011014e0104013805d04d60b3408a405d8022009c16680b08083004401ec2d3004d004e0098e230459004e00880271c4608ac07e811b02f204d2008c03d18fe01040098225001e07a40d4806b080a00440ff80410026089400781e90aa6128c2c280ad00be0da41744041801e06bc06a81e88023025c01382c70022010403585990705010604a805d008203a40f54041812a003c05080270022100c1638041054e0302074c00f014203566f680408183059c1cd815b0e420b0c20b40958026017400780a10022030406a8e23026900460078027012a004405082c7008203a408a8ded02cd03a6020802700ba025400880a11bda03a2050c05d004e0b1c13b815e812b063402e8027058e02841388225045a05bc04a40a180ba03e428280a081f303e40ee40d5853e046c0b740c180d606041d0822480bb063402e8027058e025c61881a308b2100c1f0892b1829017612180a7004e01040f380c100ba094418640c18082335c0b380d51b01025e2bd8097018206340ac806a812f03040538041012e055411682690aa611246c140978182029c14d817b012e06420aac0c1014e)))) (q (q (ReplayFast.packedGroup 6 0x400381b30006074c6f881050002003c0a580e104460214080866f05e20122001c0030642001c000800f010a0122003c57b01f200e408280071dba1b52003c06b02ba0a7c0354001820a000407180a30006123c02984f7001610ac25d8e070002038c00180a3091e014c27b800b000e115c00a837b014d00560008003091e21dc0a68145024e0edc02785a30186010414f400b8002038c00c800300a6052c051813f196a001c0db84bd0d82002c5e589f3155a2efc5a28365042e008c0788090800f000c00083210f2500060008007033e066400a80270006013c0be8105001e0c8401781611452020c058824b0172042a017c001000e000c00a8443057e3dcc164802f00a623fa017c199033e000c02980a91da5009e001804f00a2108c02e82c9057e0c5403b84a31eea003c47f80a91da605840398a29023e044200ac001020a000c00a82ff07b900560018cd3000200540038079037a029a00ac001000e06640828233005e001e0008539000e39940db8f3e800f000429c80031cca0a02000c00118fe089a000c001000e07dc082801500aa009c15086ce80ab0a8436a402788da12a425e8bee802b003c041808b0d3900060828001000e159400081050006013c00380c119022f2402f84bd05f2019404640018006013c007800102823bb40018c571159000600a8c51000e000c02782f90002009c001804f014a2ba45a780e5074e0c2a013c00315c22d1c1d380e5155d00560078003009e3bb460c4007800e31fc0038003004e013c082800f00d6030c202855300aa00542c387c6802b0054261882080ab01ac2c38096800f000c013804f020a111c1db800700d631b40614007801e020c00384051902071a003c6d5000e19ea022c04506de015434a8083000e09fa02ac36f00aa01643dc885a80b3001c0358587018501563fe82a10f91011604b8045109e21ec13f8db310e10116045806b0186161c3504027820a111c02a8375004e000402282b71192022c43140558006018402c805500da0e9c49a4055820a0b5402a8223001e07540eb81b10edd01860828061056e05841a08b4f014a30c45a3405987ba000a023c0cf02c20a6c362869b151d00fe44382a11315009e007837500de000200ac9dd00d5000e074802700020c7c0018393008e13b40828081002a016400783790caa0d0c1a78355044610d40f88253019e00fc0a281470c922f1404180671c9218ea033c3b9000500fe074804709da031c00a82bb023e35fc6ea803f0a82152c0338a69148a1034535400381d202040138001020a003c001822f0211000e040800300b204140078093012a030c4368209022625ca04ac0c31d2621c4408808912d9024e0748027000201c6082822e80c30004021c10506f500c608d870c804f04140408369004e010c00a805900621e6425e80650016112c0308b5080cb0a6c0b981b680870da40a780151251009e0828081002a016404a8043004e053c25e8bc909862f2a021c87702960bdc5a24027820a016404a8039004e12f40324027802a016408280270986045a013c3690dd6130c018401787160e24179817e802b0164082800f0102005c01384bd027e05840a1804306f60de409e82c700da04e43618df3036e0052021c05901ae01640a18081027e041425e8027002e3bf40218317006d010e0de81c10ee9009e040804709de009c09e8292804f024c14d401780b202040828223001e000c25e813f0286011c2778141027a0a4c00b81cf036e007417d8153053e039c0354017802e366400ac2fb006d000e02384eb1cca005406980e9057e000c0b081411839000e040804701d2041402c84eb05120b241bc80011cca06dc00582cd002a003c0758027044612e4192807100060c6422c80a116360bdc201804281d70204074810500b2011c275828905920de400082cd1cca06dc00a8445001e088c038820f190a023405082f71dfd03a602c810501b70dec06bcdfd0099034e02384eb051239940408059020a034c25c81ed01ae0a6c007804709d611140be8bcb17462f042448dbf0ada169c41c40d7820a016406984b901020a6c3c6876300022efc5e48bcb0986112404ac0950dd5034e02384eb0512399402c81051439033606980cd055a0bac50040d394062fcc16e8c00819b28141708bf48027004c0668a0d05d6285a066c2ad05c23052064c06b18fe1b52059cc2101da2bda055c15d079a030a008cea50021021e0b58010810b033400840819c3e004203bcde90021016662d801080af148c00840538a420042028c50d0021013e1ec8010808f14a4008402b8a4e0042014cac500562afc02383170051011e0158abf1862011c02b8efc808f00440008527002200ac55f844700b22aa44e38087000209ec0078ac1008e013c2998a8101de014429f8547193215a40f084c5158e05c455081d119fa14f455c8163154a092425d876f05163af2015c2e70056014c0b6402b80220b9c02c8aa90002070c0e4802915422a6c108844f144615d42cb81e1098213145638321158200ac01c850d14f100ae1d783ab1502053456140298002070c55081c91536059402c8aa904222b14015862500523414782844705f22afa014c02903f215bc2a8853b0afa061c14c808080b3016402b804680b300040e58ab900b2050405940598022000402c853f0ab2) (q (ReplayFast.packedGroup 5 0x10ac14b8c73004200fc3ec8030802300040048317007600bc01182bd059e003c01c81050036004400c83a906fa13c423384b91262005c01fc0130002006c01b800f059a000c0828021007e00c407e82e4804310a417b8ddf0d35006601c8925003e032c0bb820702fd00460008009005e008c16782c7003600644508f611f120272004c01300020af4167801b006e000c39d82cd007204141928021029e083c00883a912a6368427b82b3056a02fc04d841b085602ec14b89bf03b200240be8027008610a434d86b70e61010e21f803e8013074410c804304c60684004804b0986041c026840704c1012e13c80dd0095013605981068087100c14e86730d423b8c34f40118036004c0008325041e0af416782c7020a13c41c580f5003e037c0b984bb0021008600082bd059e003c082801b00423acc70488a1024a04840b9822303a1004e03880019bfa000c00d873b009e003c01c8105009a0004021805118620c2402981cd04c6023c73d807d060610d400d8013080609f2029cc31020a006c12a80550026014c2018e7b05f90156618801b029e0332029c01b0292100c6138c21054a284a028cc3100860b54082801b05820134000804f00720c2445d8335003e228434d8303025e23fa026c01b020a0dec026404f820a006c00a80da80030b3429c82c5000101260018672807b2e4c6008c0916f62edc5fa844f1a0a132406a4037820a0b3c15e8015007a12f40b082c7020a0de40a0813f0042050c00a80031dfa00ec01b404181f214aa01ec2bd002a0bea000c087000100ee0e180008073015c000402f83960002015c1bf0001009e0e2800080470724000401d8376000200dc02b00010056000802b00a2058400a810500361c7c00e83a900ea0e24034806d122202f40d88ae6803b006c0b080150262031405f8023003a007c3378da4803b008c00d805102c202fc062803d002a09d40078003003a0b047b082af05bd008e0288161003604c438f8015020a12ec50582a9004d006e00a8275001e00bc0a08023003600ce6f987fe804f000402888ff08c619bc12e401b82c200540a0813f005e008c09e8275027201a401982e300a200540078003020a007400d8a270f3a0aa47978a0a80470584036890b05561144007803b004e008c79c402f82c2050400a810506f60de4163806d027a04e40078df3004e3ce416580239be6014401180d0804f000402881c5032e19bc6ac8023804210bc47f4015800604141138c7f00160a8436a84e10cad002e2bd867a800f13843b24003822a00060018007020a00040d98df103a6002c168882904763a5c2c18201044632fc158866e8017) (ReplayFast.packedGroup 4 0x33c0b08157151d00660038027005600bc001800f0022005c14d81f10032080c010802500530574717402580022cbc54789e3148e2ca4067802500fe061408c856b0a9a018a010c001053600540b084bd126a37cc00f82fb016d007e00a8153053e1f9a00cc00f004e00ac0038003002e23a424381f100323ce41058069003e005409f813d1e160a0c5b4401f8002001c013820b00d200ac0178003001e005c14d801f01a2026400d8194803f000c0078011002e0a6c00388e9090e07c455e8a8f153e2a8c0ae819302d10066000829b019e011c0b08a8f153e2a8c1a08ddf02d1005e0008007001e000c0f18017004e3af4137899d09e608fc5b48391088e0de40228028802f001c6cb8f1b006a078c00b805b0cde0aac17a401783c603ec7b34013801e000c3e380d900d5001e0078001000e030c69e806a800f00040088003000e1f3469e87ca800f004c00882a1000d004e007801118fe1fa2008cc7f000201ac06183bf1b75002608681368003000c004829b0026000400d80370e76003c082801105fa02b41248195002e00bc035815d16b22cec0644017832a0f14011802f00760c5c01e4011853611643cc4009801200ec01780230026000415e82cf003600dc00782cd007204140088d97043e254c450801f1ec230f427b80ad0136))) (q (q (ReplayFast.packedGroup 3 0x50414d8011001e36fc0098097000a053c2538736800b000414d814100120434002809f0721004e057814f08062a52006c001000e000c0a5801709760504008800f019e00341e68157152e2a6453e8097002a004a003c01b000d00562618cfa800f0004007801d1be61b0c0018cb5000e005425e81b705f6050c08140078002000c00e8007002e00440078021196a37cc3618195005e008c0168c1d03de081a00bc003002e0a6c00c801d803a006c55d401d80020f34055807a80330004003800f003223a40194019800200440078003002e0a6c0108019000e348c036801d1df2005400f84bd016e366c17d40218002) (ReplayFast.packedGroup 2 0x14350800111d21a7c7bc806a80030014007800701060124000864f0186378c2d3863302fa338c34f8d4d0315001e00780050106001c11380030226002a003c005001e020c00380030d05001e37280890d4100160078001000e001405a8c7f0185001e63f8e2e800b00440078029001a005c00380030976)) (q (ReplayFast.packedGroup 1 0x1400780830012000c08984e10c9500260078005010600040038009094e044c00182750cf610140204009800e001413a88e90dd210043694001800e) (ReplayFast.packedGroup 0 0x828003000a00240008007001e020c3418e910dde34b404540098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21871 : (runProg 6 (evenMask 217) (s21871,get4 s21871 0) p21871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h76 h79 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21871 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5369,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1103,(R Z6849 u31 31),Z1103,Z1103⟩,⟨(R u48 Z2402 48),(R Z7787 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R Z4427 u96 96)⟩,⟨⟨(R u7 Z337 7),Z5484,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1447,Z7048,Z1447,Z1447⟩,(R Z2689 u20 20),(R Z4809 u76 76)⟩,⟨⟨(R Z625 u15 15),Z5659,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1824,(R Z7297 u28 28),Z1824,Z1824⟩,(R u57 Z3022 57),Z4937⟩,⟨⟨Z873,(R Z5792 u107 107),Z873,Z873⟩,⟨(R u57 Z2089 57),(R (R Z7588 u28 28) u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3642,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5393,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1221 84),Z6886,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2518 57),Z7843,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4639⟩,⟨⟨(R u65 Z424 65),Z5545,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z7102,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4835 u76 76) u96 96)⟩,⟨⟨Z663,Z5685,Z663,Z663⟩,⟨(R u98 Z1859 98),Z7389,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u128 Z3103 128),Z4973⟩,⟨⟨Z907,Z5828,Z907,Z907⟩,⟨(R u98 Z2164 98),Z7639,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3825,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5432 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1282,(R Z6930 u116 116),Z1282,Z1282⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z4746 u76 76)⟩,⟨⟨Z476,(R Z5590 u96 96),Z476,Z476⟩,⟨(R u98 Z1743 98),Z7163,(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2878,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5721 u107 107),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7442 u116 116),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3352,Z5015⟩,⟨⟨(R u84 Z1002 84),Z6731,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u48 Z2247 48),(R (R Z7735 u28 28) u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z4091,Z5305⟩⟩,⟨⟨⟨Z267,Z5459,Z267,Z267⟩,⟨(R (R Z1365 u28 28) u155 155),Z6979,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R Z2660 u116 116),(R Z4782 u76 76)⟩,⟨⟨(R u79 Z531 79),(R (R Z5621 u96 96) u107 107),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u98 Z1762 98),(R Z7250 u28 28),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u57 Z2941 57),(R Z4889 u76 76)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z5758 u107 107),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u7 Z1993 7),Z7480,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3441,Z5196⟩,⟨⟨Z1056,(R Z6783 u28 28),Z1056,Z1056⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z7761 u28 28) u116 116),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z4291,(R (R Z5343 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5374,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6864,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R Z7792 u31 31) u116 116),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,(R Z4455 u96 96)⟩,⟨⟨(R u7 Z341 7),Z5497,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7063,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2735,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨Z631,Z5664,Z631,Z631⟩,⟨Z1828,(R Z7322 u28 28),Z1828,Z1828⟩,(R u57 Z3033 57),(R Z4943 u107 107)⟩,⟨⟨(R u84 Z891 84),(R Z5803 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2117 121),(R Z7593 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3649,(R Z5244 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5406,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),Z6896,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2542 121),Z7847,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4703⟩,⟨⟨(R u65 Z431 65),(R Z5555 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7123,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u63 Z2830 63),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5698,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1877,(R Z7402 u31 31),Z1877,Z1877⟩,(R (R Z3121 u116 116) u122 122),(R Z4981 u96 96)⟩,⟨⟨Z915,Z5833,Z915,Z915⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7656 u31 31),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R Z3983 u76 76),Z5275⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5437 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6942,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2619,(R Z4768 u76 76)⟩,⟨⟨Z486,(R Z5605 u96 96),Z486,Z486⟩,⟨(R u98 Z1750 98),Z7167,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2897,(R Z4865 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5728,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7448 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3359,Z5019⟩,⟨⟨(R u84 Z1010 84),Z6744,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u48 Z2253 48),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z4191,Z5316⟩⟩,⟨⟨⟨Z290,Z5465,Z290,Z290⟩,⟨Z1385,(R Z6997 u28 28),Z1385,Z1385⟩,(R Z2664 u116 116),(R Z4794 u76 76)⟩,⟨⟨Z550,(R Z5628 u96 96),Z550,Z550⟩,⟨Z1773,(R (R Z7255 u28 28) u116 116),Z1773,Z1773⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4894 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5766,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2030,(R Z7484 u116 116),Z2030,Z2030⟩,Z3489,Z5205⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6789,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7765 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4319 u96 96),(R Z5349 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5379,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z6874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2472 48),Z7824,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z4535⟩,⟨⟨(R u1 Z389 1),Z5503,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7077,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4823 u76 76)⟩,⟨⟨(R u79 Z638 79),(R Z5672 u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1838,Z7348,Z1838,Z1838⟩,(R u121 Z3059 121),(R Z4953 u96 96)⟩,⟨⟨Z897,(R Z5808 u107 107),Z897,Z897⟩,⟨(R Z2131 u107 107),(R Z7598 u31 31),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3756,Z5256⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5413,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u121 Z1268 121),Z6919,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2550 121),(R Z4736 u76 76)⟩,⟨⟨Z452,Z5577,Z452,Z452⟩,⟨(R u65 Z1698 65),(R Z7132 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2842 63),(R Z4845 u76 76)⟩,⟨⟨Z689,Z5703,Z689,Z689⟩,⟨Z1897,Z7419,Z1897,Z1897⟩,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R Z4987 u96 96)⟩,⟨⟨(R u84 Z947 84),Z5857,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2202,(R (R Z7688 u28 28) u31 31),Z2202,Z2202⟩,(R Z4031 u76 76),(R Z5282 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5441 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6961 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2632,(R Z4772 u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z5611 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u98 Z1754 98),(R Z7193 u31 31),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u79 Z754 79),Z5745,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1954,(R Z7452 u28 28),Z1954,Z1954⟩,Z3385,(R Z5026 u107 107)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6755 u31 31),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u48 Z2259 48),(R Z7751 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z4223,Z5321⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5470,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1391,(R Z7006 u31 31),Z1391,Z1391⟩,Z2669,(R Z4799 u76 76)⟩,⟨⟨Z557,(R Z5641 u96 96),Z557,Z557⟩,⟨Z1794,(R Z7262 u31 31),Z1794,Z1794⟩,(R u121 Z2961 121),(R Z4899 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5779,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u48 Z2047 48),(R Z7488 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3501,(R Z5213 u107 107)⟩,⟨⟨Z1076,(R Z6808 u28 28),Z1076,Z1076⟩,⟨Z2336,(R Z7776 u31 31),Z2336,Z2336⟩,Z4379,(R Z5354 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5385 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z6879 u116 116),Z1182,Z1182⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7830 u116 116),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,(R Z4591 u107 107)⟩,⟨⟨(R u65 Z415 65),(R Z5519 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u79 Z1591 79),Z7081,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2764,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨Z652,(R Z5677 u107 107),Z652,Z652⟩,⟨Z1851,(R Z7358 u28 28),Z1851,Z1851⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4962⟩,⟨⟨(R u84 Z903 84),(R Z5814 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7615,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3800,Z5263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R Z6923 u31 31),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2564,(R Z4741 u76 76)⟩,⟨⟨Z459,Z5584,Z459,Z459⟩,⟨(R u65 Z1704 65),(R Z7140 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5715,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1914,(R Z7434 u28 28),Z1914,Z1914⟩,Z3322,(R Z4993 u107 107)⟩,⟨⟨(R u84 Z997 84),Z5864,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u48 Z2243 48),(R Z7704 u31 31),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z4055,Z5289⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5452,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z6970,Z1341,Z1341⟩,Z2656,(R Z4776 u76 76)⟩,⟨⟨Z503,(R Z5615 u96 96),Z503,Z503⟩,⟨(R u98 Z1758 98),Z7201,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u128 Z2924 128),(R Z4877 u76 76)⟩,⟨⟨Z772,(R Z5753 u107 107),Z772,Z772⟩,⟨(R u7 Z1984 7),(R (R Z7459 u31 31) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3422,Z5044⟩,⟨⟨Z1023,Z6763,Z1023,Z1023⟩,⟨Z2282,(R Z7755 u28 28),Z2282,Z2282⟩,Z4243,Z5336⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5476 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1424,(R Z7025 u116 116),Z1424,Z1424⟩,Z2677,(R Z4803 u76 76)⟩,⟨⟨Z599,(R Z5650 u96 96),Z599,Z599⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z7287,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,Z3018,(R Z4924 u96 96)⟩,⟨⟨(R u65 Z856 65),Z5784,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z7527 u28 28),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3545,Z5220⟩,⟨⟨Z1088,(R Z6843 u28 28),Z1088,Z1088⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7780 u31 31) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4399,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5370,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z6851 u31 31),Z1105,Z1105⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7788 u31 31),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u7 Z338 7),Z5485,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z7049,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,(R Z2690 u20 20),(R Z4810 u76 76)⟩,⟨⟨(R u79 Z626 79),Z5660,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1825,(R Z7298 u31 31),Z1825,Z1825⟩,(R u63 (R u57 Z3029 57) 63),(R Z4939 u96 96)⟩,⟨⟨Z882,(R Z5793 u107 107),Z882,Z882⟩,⟨(R u57 Z2095 57),(R Z7590 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3644,(R (R Z5238 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5394,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z6891 u28 28),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7844 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4683⟩,⟨⟨(R u65 Z427 65),Z5547,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7109 u31 31),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2825,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5693,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1862,(R Z7390 u116 116),Z1862,Z1862⟩,(R u128 Z3104 128),Z4975⟩,⟨⟨Z908,Z5829,Z908,Z908⟩,⟨Z2166,(R (R Z7643 u28 28) u31 31),Z2166,Z2166⟩,Z3854,Z5269⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5433 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1288,Z6931,Z1288,Z1288⟩,(R u98 Z2596 98),(R Z4747 u76 76)⟩,⟨⟨Z483,(R Z5596 u96 96),Z483,Z483⟩,⟨(R u98 Z1744 98),Z7164,(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2884,(R Z4860 u76 76)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5722 u107 107),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1924,Z7443,Z1924,Z1924⟩,Z3353,Z5016⟩,⟨⟨(R u84 Z1004 84),Z6733,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u48 Z2248 48),(R (R Z7736 u28 28) u31 31),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z4103,Z5308⟩⟩,⟨⟨⟨Z268,Z5461,Z268,Z268⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z6980 u116 116),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,(R Z2661 u116 116),(R Z4787 u76 76)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5622 u96 96) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u98 Z1763 98),(R Z7252 u28 28),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u57 Z2945 57),(R Z4890 u76 76)⟩,⟨⟨Z811,(R Z5759 u107 107),Z811,Z811⟩,⟨(R u7 Z1995 7),(R Z7481 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443,Z5198⟩,⟨⟨Z1058,(R Z6784 u31 31),Z1058,Z1058⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7762 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z4301,(R Z5344 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6865,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u48 Z2459 48),(R Z7793 u31 31),(R u48 Z2459 48),(R u48 Z2459 48)⟩,(R Z4459 u96 96)⟩,⟨⟨(R u7 Z342 7),Z5499,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1484,Z7064,Z1484,Z1484⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4820 u76 76)⟩,⟨⟨Z632,Z5668,Z632,Z632⟩,⟨Z1835,(R Z7334 u31 31),Z1835,Z1835⟩,(R u57 Z3034 57),Z4946⟩,⟨⟨(R u84 Z892 84),(R Z5804 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2119 121),(R Z7594 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3663,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5409,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1245 57),Z6897,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2544 121),(R Z7849 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4711⟩,⟨⟨Z436,(R Z5557 u107 107),Z436,Z436⟩,⟨(R u98 (R u65 Z1692 65) 98),Z7124,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u63 Z2836 63),(R Z4841 u76 76)⟩,⟨⟨Z679,Z5699,Z679,Z679⟩,⟨Z1879,Z7407,Z1879,Z1879⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z4982 u96 96) u107 107)⟩,⟨⟨Z917,Z5853,Z917,Z917⟩,⟨Z2194,(R Z7657 u31 31),Z2194,Z2194⟩,(R Z3995 u76 76),(R Z5277 u107 107)⟩⟩,⟨⟨⟨Z163,(R Z5438 u96 96),Z163,Z163⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6943,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2620,(R Z4769 u76 76)⟩,⟨⟨(R Z487 u76 76),(R Z5606 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u98 Z1751 98),Z7188,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4866 u76 76)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5729,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z7449 u28 28),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,Z3373,(R Z5023 u107 107)⟩,⟨⟨(R u84 Z1013 84),Z6749,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u48 Z2254 48),(R (R Z7740 u28 28) u31 31),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z4199,Z5317⟩⟩,⟨⟨⟨Z292,Z5467,Z292,Z292⟩,⟨Z1388,(R Z6998 u28 28),Z1388,Z1388⟩,Z2665,(R Z4795 u76 76)⟩,⟨⟨Z551,(R Z5629 u96 96),Z551,Z551⟩,⟨Z1787,(R Z7256 u28 28),Z1787,Z1787⟩,(R u121 Z2955 121),(R Z4895 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5775,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u48 Z2041 48),Z7485,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3491,Z5206⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6791 u116 116),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7766 u28 28) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4335 u107 107),(R Z5350 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),Z6875,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7825 u116 116),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z4539⟩,⟨⟨(R u1 Z392 1),Z5506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7078,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2757,(R Z4824 u76 76)⟩,⟨⟨(R u79 Z641 79),(R Z5674 u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u98 Z1845 98),Z7350,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R Z3069 u107 107) u127 127),Z4956⟩,⟨⟨Z899,(R Z5809 u107 107),Z899,Z899⟩,⟨Z2136,(R Z7601 u31 31),Z2136,Z2136⟩,Z3793,Z5258⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5415,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1270 121),Z6920,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2551 121),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z453,Z5578,Z453,Z453⟩,⟨(R u65 Z1700 65),(R Z7133 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u63 Z2843 63),(R Z4846 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5705,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1902,(R Z7421 u116 116),Z1902,Z1902⟩,(R u128 (R u126 Z3301 126) 128),(R Z4988 u96 96)⟩,⟨⟨(R u84 Z952 84),Z5858,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2207,(R Z7693 u28 28),Z2207,Z2207⟩,(R Z4039 u76 76),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5444,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6964,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2651,(R Z4773 u76 76)⟩,⟨⟨Z491,(R Z5612 u96 96),Z491,Z491⟩,⟨(R u98 Z1755 98),Z7197,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u128 Z2912 128),(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z758,Z5747,Z758,Z758⟩,⟨(R u98 Z1957 98),(R Z7456 u31 31),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3386,(R Z5027 u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6759,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u48 Z2260 48),(R (R Z7752 u28 28) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z4231,Z5323⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5471,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1392,Z7016,Z1392,Z1392⟩,Z2671,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨Z559,(R Z5644 u96 96),Z559,Z559⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z7263 u31 31) u116 116),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u121 Z2962 121),(R Z4901 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5780,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2068,(R Z7491 u28 28),Z2068,Z2068⟩,Z3505,Z5214⟩,⟨⟨Z1077,(R (R Z6839 u28 28) u31 31),Z1077,Z1077⟩,⟨Z2339,(R Z7777 u31 31),Z2339,Z2339⟩,Z4383,Z5355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5386 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,Z6880,Z1197,Z1197⟩,⟨Z2507,Z7831,Z2507,Z2507⟩,(R Z4603 u107 107)⟩,⟨⟨(R u65 Z418 65),Z5522,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z7090,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z653,(R Z5678 u107 107),Z653,Z653⟩,⟨Z1853,(R Z7359 u28 28),Z1853,Z1853⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z4963⟩,⟨⟨(R u84 Z904 84),Z5823,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7627,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z3821,Z5264⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5428,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u121 Z1277 121),Z6926,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z462,(R Z5587 u96 96),Z462,Z462⟩,⟨(R u98 Z1739 98),(R Z7141 u31 31),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z4853 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5717 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z7435 u31 31),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3325,Z5000⟩,⟨⟨(R u84 Z998 84),Z5866,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2244,Z7723,Z2244,Z2244⟩,Z4067,Z5300⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5454,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z6975,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,Z2657,(R Z4778 u76 76)⟩,⟨⟨(R Z514 u15 15),(R (R Z5617 u96 96) u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u98 Z1759 98),Z7211,(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R (R Z2927 u116 116) u118 118),(R Z4879 u76 76)⟩,⟨⟨(R u48 Z774 48),(R Z5755 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u7 Z1987 7),Z7469,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,Z5049⟩,⟨⟨Z1032,(R Z6769 u28 28),Z1032,Z1032⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7756 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,(R Z4263 u96 96),Z5337⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5478 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1429 84),(R Z7036 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2678,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨Z609,Z5653,Z609,Z609⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7288 u116 116),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u63 (R u57 Z3019 57) 63),Z4927⟩,⟨⟨Z859,Z5786,Z859,Z859⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7535 u31 31),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3546,(R Z5222 u96 96)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6844 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7781 u31 31),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4403,Z5363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5371,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,(R Z6852 u31 31),Z1108,Z1108⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7790 u31 31),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,(R Z4439 u96 96)⟩,⟨⟨(R u7 Z339 7),Z5494,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z7058 u28 28),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,(R Z2691 u20 20),(R Z4811 u76 76)⟩,⟨⟨(R u79 Z628 79),Z5661,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1826,Z7302,Z1826,Z1826⟩,(R u63 (R u57 Z3030 57) 63),Z4940⟩,⟨⟨(R Z885 u20 20),(R Z5794 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2100 57),(R Z7591 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3645,(R Z5239 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5395,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z6892 u31 31),Z1235,Z1235⟩,⟨(R u121 Z2538 121),Z7845,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4695⟩,⟨⟨(R u65 Z428 65),Z5549,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z7113,Z1659,Z1659⟩,Z2826,(R Z4838 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5695,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1869 u116 116),Z7391,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3107,Z4976⟩,⟨⟨Z909,Z5830,Z909,Z909⟩,⟨(R u98 Z2171 98),(R Z7648 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3866,Z5272⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5434 u96 96) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6936 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4748 u76 76)⟩,⟨⟨Z484,(R Z5598 u96 96),Z484,Z484⟩,⟨(R u98 Z1746 98),(R Z7165 u116 116),(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2885,(R Z4862 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5723 u107 107),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1928,(R (R Z7444 u28 28) u31 31),Z1928,Z1928⟩,Z3355,Z5017⟩,⟨⟨(R u84 Z1007 84),(R Z6738 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u48 Z2249 48),(R (R Z7737 u28 28) u31 31),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z4107,Z5310⟩⟩,⟨⟨⟨Z269,Z5462,Z269,Z269⟩,⟨Z1372,Z6988,Z1372,Z1372⟩,(R Z2662 u116 116),(R (R Z4790 u76 76) u107 107)⟩,⟨⟨Z547,(R (R Z5623 u96 96) u107 107),Z547,Z547⟩,⟨(R u98 Z1764 98),(R Z7253 u28 28),(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R u57 Z2946 57),(R Z4891 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5763,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),Z7482,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3445,(R Z5199 u107 107)⟩,⟨⟨Z1067,Z6786,Z1067,Z1067⟩,⟨Z2295,(R Z7763 u28 28),Z2295,Z2295⟩,Z4303,(R Z5346 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5377,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6866,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2461 48),(R (R Z7796 u31 31) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R Z4463 u96 96)⟩,⟨⟨(R u7 Z344 7),Z5500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,(R Z7072 u28 28),Z1487,Z1487⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4821 u76 76)⟩,⟨⟨Z635,Z5669,Z635,Z635⟩,⟨Z1836,Z7338,Z1836,Z1836⟩,(R u121 Z3046 121),Z4949⟩,⟨⟨(R u84 Z894 84),(R Z5805 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u121 Z2126 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3666,Z5247⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),Z6898,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2547 121),Z7850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4734 u76 76)⟩,⟨⟨Z440,Z5574,Z440,Z440⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z7128 u28 28) u31 31),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u63 Z2839 63),(R Z4843 u76 76)⟩,⟨⟨Z680,Z5700,Z680,Z680⟩,⟨Z1893,(R Z7413 u28 28),Z1893,Z1893⟩,(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z4985 u96 96)⟩,⟨⟨(R Z940 u20 20),Z5854,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2196,(R (R Z7658 u31 31) u116 116),Z2196,Z2196⟩,(R (R Z3999 u76 76) u96 96),(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5439 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1322,Z6955,Z1322,Z1322⟩,Z2621,(R Z4770 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5608 u96 96) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u98 Z1752 98),Z7189,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5730,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z7450 u28 28),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3375,(R Z5024 u107 107)⟩,⟨⟨(R u84 Z1017 84),Z6750,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u48 Z2255 48),(R Z7749 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z4211,(R Z5318 u107 107)⟩⟩,⟨⟨⟨Z293,Z5468,Z293,Z293⟩,⟨Z1389,(R Z7002 u31 31),Z1389,Z1389⟩,Z2667,(R Z4796 u76 76)⟩,⟨⟨Z553,(R Z5630 u96 96),Z553,Z553⟩,⟨Z1788,(R Z7258 u31 31),Z1788,Z1788⟩,(R u121 Z2956 121),(R Z4896 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2042,(R Z7486 u116 116),Z2042,Z2042⟩,Z3498,(R Z5209 u96 96)⟩,⟨⟨(R Z1074 u69 69),Z6792,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7767 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4359,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5382 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R Z6876 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z7827,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z4543⟩,⟨⟨(R u1 Z396 1),(R (R Z5512 u96 96) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7079,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2758,(R (R Z4827 u76 76) u96 96)⟩,⟨⟨Z644,(R Z5675 u107 107),Z644,Z644⟩,⟨(R u98 Z1846 98),(R Z7356 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3071,(R Z4957 u107 107)⟩,⟨⟨(R u84 Z901 84),(R Z5811 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2140,(R (R Z7603 u31 31) u116 116),Z2140,Z2140⟩,Z3794,(R Z5259 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5418 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1271 121),Z6921,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2556,(R Z4739 u76 76)⟩,⟨⟨Z456,Z5579,Z456,Z456⟩,⟨(R u65 Z1701 65),(R Z7134 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2848,(R Z4847 u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5709,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1903,(R Z7425 u31 31),Z1903,Z1903⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z4989 u96 96)⟩,⟨⟨Z958,Z5860,Z958,Z958⟩,⟨(R Z2210 u171 171),(R Z7699 u31 31),(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R Z4041 u76 76),Z5287⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5445 u107 107),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6965,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2652,(R Z4774 u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z5613 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u98 Z1756 98),Z7198,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u128 Z2913 128),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z770,Z5748,Z770,Z770⟩,⟨(R u98 Z1963 98),(R Z7457 u31 31),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3388,Z5031⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6760,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u48 Z2261 48),(R Z7753 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z4235,Z5324⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5473 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1393,(R Z7020 u116 116),Z1393,Z1393⟩,Z2672,(R Z4801 u76 76)⟩,⟨⟨Z561,(R Z5645 u96 96),Z561,Z561⟩,⟨(R (R Z1814 u67 67) u103 103),Z7283,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2963 121),Z4921⟩,⟨⟨(R u65 Z851 65),Z5781,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z2077 u103 103) u112 112),Z7508,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3506,Z5218⟩,⟨⟨Z1079,(R Z6841 u28 28),Z1079,Z1079⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7778 u31 31),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4387 u107 107),Z5359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5387 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1202,Z6884,Z1202,Z1202⟩,⟨(R u57 Z2509 57),Z7834,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4611 u107 107)⟩,⟨⟨(R u65 Z421 65),(R Z5523 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7097 u28 28),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨Z654,Z5683,Z654,Z654⟩,⟨(R u98 Z1855 98),(R Z7365 u31 31),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4970 u107 107)⟩,⟨⟨(R u84 Z905 84),Z5824,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7630 u116 116),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3823,Z5265⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5429,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u121 Z1279 121),Z6928,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4743 u76 76)⟩,⟨⟨Z472,(R Z5588 u96 96),Z472,Z472⟩,⟨(R u98 Z1740 98),(R (R Z7143 u31 31) u116 116),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4856 u76 76)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5719 u107 107),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7439,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3326,Z5010⟩,⟨⟨(R u84 Z999 84),Z5869,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2245,Z7731,Z2245,Z2245⟩,(R Z4071 u96 96),Z5301⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5455 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z6976,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,Z2658,(R Z4779 u76 76)⟩,⟨⟨(R Z515 u15 15),(R (R Z5619 u96 96) u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u98 Z1760 98),(R Z7217 u28 28),(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u57 Z2939 57),(R Z4880 u76 76)⟩,⟨⟨(R u48 Z777 48),(R Z5756 u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u7 Z1990 7),(R Z7472 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,Z5054⟩,⟨⟨Z1046,Z6779,Z1046,Z1046⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7759 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z4265,(R Z5340 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5479 u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1435 84),Z7038,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2680,(R Z4807 u76 76)⟩,⟨⟨(R Z620 u15 15),(R Z5654 u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1818,Z7289,Z1818,Z1818⟩,(R u57 Z3020 57),Z4934⟩,⟨⟨Z864,(R Z5790 u107 107),Z864,Z864⟩,⟨Z2083,Z7561,Z2083,Z2083⟩,Z3547,(R Z5226 u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6845 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2347 u125 125),(R Z7783 u31 31),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4409,(R Z5364 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5373 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6853 u31 31),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u63 Z2413 63),(R Z7791 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4451 u96 96)⟩,⟨⟨(R u7 Z340 7),Z5496,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z7059 u31 31),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,Z2719,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u79 Z629 79),(R Z5663 u107 107),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1827,Z7303,Z1827,Z1827⟩,(R u63 (R u57 Z3031 57) 63),Z4942⟩,⟨⟨(R Z887 u20 20),(R Z5802 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7592 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3647,(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5405,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),Z6894,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2541 121),(R Z7846 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4699⟩,⟨⟨(R u65 Z430 65),(R Z5553 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),Z7114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2827 63),(R Z4839 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5696,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1871,Z7396,Z1871,Z1871⟩,(R u128 Z3116 128),Z4977⟩,⟨⟨Z910,Z5832,Z910,Z910⟩,⟨(R u98 Z2177 98),(R Z7653 u31 31),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3868,Z5273⟩⟩,⟨⟨⟨Z141,(R Z5435 u96 96),Z141,Z141⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6937 u31 31),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2613,(R Z4749 u76 76)⟩,⟨⟨Z485,(R (R Z5599 u96 96) u107 107),Z485,Z485⟩,⟨(R u98 Z1749 98),Z7166,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2888,(R Z4864 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5727,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z7446 u28 28),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,Z3357,Z5018⟩,⟨⟨(R u84 Z1008 84),Z6743,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2252,(R (R Z7738 u28 28) u31 31),Z2252,Z2252⟩,Z4111,(R Z5314 u96 96)⟩⟩,⟨⟨⟨Z271,(R Z5464 u107 107),Z271,Z271⟩,⟨Z1374,(R Z6996 u28 28),Z1374,Z1374⟩,(R Z2663 u116 116),(R Z4793 u76 76)⟩,⟨⟨Z548,(R Z5627 u96 96),Z548,Z548⟩,⟨Z1765,(R Z7254 u28 28),Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4892 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5764,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z7483,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3446,Z5200⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6788,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2310,(R (R Z7764 u28 28) u116 116),Z2310,Z2310⟩,Z4315,(R Z5347 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),(R Z6867 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2463 48),Z7823,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4523⟩,⟨⟨Z387,Z5501,Z387,Z387⟩,⟨Z1490,(R Z7073 u31 31),Z1490,Z1490⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4822 u76 76)⟩,⟨⟨(R u79 Z637 79),Z5670,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1837,Z7340,Z1837,Z1837⟩,(R u121 Z3048 121),Z4950⟩,⟨⟨Z895,(R Z5807 u107 107),Z895,Z895⟩,⟨(R u121 Z2128 121),(R Z7596 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3668,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1265 121),(R Z6899 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2548 121),(R Z7852 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4735 u76 76)⟩,⟨⟨Z446,Z5575,Z446,Z446⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z7130 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u63 Z2840 63),(R Z4844 u76 76)⟩,⟨⟨Z683,Z5702,Z683,Z683⟩,⟨Z1894,(R Z7414 u31 31),Z1894,Z1894⟩,(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z4986 u96 96)⟩,⟨⟨(R u84 Z945 84),Z5855,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2198,Z7682,Z2198,Z2198⟩,(R Z4027 u76 76),(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5440 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1328,Z6959,Z1328,Z1328⟩,Z2623,(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R Z489 u76 76),(R Z5609 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u98 Z1753 98),(R Z7192 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5744,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u98 Z1951 98),(R (R Z7451 u28 28) u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3382,(R Z5025 u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6754 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2258,(R Z7750 u28 28),Z2258,Z2258⟩,(R Z4219 u107 107),Z5319⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5469,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1390,(R Z7003 u31 31),Z1390,Z1390⟩,Z2668,(R Z4797 u76 76)⟩,⟨⟨Z555,(R Z5639 u96 96),Z555,Z555⟩,⟨Z1791,(R Z7261 u31 31),Z1791,Z1791⟩,(R u121 Z2957 121),(R Z4898 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5777,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u48 Z2044 48),Z7487,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3500,Z5211⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6802,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7768 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4371 u96 96),Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5384 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z6878,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z7828 u116 116),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z4579⟩,⟨⟨(R u1 Z398 1),(R Z5518 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7080 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2761,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R Z650 u69 69),(R Z5676 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u98 Z1848 98),(R Z7357 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3079,Z4960⟩,⟨⟨(R u84 Z902 84),(R Z5812 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z7604 u31 31),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3799,Z5262⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5422 u107 107),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u121 Z1274 121),(R Z6922 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2560,(R Z4740 u76 76)⟩,⟨⟨Z457,Z5582,Z457,Z457⟩,⟨(R u65 Z1703 65),(R (R Z7135 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2852,(R Z4849 u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5712,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1905,Z7431,Z1905,Z1905⟩,Z3318,Z4992⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5863,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2242,(R Z7701 u31 31),Z2242,Z2242⟩,(R Z4043 u76 76),Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5446,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6969 u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2655,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z493,(R Z5614 u96 96),Z493,Z493⟩,⟨(R u98 Z1757 98),(R Z7200 u116 116),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2914,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u48 Z771 48),Z5750,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7458 u31 31),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3413,Z5033⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6762 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2262,(R Z7754 u28 28),Z2262,Z2262⟩,Z4241,Z5334⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5475 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1422 84),Z7021,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2674,(R Z4802 u76 76)⟩,⟨⟨Z564,(R Z5648 u96 96),Z564,Z564⟩,⟨(R (R Z1815 u67 67) u107 107),Z7284,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4922⟩,⟨⟨(R u65 Z854 65),Z5783,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7518,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3519,Z5219⟩,⟨⟨Z1082,(R Z6842 u28 28),Z1082,Z1082⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7779 u31 31),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4391,Z5360⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5388 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1205 u20 20),Z6885,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2512 57),Z7837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4631⟩,⟨⟨(R u65 Z422 65),(R Z5542 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z7098 u31 31),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z657,Z5684,Z657,Z657⟩,⟨(R u98 Z1857 98),Z7383,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4971⟩,⟨⟨(R u84 Z906 84),Z5826,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7631,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3824,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5431 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1280 121),Z6929,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z4745 u76 76)⟩,⟨⟨Z473,(R (R Z5589 u96 96) u107 107),Z473,Z473⟩,⟨(R u98 Z1741 98),Z7153,(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z4857 u76 76)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5720 u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1922 u69 69),Z7440,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3351,(R Z5012 u107 107)⟩,⟨⟨(R u84 Z1001 84),Z6713,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2246,(R (R Z7734 u28 28) u31 31),Z2246,Z2246⟩,Z4079,Z5304⟩⟩,⟨⟨⟨Z247,Z5456,Z247,Z247⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z6978,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,Z2659,(R Z4780 u76 76)⟩,⟨⟨(R Z519 u15 15),(R (R Z5620 u96 96) u107 107),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u98 Z1761 98),(R (R Z7248 u28 28) u31 31),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u57 Z2940 57),(R Z4881 u76 76)⟩,⟨⟨(R u48 Z778 48),(R Z5757 u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u7 Z1992 7),Z7474,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,Z5193⟩,⟨⟨Z1054,Z6780,Z1054,Z1054⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7760 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z4267,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5483,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z7043 u28 28),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,Z2683,(R Z4808 u76 76)⟩,⟨⟨(R Z621 u15 15),Z5655,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1823,Z7295,Z1823,Z1823⟩,(R u57 Z3021 57),Z4935⟩,⟨⟨Z869,(R Z5791 u107 107),Z869,Z869⟩,⟨(R u57 Z2086 57),(R Z7578 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3613,(R Z5235 u96 96)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z6846 u28 28) u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2401,(R (R Z7785 u31 31) u116 116),Z2401,Z2401⟩,Z4411,Z5365⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21871 ok21871)
