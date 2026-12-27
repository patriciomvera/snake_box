import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30281 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035945571099918422) (lf 936831191234117654) (lf 286725)) (node (lf 828759099600830600) (lf 1080949679992946716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 963880277192015930) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 1130493675550572552) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 7896017195049270280216) (lf 909828290939273254) (lf 1695919)) (node (lf 12282388627) (lf 94566456328236) (lf 12282388627) (lf 12282388627)) (node (lf 6376087579) (lf 1035933474257207360) (lf 6376087579) (lf 6376087579)) (node (lf 3350935) (lf 1130500274633703462) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 83571340165144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 900818887560986676) (lf 12953559221) (lf 12953559221)) (node (lf 65428391780391) (lf 1008916274808094792) (lf 65428391780391) (lf 65428391780391)) (node (lf 3416479) (lf 6124994647185017716744) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1026906483658801180) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 900819987072614454) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 8855464093750886432854) (lf 974899) (lf 974899)) (node (lf 963870384875814966) (lf 6272586616372495335436) (lf 963870384875814966) (lf 963870384875814966)))) (node (node (node (lf 1597587) (lf 1117015861950873696) (lf 999900282413105174) (lf 1597587)) (node (lf 97318390292621) (lf 819749694074175532) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 136347495530554) (lf 5839151171) (lf 5839151171)) (node (lf 3227925) (lf 1130500272888872972) (lf 3227925) (lf 3227925))) (node (node (lf 5570207763) (lf 819738703521300504) (lf 936849889374634032) (lf 5570207763)) (node (lf 846777897163571348) (lf 9150593961442522431532) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825498701911) (lf 1080969471202115648) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 1130507971886301232) (lf 3195211) (lf 3195211))) (node (node (lf 828746454143238280) (lf 1080947480969691160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565935550622) (lf 8412679166894570913844) (lf 105565935550622) (lf 105565935550622)) (node (lf 2040039) (lf 117653784674380) (lf 2040039) (lf 2040039)) (node (lf 83571944144920) (lf 936823494652723208) (lf 83571944144920) (lf 83571944144920))) (node (node (lf 10773348927599370608674) (lf 900805692481929244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 100064014467126) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 123153758814298) (lf 2023543) (lf 2023543)) (node (lf 123154362794042) (lf 828759097855049740) (lf 123154362794042) (lf 123154362794042)))) (node (node (node (lf 13221601413) (lf 136348502573176) (lf 936849887898239002) (lf 13221601413)) (node (lf 11745452199) (lf 1008900880973905964) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 1080987063388209210) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178789) (lf 1130514567211335702) (lf 3178789) (lf 3178789))) (node (node (lf 10182728842672787832836) (lf 8486367048604578218008) (lf 936857586492899398) (lf 10182728842672787832836)) (node (lf 105015642742935) (lf 819754093328646196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457250336) (lf 1080969471202246720) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375461) (lf 1130514570432561222) (lf 3375461) (lf 3375461))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 1035926877456089140) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676909) (lf 1035951066443415628) (lf 15906676909) (lf 15906676909)) (node (lf 85771235721244) (lf 8781442887394336833544) (lf 85771235721244) (lf 85771235721244))) (node (node (lf 125905692565637) (lf 1080949679992700956) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712329) (lf 8412724203990356328502) (lf 1712329) (lf 1712329)) (node (lf 16577650871) (lf 1026943867457142880) (lf 16577650871) (lf 16577650871)) (node (lf 105562445267008) (lf 828747003763834900) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 1155085) (lf 6641602569237720039448) (lf 891820483057057824) (lf 1155085)) (node (lf 12953460909) (lf 900814488574951468) (lf 12953460909) (lf 12953460909)) (node (lf 16711950551) (lf 131949851967546) (lf 16711950551) (lf 16711950551)) (node (lf 3375413) (lf 137999715434528) (lf 3375413) (lf 3375413))) (node (node (lf 1237015) (lf 1026904284635693080) (lf 8191291226307494019142) (lf 1237015)) (node (lf 12416639129) (lf 1035926877187293236) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 8265105225299742343240) (lf 1876069) (lf 1876069)) (node (lf 3441009) (lf 7231754255613330292744) (lf 3441009) (lf 3441009))) (node (node (lf 14966579351) (lf 819740899189112860) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1080963973643714614) (lf 13624729795) (lf 13624729795)) (node (lf 62129856716849) (lf 1117024657037197388) (lf 62129856716849) (lf 62129856716849)) (node (lf 94567328989228) (lf 8781532959386884407304) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12416589991) (lf 1116978477548650524) (lf 12416589991) (lf 12416589991)) (node (lf 5167996997) (lf 100064014712886) (lf 5167996997) (lf 5167996997)) (node (lf 2105533) (lf 1080989263351119972) (lf 2105533) (lf 2105533)) (node (lf 1117002667811340360) (lf 855785094202769428) (lf 1117002667811340360) (lf 1117002667811340360))))) (node (node (node (node (lf 1106053) (lf 123154631229530) (lf 6493992586751244533782) (lf 1106053)) (node (lf 1342130966025822242) (lf 1080949680932519964) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 62128917192781) (lf 1035937872303685690) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 138001058430984) (lf 3252619) (lf 3252619))) (node (node (lf 401421) (lf 810731502924365848) (lf 8191246172719034187814) (lf 401421)) (node (lf 169328347856932) (lf 963864885371519020) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 105561572606016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473729) (lf 1130517866820010022) (lf 3473729) (lf 3473729))) (node (node (lf 18143619768329) (lf 8855446045267516456984) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 9150485879449511854132) (lf 12685058205) (lf 12685058205)) (node (lf 13208400238163494748198) (lf 8855464086054305038408) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441023) (lf 7231799291609604079624) (lf 3441023) (lf 3441023))) (node (node (lf 11476983971) (lf 1116978477548388380) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558448218178) (lf 900819988146356278) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1666396739890462770) (lf 1035945570495938646) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035927978913873974) (lf 7305604284502109274124) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 1409359877) (lf 125353654730852) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 130304007577741) (lf 7896026213243641315372) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 117654858416186) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 1130517865075179532) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 83568923983896) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 1499191) (lf 1035922479409578028) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 1008911876761583680) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162451) (lf 1130525564072607792) (lf 3162451) (lf 3162451))) (node (node (lf 1270046982634954770) (lf 1080947481909264408) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1581121) (lf 1008905279020679220) (lf 1581121) (lf 1581121)) (node (lf 2040037) (lf 117654858416204) (lf 2040037) (lf 2040037)) (node (lf 1026904287253135384) (lf 828753600028393480) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 12148056227) (lf 8412616103305648078876) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142154248) (lf 8486466144289054965814) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8121147447) (lf 125352782102618) (lf 8121147447) (lf 8121147447)) (node (lf 9329000506) (lf 936849886958714892) (lf 9329000506) (lf 9329000506)))) (node (node (node (lf 1122439) (lf 702645108646051864) (lf 999890383049900064) (lf 1122439)) (node (lf 16040452263) (lf 94566456180780) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 125351439925306) (lf 14430134423) (lf 14430134423)) (node (lf 3162407) (lf 137999044313114) (lf 3162407) (lf 3162407))) (node (node (lf 10537312403) (lf 900803493458673688) (lf 999910180299456586) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8486322028001467220020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 1080969472141819968) (lf 1859683) (lf 1859683)) (node (lf 3506533) (lf 1130517869235929162) (lf 3506533) (lf 3506533))) (node (node (lf 86322065875085) (lf 7084360458003596869660) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151792) (lf 98964503085108) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69826572574827) (lf 123153758814284) (lf 69826572574827) (lf 69826572574827)) (node (lf 1026906486007955484) (lf 909828288926007304) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 56628540137507) (lf 8265105201110486532124) (lf 56628540137507) (lf 56628540137507)) (node (lf 50032947060803) (lf 9150593966940080570422) (lf 50032947060803) (lf 50032947060803)) (node (lf 25233924214) (lf 9150621011627589025888) (lf 25233924214) (lf 25233924214)) (node (lf 109960223096904) (lf 7674539170375017906196) (lf 109960223096904) (lf 109960223096904)))) (node (node (node (lf 774704907278172292) (lf 7895981166252251250712) (lf 999907975236206624) (lf 774704907278172292)) (node (lf 1080969475564880044) (lf 8412616112101741101100) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1843401) (lf 900825484630753344) (lf 1843401) (lf 1843401)) (node (lf 3522869) (lf 16845832224) (lf 3522869) (lf 3522869))) (node (node (lf 1252030384833749010) (lf 1116976278525280280) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 136902151184565) (lf 7379562419573154644020) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603336999258325028) (lf 8855401035659521736776) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359091) (lf 666607513789169672) (lf 3359091) (lf 3359091))) (node (node (lf 35736342732825) (lf 8412535038512355262492) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 864791189114060854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 202317723467824) (lf 1026938369496268886) (lf 202317723467824) (lf 202317723467824)) (node (lf 819754097288069172) (lf 8781587002582412951560) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 1515687) (lf 1008892085552283676) (lf 1515687) (lf 1515687)) (node (lf 5167947789) (lf 900825483422728250) (lf 5167947789) (lf 5167947789)) (node (lf 1720444884563640414) (lf 126452293779558) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 9328869452) (lf 7305793440084505690132) (lf 9328869452) (lf 9328869452))))) (node (node (node (node (lf 1597573) (lf 9329000538) (lf 6494019608349008805910) (lf 1597573)) (node (lf 94569476931722) (lf 7084360466799689891884) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353743) (lf 109959619084346) (lf 132506252353743) (lf 132506252353743)) (node (lf 3416479) (lf 1130514566271811592) (lf 3416479) (lf 3416479))) (node (node (lf 663561) (lf 7084369463003828371480) (lf 999900283755282474) (lf 663561)) (node (lf 101716973740181) (lf 1026915279752085548) (lf 101716973740181) (lf 101716973740181)) (node (lf 745501) (lf 963875880487796800) (lf 745501) (lf 745501)) (node (lf 3227973) (lf 138001058709546) (lf 3227973) (lf 3227973))) (node (node (lf 1261025489527685128) (lf 1026904285038542872) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956091) (lf 1008905279020564532) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040911047) (lf 8855473093253559795784) (lf 16040911047) (lf 16040911047)) (node (lf 774702707851493400) (lf 693629111553441800) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 15235113123) (lf 7896071240443822080028) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 963870381587398710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023603) (lf 9150666042126304673878) (lf 2023603) (lf 2023603)) (node (lf 100064618856502) (lf 855760899175350284) (lf 100064618856502) (lf 100064618856502)))) (node (node (node (lf 4630683653) (lf 126452897923174) (lf 765696601867157530) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 8855256905078282829868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728661) (lf 125351037190202) (lf 1728661) (lf 1728661)) (node (lf 3424537) (lf 1130507970007253012) (lf 3424537) (lf 3424537))) (node (node (lf 14161207443) (lf 83569997725720) (lf 999903583229689918) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1080958476085968940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123160269275294) (lf 8486529200181396406336) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178845) (lf 138002266783818) (lf 3178845) (lf 3178845))) (node (node (lf 87421711769747) (lf 7379472334386467536924) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 1116991671688183860) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040009) (lf 123151745499212) (lf 2040009) (lf 2040009)) (node (lf 1116976279532273688) (lf 6494019600652427411464) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 12148121765) (lf 9150485866255372320796) (lf 12148121765) (lf 12148121765)) (node (lf 13490512069) (lf 963870384271835190) (lf 13490512069) (lf 13490512069)) (node (lf 7986798679) (lf 126452293746778) (lf 7986798679) (lf 7986798679)) (node (lf 9060728890) (lf 8781532961585907662860) (lf 9060728890) (lf 9060728890)))) (node (node (node (lf 1122313) (lf 702645110793535512) (lf 909823886718533664) (lf 1122313)) (node (lf 62126769446957) (lf 864785692495446060) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430036119) (lf 126450951569466) (lf 14430036119) (lf 14430036119)) (node (lf 3309863) (lf 1130500273828397082) (lf 3309863) (lf 3309863))) (node (node (lf 10537345173) (lf 8412616101106624823320) (lf 7305793463174249873470) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 819754096684089396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 1008916274136842312) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 1130534362313244752) (lf 3457383) (lf 3457383))) (node (node (lf 103364630364308) (lf 8264952078723155656732) (lf 103364630364308) (lf 103364630364308)) (node (lf 4765294659) (lf 900819985864540214) (lf 4765294659) (lf 4765294659)) (node (lf 1648386740300103782) (lf 125352782102604) (lf 1648386740300103782) (lf 1648386740300103782)) (node (lf 1080949681804935196) (lf 7231979435594699227144) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 12282290339) (lf 8855401011470265925660) (lf 12282290339) (lf 12282290339)) (node (lf 1486246157188948034) (lf 8855464076158700388406) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2040055) (lf 9150666047623862812768) (lf 2040055) (lf 2040055)) (node (lf 109960491647048) (lf 882786895388737556) (lf 109960491647048) (lf 109960491647048)))) (node (node (node (lf 1302667) (lf 8486276976612030644248) (lf 999900283352629284) (lf 1302667)) (node (lf 3557187619) (lf 900814491930394668) (lf 3557187619) (lf 3557187619)) (node (lf 1646745) (lf 900825485704495168) (lf 1646745) (lf 1646745)) (node (lf 3506487) (lf 138002668584992) (lf 3506487) (lf 3506487))) (node (node (lf 100615985504407) (lf 8412679151501408124952) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 1026930672914874440) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408249) (lf 7231790284410349322248) (lf 3408249) (lf 3408249))) (node (node (lf 6509830169) (lf 9150404801462079504412) (lf 6509830169) (lf 6509830169)) (node (lf 55530505183301) (lf 8412580088802280210486) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177937) (lf 1117010363385856086) (lf 16175177937) (lf 16175177937)) (node (lf 1026919680415924276) (lf 828743704692031500) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 1450149) (lf 8486529180390187106332) (lf 1450149) (lf 1450149)) (node (lf 14966989007) (lf 1008911876090232890) (lf 14966989007) (lf 14966989007)) (node (lf 17249018097) (lf 131949851967594) (lf 17249018097) (lf 17249018097)) (node (lf 9329000524) (lf 8191246162823429537812) (lf 9329000524) (lf 9329000524))))) (node (node (node (node (lf 1204363) (lf 9060728922) (lf 855785094336987158) (lf 1204363)) (node (lf 26941055131661) (lf 810742496966901804) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670280) (lf 125351037075514) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3547567) (lf 1130488178260787212) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 8486322012608304431128) (lf 8781505956480817807402) (lf 1204243)) (node (lf 103916265447573) (lf 94566456442924) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567305452923486236) (lf 1008911876090445888) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3408201) (lf 1130517867088445482) (lf 3408201) (lf 3408201))) (node (node (lf 101715094462601) (lf 1035911484293300248) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691372719) (lf 1080962874132234292) (lf 106115691372719) (lf 106115691372719)) (node (lf 9076870067985174806694) (lf 109959619362888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 864774700399067160) (lf 101164196823048) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 55528894275619) (lf 8486367050803601473564) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 1035927976699068470) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859795) (lf 1035951066443415642) (lf 1859795) (lf 1859795)) (node (lf 9328754746) (lf 828753600296828940) (lf 9328754746) (lf 9328754746)))) (node (node (node (lf 11074084997) (lf 9060728938) (lf 891797393312579610) (lf 11074084997)) (node (lf 11879702699) (lf 900814488306401324) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470487) (lf 136347495645242) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244315) (lf 137998775877654) (lf 3244315) (lf 3244315))) (node (node (lf 29138736029715) (lf 7379562404179991855128) (lf 936856486981271620) (lf 29138736029715)) (node (lf 101717107859607) (lf 1116987274044571692) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338129) (lf 1026926276613275712) (lf 6510338129) (lf 6510338129)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 8855446060660679245876) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098538) (lf 131948912263244) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85770967138332) (lf 7305703361494888349704) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 15369412773) (lf 1008892084881031196) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 100062672404534) (lf 14027399365) (lf 14027399365)) (node (lf 16712130775) (lf 1117024657037197402) (lf 16712130775) (lf 16712130775)) (node (lf 963875882433953856) (lf 7674521155976508391444) (lf 963875882433953856) (lf 963875882433953856)))) (node (node (node (lf 1155211) (lf 702645111867277336) (lf 111063023042592) (lf 1155211)) (node (lf 11879702701) (lf 864785693569187884) (lf 11879702701) (lf 11879702701)) (node (lf 1761481) (lf 131948912394298) (lf 1761481) (lf 1761481)) (node (lf 3260715) (lf 1130514567479771162) (lf 3260715) (lf 3260715))) (node (node (lf 10537312389) (lf 9150485864056349065240) (lf 8191246185913173721150) (lf 10537312389)) (node (lf 101717107974297) (lf 963869282075623476) (lf 101717107974297) (lf 101717107974297)) (node (lf 15369789603) (lf 1080973869248512072) (lf 15369789603) (lf 15369789603)) (node (lf 3244399) (lf 5682227753418909384712) (lf 3244399) (lf 3244399))) (node (node (lf 10671579287) (lf 810733703289798684) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1008906378532044854) (lf 13356277955) (lf 13356277955)) (node (lf 131957436039342) (lf 126452293746764) (lf 131957436039342) (lf 131957436039342)) (node (lf 94567328743468) (lf 8781505937789120135176) (lf 94567328743468) (lf 94567328743468))) (node (node (lf 11879637157) (lf 1026906483659063324) (lf 11879637157) (lf 11879637157)) (node (lf 113263322349706) (lf 9150620988537844842550) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105595) (lf 1035953267077333092) (lf 2105595) (lf 2105595)) (node (lf 1035937874518523976) (lf 828753600833699860) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 1433735) (lf 774702707247513624) (lf 7453250308979743342630) (lf 1433735)) (node (lf 12282405043) (lf 1026915279751970860) (lf 12282405043) (lf 12282405043)) (node (lf 16711753881) (lf 963875879145537600) (lf 16711753881) (lf 16711753881)) (node (lf 3440955) (lf 1130500274499485732) (lf 3440955) (lf 3440955))) (node (node (lf 6715326495144419672198) (lf 1008889885857890328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629418) (lf 8855301945472603127860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892455) (lf 1117002666804461640) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 8781316786604770230280) (lf 3506553) (lf 3506553))) (node (node (lf 2885984291) (lf 85767007715356) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 9150449851752004452406) (lf 15369543875) (lf 15369543875)) (node (lf 16174948529) (lf 8855446079352376918102) (lf 16174948529) (lf 16174948529)) (node (lf 864791193341919286) (lf 6051207673089068548108) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 12416589961) (lf 1026906485403975708) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 1080969471201902650) (lf 16040714443) (lf 16040714443)) (node (lf 17248952513) (lf 1130484879457419272) (lf 17248952513) (lf 17248952513)) (node (lf 9060728908) (lf 792716001010778134) (lf 9060728908) (lf 9060728908)))))) (node (node (node (node (node (lf 548883) (lf 1080981567373705302) (lf 999881586956828694) (lf 548883)) (node (lf 1400875) (lf 1116978477548781596) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 109957203165242) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 1130494775062216712) (lf 3195139) (lf 3195139))) (node (node (lf 927837191354269830) (lf 810731501850624024) (lf 936849888703545382) (lf 927837191354269830)) (node (lf 819754100241744018) (lf 963864884297777196) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107586587) (lf 105560230428736) (lf 6107586587) (lf 6107586587)) (node (lf 3375425) (lf 138001058676774) (lf 3375425) (lf 3375425))) (node (node (lf 1253401) (lf 8412724187497681911832) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 8265042163909842763828) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 8855446071655795523656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359103) (lf 6493929528659879837704) (lf 3359103) (lf 3359103))) (node (node (lf 11476967587) (lf 1035913683047759900) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8265042165009354391606) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 1026938371241181270) (lf 811091) (lf 811091)) (node (lf 100064886997046) (lf 828747003226963980) (lf 100064886997046) (lf 100064886997046)))) (node (node (node (lf 1597603) (lf 123154363039840) (lf 1071957876451164182) (lf 1597603)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 8456339514) (lf 5839151123) (lf 5839151123)) (node (lf 3277077) (lf 1130507969470382092) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 864774695634288664) (lf 8781505959779352690736) (lf 1812127763)) (node (lf 828761849185206420) (lf 1008900882987483180) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451415) (lf 1116998268757950528) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244363) (lf 1130512369932877872) (lf 3244363) (lf 3244363))) (node (node (lf 1269787) (lf 1116976278525526040) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 8486466143189543338036) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892553) (lf 1008923970718318668) (lf 1892553) (lf 1892553)) (node (lf 83572212580376) (lf 999873890375434248) (lf 83572212580376) (lf 83572212580376))) (node (node (lf 10773348923200854310916) (lf 7896107269240841109532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 963870381855916086) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 125351439925338) (lf 8523817079) (lf 8523817079)) (node (lf 123154631229498) (lf 855785093665898508) (lf 123154631229498) (lf 123154631229498)))) (node (node (node (lf 11074183301) (lf 136348771008632) (lf 936838887815544864) (lf 11074183301)) (node (lf 12819226795) (lf 94565114003500) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 1117015860944044090) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227941) (lf 1130517865746268182) (lf 3227941) (lf 3227941))) (node (node (lf 10182836931262867980292) (lf 864774698452910104) (lf 999907981276201030) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 7896026217641687826484) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321425) (lf 1116998268758081600) (lf 15101321425) (lf 15101321425)) (node (lf 3391845) (lf 1130517868967493702) (lf 3391845) (lf 3391845))) (node (node (lf 1946378261) (lf 774704906270769180) (lf 1946378261) (lf 1946378261)) (node (lf 869299194305118384) (lf 8855473082258443518004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131957302001836) (lf 123152416637004) (lf 131957302001836) (lf 131957302001836)) (node (lf 963856091224653852) (lf 855785093397463048) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 125906229436549) (lf 1116978477548535836) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 8486511180285328752694) (lf 14027399305) (lf 14027399305)) (node (lf 1117028512710705334) (lf 8855464099248444571744) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1116998269764829248) (lf 7010456383720266088468) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 3020005381) (lf 6715389545532692463640) (lf 936856480001851424) (lf 3020005381)) (node (lf 16174686381) (lf 7896107278036934131756) (lf 16174686381) (lf 16174686381)) (node (lf 15101255833) (lf 136347898544186) (lf 15101255833) (lf 15101255833)) (node (lf 3391797) (lf 137999849668640) (lf 3391797) (lf 3391797))) (node (node (lf 30238247673875) (lf 1035911484024651800) (lf 8781587036667273412678) (lf 30238247673875)) (node (lf 16711622839) (lf 1080962874132086836) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 8412679177889687191624) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457393) (lf 7305541231908302716936) (lf 3457393) (lf 3457393))) (node (node (lf 14966841503) (lf 7896026204447548293148) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1116992771199549494) (lf 14161600707) (lf 14161600707)) (node (lf 202317723713616) (lf 131949851967564) (lf 202317723713616) (lf 202317723713616)) (node (lf 1080958477897957420) (lf 7674737322161552801800) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 11879637129) (lf 85770363420700) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 9150666024534118629430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 1117018060370149476) (lf 1941693) (lf 1941693)) (node (lf 1117002668079775816) (lf 891813891221798932) (lf 1117002668079775816) (lf 1117002668079775816))))) (node (node (node (node (lf 1138821) (lf 125353654517850) (lf 828752501456273430) (lf 1138821)) (node (lf 1342130966965346338) (lf 1116978477951549468) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 62128917192777) (lf 109958276907066) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260675) (lf 1130507969201946632) (lf 3260675) (lf 3260675))) (node (node (lf 663565) (lf 8855247886883911794712) (lf 828759099868315690) (lf 663565)) (node (lf 169328347856916) (lf 8855401020266358947884) (lf 169328347856916) (lf 169328347856916)) (node (lf 50033349713947) (lf 963875879414054976) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 1130525563401519142) (lf 3522881) (lf 3522881))) (node (node (lf 18143619751945) (lf 9150593950447406153752) (lf 18143619751945) (lf 18143619751945)) (node (lf 12684992669) (lf 900818889976905780) (lf 12684992669) (lf 12684992669)) (node (lf 16040911075) (lf 9150611991234194735176) (lf 16040911075) (lf 16040911075)) (node (lf 3473791) (lf 7305586267904576503816) (lf 3473791) (lf 3473791))) (node (node (lf 12013854883) (lf 85770363158556) (lf 12013854883) (lf 12013854883)) (node (lf 1468229559387750471) (lf 8855337975369133785142) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2056439) (lf 1080981565830152278) (lf 2056439) (lf 2056439)) (node (lf 100064887128118) (lf 7674539165976971395084) (lf 100064887128118) (lf 100064887128118)))) (node (node (node (lf 2483101701) (lf 126452897759334) (lf 7674728322658879438870) (lf 2483101701)) (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1080981565829988410) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 1130525561656688652) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 1008889885857628184) (lf 882809992917844030) (lf 12013707411)) (node (lf 34638307581975) (lf 8855473077860397006892) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 8855446067257749012544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359063) (lf 1130534360165761072) (lf 3359063) (lf 3359063))) (node (node (lf 1270064574820999186) (lf 1116976278928293912) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 35738356162593) (lf 1026919677798596660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876169) (lf 1080981565829988428) (lf 1876169) (lf 1876169)) (node (lf 1035911486239457304) (lf 7231871349203642138632) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 15369281699) (lf 8486403079600620503068) (lf 15369281699) (lf 15369281699)) (node (lf 1477224663142137864) (lf 963870382929657910) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523800679) (lf 126450951569498) (lf 8523800679) (lf 8523800679)) (node (lf 131950724382778) (lf 1071957875780075532) (lf 131950724382778) (lf 131950724382778)))) (node (node (node (lf 1237127) (lf 7379400274593406222360) (lf 101166881308704) (lf 1237127)) (node (lf 16040583343) (lf 7379562415175108132908) (lf 16040583343) (lf 16040583343)) (node (lf 14967038151) (lf 1080989262411497530) (lf 14967038151) (lf 14967038151)) (node (lf 3211559) (lf 1130493676758532122) (lf 3211559) (lf 3211559))) (node (node (lf 12147925139) (lf 7896107267041817853976) (lf 999913478834339920) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 819754095341912116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 1116998269160849472) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 1130525565817438282) (lf 3539301) (lf 3539301))) (node (node (lf 103914386186381) (lf 810733699934355484) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231119024) (lf 9150666023434607001652) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69826572574823) (lf 125351439925324) (lf 69826572574823) (lf 69826572574823)) (node (lf 1035913685262712860) (lf 936849886690279432) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 161631833481250) (lf 8412679153700431380508) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979623499) (lf 1008906380545622070) (lf 58829979623499) (lf 58829979623499)) (node (lf 25233924214) (lf 1035951068054077536) (lf 25233924214) (lf 25233924214)) (node (lf 109960491532360) (lf 765693303332274196) (lf 109960491532360) (lf 109960491532360)))) (node (node (node (lf 85771370446980) (lf 774702704831594520) (lf 1071978764487606304) (lf 85771370446980)) (node (lf 1466419) (lf 8486403088396713525292) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 8265042170506912530496) (lf 2040033) (lf 2040033)) (node (lf 3359031) (lf 138001460477984) (lf 3359031) (lf 3359031))) (node (node (lf 1252047977019793426) (lf 83571340050456) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12416622745) (lf 864790089602433076) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 9150548940839411433544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391859) (lf 6124985639985762959368) (lf 3391859) (lf 3391859))) (node (node (lf 53328528777241) (lf 8486322014807327686684) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 16175194321) (lf 1035945568885227606) (lf 16175194321) (lf 16175194321)) (node (lf 900818890580885556) (lf 8781650052977196253192) (lf 900818890580885556) (lf 900818890580885556))) (node (node (lf 1368201) (lf 8855446047466539712540) (lf 1368201) (lf 1368201)) (node (lf 12248998395249496195084) (lf 105558217064506) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1720444884563640382) (lf 9150666050922397696102) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 123154362794060) (lf 7674728321559367811092) (lf 123154362794060) (lf 123154362794060))))) (node (node (node (node (lf 1204359) (lf 131950724382810) (lf 828755799991205910) (lf 1204359)) (node (lf 95668988559498) (lf 7379508371979579588652) (lf 95668988559498) (lf 95668988559498)) (node (lf 123159329751240) (lf 117653516156986) (lf 123159329751240) (lf 123159329751240)) (node (lf 3449251) (lf 1130517864806744072) (lf 3449251) (lf 3449251))) (node (node (lf 401441) (lf 7379517368183718068248) (lf 1071957877793341482) (lf 401441)) (node (lf 103915996995749) (lf 94565114265644) (lf 103915996995749) (lf 103915996995749)) (node (lf 794701) (lf 8855401031261475225664) (lf 794701) (lf 794701)) (node (lf 3211591) (lf 1130507971483648042) (lf 3211591) (lf 3211591))) (node (node (lf 1261025489527668744) (lf 8855464059666025971736) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823350956087) (lf 1026919677798481972) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 1035937873914544200) (lf 16040911015) (lf 16040911015)) (node (lf 810731504870522904) (lf 828747002958528520) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 8338730055520019054755) (lf 864776896402423836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 100061598548022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 1080981566769725526) (lf 2056419) (lf 2056419)) (node (lf 100064887291958) (lf 882782497342226444) (lf 100064887291958) (lf 100064887291958)))) (node (node (node (lf 4630814725) (lf 131950724382826) (lf 101165404782618) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 9150404810258172526636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1613973) (lf 126450683035706) (lf 1613973) (lf 1613973)) (node (lf 3490073) (lf 1130514567077117972) (lf 3490073) (lf 3490073))) (node (node (lf 12013756563) (lf 1080947480969297944) (lf 1071961177267748926) (lf 12013756563)) (node (lf 105015777091751) (lf 94566456573996) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926440472734) (lf 1026926275271098432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195229) (lf 138002669437008) (lf 3195229) (lf 3195229))) (node (node (lf 711654513434574986) (lf 774704902915325980) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926222913568) (lf 98964502954036) (lf 175926222913568) (lf 175926222913568)) (node (lf 1117024664420122824) (lf 125351037190220) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 83571944439832) (lf 7231889363602151653384) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 11611185285) (lf 900805695837372444) (lf 11611185285) (lf 11611185285)) (node (lf 14027399367) (lf 1008906378532306998) (lf 14027399367) (lf 14027399367)) (node (lf 7986798647) (lf 131948912394330) (lf 7986798647) (lf 7986798647)) (node (lf 9329164346) (lf 6124994653782087483412) (lf 9329164346) (lf 9329164346)))) (node (node (node (lf 1677795333) (lf 8264843990133075312664) (lf 104465953177632) (lf 1677795333)) (node (lf 7583703085) (lf 8265006130714777223212) (lf 7583703085) (lf 7583703085)) (node (lf 122609976533143) (lf 1080990361923141690) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 138001058578458) (lf 3162411) (lf 3162411))) (node (node (lf 99516071190661) (lf 8486403077401597247512) (lf 7674728344649111994430) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 864790088797077556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459523) (lf 1026930672914759752) (lf 7181459523) (lf 7181459523)) (node (lf 3391851) (lf 1130534363252768862) (lf 3391851) (lf 3391851))) (node (node (lf 103364630364300) (lf 8412526031313100505116) (lf 103364630364300) (lf 103364630364300)) (node (lf 5033730115) (lf 100060658876470) (lf 5033730115) (lf 5033730115)) (node (lf 131957436235982) (lf 126450951569484) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116978478555529244) (lf 7305766411889671651336) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12282355879) (lf 9150548916650155622428) (lf 12282355879) (lf 12282355879)) (node (lf 113263322349706) (lf 1026920779055136822) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130745) (lf 1080987064327864416) (lf 16712130745) (lf 16712130745)) (node (lf 1008916276754251848) (lf 891794094777696276) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 1433739) (lf 774702705905336344) (lf 1071957877390688292) (lf 1433739)) (node (lf 3557187603) (lf 963864884029259820) (lf 3557187603) (lf 3557187603)) (node (lf 2039961) (lf 8855337980866691924032) (lf 2039961) (lf 2039961)) (node (lf 3522871) (lf 138003608223776) (lf 3522871) (lf 3522871))) (node (node (lf 118209782161559) (lf 963853890255241240) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150449853405433594008) (lf 8412580087702768582708) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15906676933) (lf 1035937872303833160) (lf 15906676933) (lf 15906676933)) (node (lf 3424633) (lf 7305577260705321746440) (lf 3424633) (lf 3424633))) (node (node (lf 53330676293657) (lf 819740902544556060) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530236715013) (lf 8486367065097252634678) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177905) (lf 117656200626262) (lf 16175177905) (lf 16175177905)) (node (lf 1116991672695062580) (lf 7010429357724455305228) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 12416491657) (lf 1026906484061798428) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1026926274868150330) (lf 16040730831) (lf 16040730831)) (node (lf 17249018081) (lf 136347898544234) (lf 17249018081) (lf 17249018081)) (node (lf 131950724382796) (lf 8191291198819703324692) (lf 131950724382796) (lf 131950724382796))))) (node (node (node (node (lf 1335435) (lf 1026943869403299936) (lf 882806692101259286) (lf 1335435)) (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430984) (lf 126450682921018) (lf 131956429430984) (lf 131956429430984)) (node (lf 3383707) (lf 137998104789004) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 819738702179123224) (lf 855785096081817648) (lf 1543675923)) (node (lf 101716973625493) (lf 8412724198492798189612) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 1026926274868363328) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 1130525563669954602) (lf 3457353) (lf 3457353))) (node (node (lf 10268893321) (lf 8855473066865280729112) (lf 10268893321) (lf 10268893321)) (node (lf 106115691372703) (lf 98964502839348) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175128805) (lf 9150666034429723279432) (lf 16175128805) (lf 16175128805)) (node (lf 900803497418096664) (lf 882780298318970888) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 55528894341157) (lf 864776897476165660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 100062672289846) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 123152416637018) (lf 1859763) (lf 1859763)) (node (lf 117656804573242) (lf 828755799320117260) (lf 117656804573242) (lf 117656804573242)))) (node (node (node (lf 13221568645) (lf 9329164394) (lf 936833390257373210) (lf 13221568645)) (node (lf 11879702695) (lf 94563100737580) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 8456454202) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 1130496975025029142) (lf 3277083) (lf 3277083))) (node (node (lf 29139004497941) (lf 864774696439644184) (lf 999906881764573252) (lf 29139004497941)) (node (lf 105015642841255) (lf 819754092120686644) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338081) (lf 1035933474525855808) (lf 6510338081) (lf 6510338081)) (node (lf 3440993) (lf 1130514569895690302) (lf 3440993) (lf 3440993))) (node (node (lf 18143888236565) (lf 8412490002516081475612) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 1008905281033994292) (lf 141300197744825) (lf 141300197744825)) (node (lf 1630361895557480490) (lf 136347495645260) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 900805696441352220) (lf 7453277314084833198088) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 15369281669) (lf 1026906483658948636) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 1080963973643976758) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130743) (lf 131949851967578) (lf 16712130743) (lf 16712130743)) (node (lf 105562176700480) (lf 8191029990041315360788) (lf 105562176700480) (lf 105562176700480)))) (node (node (node (lf 1269899) (lf 8855139800492854706200) (lf 114361557975072) (lf 1269899)) (node (lf 132503030849709) (lf 8855301941074556616748) (lf 132503030849709) (lf 132503030849709)) (node (lf 2040023) (lf 136347495776314) (lf 2040023) (lf 2040023)) (node (lf 3309867) (lf 1130517866014703642) (lf 3309867) (lf 3309867))) (node (node (lf 12147990677) (lf 900803496814116888) (lf 8191291221909447508030) (lf 12147990677)) (node (lf 12953526455) (lf 98962086772788) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 1117002666804346952) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 630578716770140168) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 819740897981153308) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 1080995317645164718) (lf 131948912394316) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 963864887317676076) (lf 7305793433487435923464) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 12416508069) (lf 1035913683048022044) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 1035927978309894198) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 1080989262411546724) (lf 2056429) (lf 2056429)) (node (lf 109960223342664) (lf 828759098391920660) (lf 109960223342664) (lf 109960223342664)))) (node (node (node (lf 1695879) (lf 810731499703140376) (lf 828759099599880230) (lf 1695879)) (node (lf 12148170915) (lf 1035922479140929580) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867253129368) (lf 105559156686912) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3473723) (lf 1130507971080994852) (lf 3473723) (lf 3473723))) (node (node (lf 7895918115861830975622) (lf 83569997987864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629402) (lf 864790092957876276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808365639) (lf 109959619231816) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539321) (lf 5682272789415183171592) (lf 3539321) (lf 3539321))) (node (node (lf 3422855203) (lf 963856087936090140) (lf 3422855203) (lf 3422855203)) (node (lf 13490495621) (lf 864791192469504054) (lf 13490495621) (lf 13490495621)) (node (lf 141303419117745) (lf 9150593984532266614870) (lf 141303419117745) (lf 141303419117745)) (node (lf 900819990092513334) (lf 6272568601973985820684) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 1515697) (lf 1035913683316555804) (lf 1515697) (lf 1515697)) (node (lf 14966972615) (lf 1116998268757737530) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 1130485978969063432) (lf 17248821441) (lf 17248821441)) (node (lf 117656804606038) (lf 101165136347158) (lf 117656804606038) (lf 117656804606038)))))) (node (node (node (node (node (lf 548899) (lf 1117010364392734806) (lf 1071939182068498454) (lf 548899)) (node (lf 58827831877675) (lf 85770363551772) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 1008916274136809530) (lf 62127843418185) (lf 62127843418185)) (node (lf 3219847) (lf 1130496974085505032) (lf 3219847) (lf 3219847))) (node (node (lf 106505) (lf 8412526029114077249560) (lf 999900283486847014) (lf 106505)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 1080969471202000960) (lf 6107521051) (lf 6107521051)) (node (lf 3408193) (lf 1130507971215212582) (lf 3408193) (lf 3408193))) (node (node (lf 18143619768341) (lf 8486511163792654336024) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 8412616116499787612212) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219142) (lf 9150593976835685220424) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 85769020981276) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8412616117599299239990) (lf 56630687883331) (lf 56630687883331)) (node (lf 811059) (lf 1035945569153761366) (lf 811059) (lf 811059)) (node (lf 1008906381149601846) (lf 7010456379322219577356) (lf 1008906381149601846) (lf 1008906381149601846)))) (node (node (node (lf 7158066364012550996100) (lf 1080989264223535204) (lf 7231979443291280621590) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 7379517379178834346028) (lf 97318390243469) (lf 97318390243469)) (node (lf 12470404365078690807826) (lf 117653784674362) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293461) (lf 1130512367516958732) (lf 3293461) (lf 3293461))) (node (node (lf 5570256915) (lf 900803493190123544) (lf 7305793455477668479024) (lf 5570256915)) (node (lf 846776247694688404) (lf 8855464070661142249516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1576312652513886294) (lf 105561572720704) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3342667) (lf 1130514568956166192) (lf 3342667) (lf 3342667))) (node (node (lf 50031738724379) (lf 83571340296216) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144030826654) (lf 9150548929844295155764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16712081637) (lf 1026938369496236108) (lf 16712081637) (lf 16712081637)) (node (lf 1008889888475185176) (lf 6493992579054663139336) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 10773348927599370608644) (lf 900805693421453340) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1477224663142154308) (lf 8265105215404137693238) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121147495) (lf 1080989262411497562) (lf 8121147495) (lf 8121147495)) (node (lf 125353654517818) (lf 882806691430170636) (lf 125353654517818) (lf 125353654517818)))) (node (node (node (lf 13221666949) (lf 6346382606463792283672) (lf 101166210138144) (lf 13221666949)) (node (lf 16040452267) (lf 1080958476085575724) (lf 16040452267) (lf 16040452267)) (node (lf 12618104419007622332438) (lf 123153758814266) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260709) (lf 1130525562327777302) (lf 3260709) (lf 3260709))) (node (node (lf 99516071190675) (lf 9150449835259330035736) (lf 1071965575314260038) (lf 99516071190675)) (node (lf 135802505322647) (lf 8264961099116549947444) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821457) (lf 105561572851776) (lf 17248821457) (lf 17248821457)) (node (lf 3424613) (lf 1130525565549002822) (lf 3424613) (lf 3424613))) (node (node (lf 1946378253) (lf 6715425576528734748700) (lf 1946378253) (lf 1946378253)) (node (lf 9445602264933595545776) (lf 1035926878798266420) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1957999) (lf 1080987063388209228) (lf 1957999) (lf 1957999)) (node (lf 85771235835932) (lf 882806691161735176) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 8412526040113556504708) (lf 85770363306012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646729) (lf 1008906379203444790) (lf 1646729) (lf 1646729)) (node (lf 2039929) (lf 1026943868799320160) (lf 2039929) (lf 2039929)) (node (lf 105562176995392) (lf 7231817312605183361044) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 42334217805837) (lf 7379472332187444281368) (lf 999906875724562464) (lf 42334217805837)) (node (lf 132504104607917) (lf 900814489514475564) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868617) (lf 900825483691229248) (lf 16711868617) (lf 16711868617)) (node (lf 3424565) (lf 138000118136864) (lf 3424565) (lf 3424565))) (node (node (lf 47830433718291) (lf 83569997873176) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526453) (lf 1116991671687921716) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542276) (lf 8486466154184659615816) (lf 195719848542276) (lf 195719848542276)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 819740900128636956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15235342531) (lf 100064014319670) (lf 15235342531) (lf 15235342531)) (node (lf 202317723713584) (lf 136347898544204) (lf 202317723713584) (lf 202317723713584)) (node (lf 1116987274648551468) (lf 8191246156226359771144) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1450151) (lf 8412724189696705167388) (lf 1450151) (lf 1450151)) (node (lf 5436448837) (lf 1080963974583681078) (lf 5436448837) (lf 5436448837)) (node (lf 140754267504828) (lf 1080990361923174502) (lf 140754267504828) (lf 140754267504828)) (node (lf 109960223506504) (lf 936849887495585812) (lf 109960223506504) (lf 109960223506504))))) (node (node (node (node (lf 1204357) (lf 126452897726554) (lf 828753600967917590) (lf 1204357)) (node (lf 783720904639398026) (lf 6715425585324827770924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223433) (lf 1080973869248479290) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 1130511267736879112) (lf 3293443) (lf 3293443))) (node (node (lf 270345) (lf 810731504266543128) (lf 891813892698193962) (lf 270345)) (node (lf 1387137825643986964) (lf 963864886713696300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794715) (lf 8412679173491640680512) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 1130534359494672422) (lf 3547567) (lf 3547567))) (node (node (lf 1261025489527685140) (lf 1008889887871205400) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564735) (lf 963869282075770932) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 1026930674659786824) (lf 15504007367) (lf 15504007367)) (node (lf 3539327) (lf 7674521149379438624776) (lf 3539327) (lf 3539327))) (node (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 1468229559387742274) (lf 9150485880549023481910) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2023651) (lf 1117010363385987158) (lf 2023651) (lf 2023651)) (node (lf 1080963975187660854) (lf 765688905285763084) (lf 1080963975187660854) (lf 1080963975187660854)))) (node (node (node (lf 4630585349) (lf 1080990363466727526) (lf 7674737329858134196246) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 8412535047308448284716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 117656200593466) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 1130534357749841932) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1026904284635545624) (lf 891817192172601406) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9150620983040286703660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926440472734) (lf 9150593972437638709312) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424599) (lf 138001461477438) (lf 3424599) (lf 3424599))) (node (node (lf 1270064576834273307) (lf 6715389547731715719196) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 175926223028272) (lf 98963160776756) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040049) (lf 1117010363385823308) (lf 2040049) (lf 2040049)) (node (lf 83571944275992) (lf 7674593206973476683784) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 99517413499043) (lf 900805694495195164) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614661) (lf 8855401025763917086774) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800663) (lf 1080990361923141722) (lf 8523800663) (lf 8523800663)) (node (lf 136348502523962) (lf 7231979437793722482700) (lf 136348502523962) (lf 136348502523962)))) (node (node (node (lf 1368199) (lf 702645109854011416) (lf 882802288551657504) (lf 1368199)) (node (lf 1450033) (lf 864785691555921964) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 1117018059967332410) (lf 16577716439) (lf 16577716439)) (node (lf 3227943) (lf 1130494776270176282) (lf 3227943) (lf 3227943))) (node (node (lf 86321931657349) (lf 900803494398197784) (lf 1071971072872398928) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 8855256909476329340980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 963880277192048712) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 1130534361910591562) (lf 3359079) (lf 3359079))) (node (node (lf 103914386137229) (lf 7896017197248293535772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 1080962875072053300) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 69826438324327) (lf 1080989262411497548) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235967004) (lf 999900281473581064) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 161635054706722) (lf 8486466129995403804700) (lf 161635054706722) (lf 161635054706722)) (node (lf 58829979607107) (lf 8486529194683838267446) (lf 58829979607107) (lf 58829979607107)) (node (lf 3080313) (lf 1080987063388291168) (lf 3080313) (lf 3080313)) (node (lf 963880280480464968) (lf 101165002129428) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 94567463469188) (lf 8264916047727113371672) (lf 828755800930730020) (lf 94567463469188)) (node (lf 3691421747) (lf 900814490588217388) (lf 3691421747) (lf 3691421747)) (node (lf 1843353) (lf 8412616123096857378880) (lf 1843353) (lf 1843353)) (node (lf 3408183) (lf 138001997414432) (lf 3408183) (lf 3408183))) (node (node (lf 1252047979033059346) (lf 963853889181499416) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 16711622837) (lf 7896071253637961613364) (lf 16711622837) (lf 16711622837)) (node (lf 195719848296484) (lf 963880279876485192) (lf 195719848296484) (lf 195719848296484)) (node (lf 3252619) (lf 6493920521460625080328) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 819740901202378780) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530236715075) (lf 864791190053584950) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175194289) (lf 117654858448982) (lf 16175194289) (lf 16175194289)) (node (lf 963869285364187188) (lf 666609712812425228) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 12416589989) (lf 9150593952646429409308) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 963875879145439290) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563509310) (lf 1117019159881777254) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 123154631229516) (lf 8191237155624174780436) (lf 123154631229516) (lf 123154631229516))))) (node (node (node (node (lf 1335431) (lf 136348502523994) (lf 7453250300183650320406) (lf 1335431)) (node (lf 1417261) (lf 810742496027377708) (lf 1417261) (lf 1417261)) (node (lf 131955422773448) (lf 6040420410) (lf 131955422773448) (lf 131955422773448)) (node (lf 3482023) (lf 1130525561388253192) (lf 3482023) (lf 3482023))) (node (node (lf 663585) (lf 819738700165857304) (lf 7231979454286396899370) (lf 663585)) (node (lf 103915996995733) (lf 1080958476085837868) (lf 103915996995733) (lf 103915996995733)) (node (lf 794653) (lf 9150548936441364922432) (lf 794653) (lf 794653)) (node (lf 3260743) (lf 1130512369530224682) (lf 3260743) (lf 3260743))) (node (node (lf 84122774184073) (lf 9150611964845915668504) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 1035926877187440692) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577781959) (lf 1080973869248757832) (lf 16577781959) (lf 16577781959)) (node (lf 819738704125280280) (lf 747672307484590088) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1008906378532192310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056403) (lf 1117010363788755030) (lf 2056403) (lf 2056403)) (node (lf 109960223064122) (lf 891789696731185164) (lf 109960223064122) (lf 109960223064122)))) (node (node (node (lf 9463472261) (lf 136348502524010) (lf 855768595756744730) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 819749698637578284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14094467220) (lf 7114276922) (lf 14094467220) (lf 14094467220)) (node (lf 3162395) (lf 1130534358286712852) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 1116976278525132824) (lf 891820490707484740) (lf 14161240211)) (node (lf 105015777091735) (lf 9150666019036560490540) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609909481630) (lf 8855464081656258527296) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162463) (lf 138003608961118) (lf 3162463) (lf 3162463))) (node (node (lf 85772310036618) (lf 7895981168451274506268) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691421881) (lf 8412724202890844700724) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030076604459) (lf 126450683035724) (lf 61030076604459) (lf 61030076604459)) (node (lf 819740903148535836) (lf 828759097586614280) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 15369347237) (lf 963856087936237596) (lf 15369347237) (lf 15369347237)) (node (lf 14027399367) (lf 1026920777310224438) (lf 14027399367) (lf 14027399367)) (node (lf 7986667575) (lf 136347495776346) (lf 7986667575) (lf 7986667575)) (node (lf 900825487650652224) (lf 828744804740546580) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 4899151881) (lf 8412417942723020161048) (lf 107764488110112) (lf 4899151881)) (node (lf 7583834161) (lf 8412580083304722071596) (lf 7583834161) (lf 7583834161)) (node (lf 9076798001593970114710) (lf 1117019159478976570) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195179) (lf 1130507970409906202) (lf 3195179) (lf 3195179))) (node (node (lf 12147957909) (lf 900803495471939608) (lf 8191237178713918963774) (lf 12147957909)) (node (lf 106115288719541) (lf 900818886352912436) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504023779) (lf 1035937872303718472) (lf 15504023779) (lf 15504023779)) (node (lf 3441003) (lf 5460866824533992112136) (lf 3441003) (lf 3441003))) (node (node (lf 846763051944411276) (lf 8486313007608072929308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570601027) (lf 963870381587251254) (lf 5570601027) (lf 5570601027)) (node (lf 131957436235950) (lf 1080990361923141708) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116978478823964700) (lf 7674701293364533772296) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 15503646887) (lf 963856090620674076) (lf 15503646887) (lf 15503646887)) (node (lf 13826089098) (lf 1035927976967716918) (lf 13826089098) (lf 13826089098)) (node (lf 2105593) (lf 1117015861346893920) (lf 2105593) (lf 2105593)) (node (lf 1008916277022687304) (lf 936830091722489876) (lf 1008916277022687304) (lf 1008916277022687304)))) (node (node (node (lf 1695883) (lf 8855211858086892765208) (lf 7231979450987862016036) (lf 1695883)) (node (lf 3959873587) (lf 94564040409132) (lf 3959873587) (lf 3959873587)) (node (lf 16711950537) (lf 9150485886046581620800) (lf 16711950537) (lf 16711950537)) (node (lf 3359035) (lf 138004682096672) (lf 3359035) (lf 3359035))) (node (node (lf 118209782145171) (lf 9150548914451132366872) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 8486367063997741006900) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369543845) (lf 109958277054536) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 7674512142180183867400) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 864776894657544220) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 864791191127326774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132507057660081) (lf 8412724221582542372950) (lf 132507057660081) (lf 132507057660081)) (node (lf 98965107228724) (lf 7305577262904345001996) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 1515685) (lf 8855464061865049227292) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 1035933474257109050) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 1117024657439916144) (lf 17249018049) (lf 17249018049)) (node (lf 136348502523980) (lf 738672804677025814) (lf 136348502523980) (lf 136348502523980))))) (node (node (node (node (lf 1597579) (lf 1035951068658057312) (lf 891813891356016662) (lf 1597579)) (node (lf 26941055082509) (lf 8486313016404165951532) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7114162234) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 1130494775330652172) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 8855256894083166552088) (lf 882806693846089776) (lf 1812111379)) (node (lf 103915996881045) (lf 1008900881645305900) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690034775) (lf 1035933474257322048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 1130534359763107882) (lf 3490121) (lf 3490121))) (node (node (lf 10268876937) (lf 9150620972045170425880) (lf 10268876937) (lf 10268876937)) (node (lf 864796144030826654) (lf 963869282344288308) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 1080973870188331080) (lf 1892581) (lf 1892581)) (node (lf 83571944030232) (lf 891787497707929608) (lf 83571944030232) (lf 83571944030232))) (node (node (lf 55528357404677) (lf 8855301932278463594524) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 1080963973643862070) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 1080987063388209242) (lf 1728691) (lf 1728691)) (node (lf 9060433978) (lf 7231889365801174908940) (lf 9060433978) (lf 9060433978)))) (node (node (node (lf 10000375941) (lf 1117024658043895920) (lf 828753601236353050) (lf 10000375941)) (node (lf 12819243183) (lf 963864884029112364) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1026943867054456890) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 138001058545686) (lf 3293467) (lf 3293467))) (node (node (lf 29138736029701) (lf 7896071238244798824472) (lf 1071964475802632260) (lf 29138736029701)) (node (lf 105015642841239) (lf 7084369478396991160372) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332689952801) (lf 9150620994035402981440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490145) (lf 1130517868430622782) (lf 3490145) (lf 3490145))) (node (node (lf 18143888236557) (lf 8486276978811053899804) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 8486529193584326639668) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177957) (lf 8456454220) (lf 16175177957) (lf 16175177957)) (node (lf 900805696709787676) (lf 7674638242969750470664) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 99517413499013) (lf 1035913683047907356) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646789) (lf 1116992771199811638) (lf 1646789) (lf 1646789)) (node (lf 16577781975) (lf 136347898544218) (lf 16577781975) (lf 16577781975)) (node (lf 1008911878707740736) (lf 8781325800401094754324) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 1400971) (lf 9150287705672744402968) (lf 122058139484192) (lf 1400971)) (node (lf 12953460911) (lf 9150449846254446313516) (lf 12953460911) (lf 12953460911)) (node (lf 1761433) (lf 8456585274) (lf 1761433) (lf 1761433)) (node (lf 3391789) (lf 1130525562596212762) (lf 3391789) (lf 3391789))) (node (node (lf 12147925125) (lf 83568924131352) (lf 8781587032269226901566) (lf 12147925125)) (node (lf 106115288719513) (lf 1008905279020417076) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007331) (lf 109959619117128) (lf 15504007331) (lf 15504007331)) (node (lf 3375473) (lf 6493884492663606050824) (lf 3375473) (lf 3375473))) (node (node (lf 14966579355) (lf 7084369465202851627036) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 131407076245678) (lf 136347495776332) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008900883591462956) (lf 7674728314962298044424) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 11208532105) (lf 85769021243420) (lf 11208532105) (lf 11208532105)) (node (lf 5436448843) (lf 1080963973644107830) (lf 5436448843) (lf 5436448843)) (node (lf 2056381) (lf 1117018059967381604) (lf 2056381) (lf 2056381)) (node (lf 109960491778120) (lf 7231916391796985692180) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 1433759) (lf 7379508360984463310872) (lf 882806693175001126) (lf 1433759)) (node (lf 12148170899) (lf 94565114150956) (lf 12148170899) (lf 12148170899)) (node (lf 6376087635) (lf 1008911876090331200) (lf 6376087635) (lf 6376087635)) (node (lf 3522875) (lf 1130514568150859812) (lf 3522875) (lf 3522875))) (node (node (lf 7896026202252887867526) (lf 1080947480969560088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 900818886621462580) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029808365607) (lf 8412724213885960978504) (lf 61029808365607) (lf 61029808365607)) (node (lf 3187075) (lf 675614713043927048) (lf 3187075) (lf 3187075))) (node (node (lf 2886000675) (lf 85767947239452) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 900819986133090358) (lf 15369543813) (lf 15369543813)) (node (lf 9445818464107209818288) (lf 8486529212276024311894) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 100064618446902) (lf 6493929530858903093260) (lf 100064618446902) (lf 100064618446902))) (node (node (lf 1450121) (lf 8855473069064303984668) (lf 1450121) (lf 1450121)) (node (lf 16040714439) (lf 105561572507706) (lf 16040714439) (lf 16040714439)) (node (lf 1157561459784024256) (lf 1130488177992351752) (lf 1157561459784024256) (lf 1157561459784024256)) (node (lf 1008923973335646294) (lf 882787994900365334) (lf 1008923973335646294) (lf 1008923973335646294)))))) (node (node (node (node (node (lf 1161964990027153412) (lf 117656804900950) (lf 6272631657866327261206) (lf 1161964990027153412)) (node (lf 1342104577746755618) (lf 9150666010240467468316) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 5436448841) (lf 1026930672914726970) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 1130500272620437512) (lf 3227907) (lf 3227907))) (node (node (lf 270349) (lf 8486313005409049673752) (lf 8781505954281794551846) (lf 270349)) (node (lf 29140480991253) (lf 8486466138791496826924) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 1116998268757835840) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440961) (lf 1130514568285077542) (lf 3440961) (lf 3440961))) (node (node (lf 13745439023113) (lf 1008889886529028120) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 8486403092794760036404) (lf 12685058221) (lf 12685058221)) (node (lf 13208400242012121219110) (lf 1008916276150272072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408255) (lf 7010438362724686807048) (lf 3408255) (lf 3408255))) (node (node (lf 15235063971) (lf 1080949679992553500) (lf 15235063971) (lf 15235063971)) (node (lf 1468220762355195970) (lf 8486403093894271664182) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 679987) (lf 8855473100950141190230) (lf 679987) (lf 679987)) (node (lf 1008906381418037302) (lf 7231817308207136849932) (lf 1008906381418037302) (lf 1008906381418037302)))) (node (node (node (lf 1089541) (lf 1117018061242564708) (lf 7305766419586253045782) (lf 1089541)) (node (lf 103915728511117) (lf 819749695282135084) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761491) (lf 1026938369496236090) (lf 1761491) (lf 1761491)) (node (lf 3162391) (lf 1130514566540247052) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 83567984459800) (lf 7674728336952530599984) (lf 10134659219)) (node (lf 846777897163456660) (lf 1026915281496997932) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1576329145255452762) (lf 8412724209487914467392) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3391821) (lf 1130517867491098672) (lf 3391821) (lf 3391821))) (node (node (lf 50031738707987) (lf 9150666008041444212760) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015575691422) (lf 963869284760207412) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974501) (lf 1035945568885194828) (lf 1974501) (lf 1974501)) (node (lf 1008889888743620632) (lf 7231862342004387381256) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 11611185315) (lf 8265042150715703230492) (lf 11611185315) (lf 11611185315)) (node (lf 1477220814650114056) (lf 8412679167994082541622) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8121147479) (lf 1117018059967332442) (lf 8121147479) (lf 8121147479)) (node (lf 126452897726522) (lf 909828289194442764) (lf 126452897726522) (lf 126452897726522)))) (node (node (node (lf 13221798021) (lf 6641530511643681980440) (lf 936839987327189024) (lf 13221798021)) (node (lf 12819226791) (lf 1116987273641410604) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248573974) (lf 1035953265466703930) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3309861) (lf 1130534358420930582) (lf 3309861) (lf 3309861))) (node (node (lf 99516339626131) (lf 864774699795087384) (lf 936859785516154954) (lf 99516339626131)) (node (lf 135801968320663) (lf 8412535051706494795828) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589668560) (lf 9150666030031676768320) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457381) (lf 1130534361642156102) (lf 3457381) (lf 3457381))) (node (node (lf 18143888187405) (lf 810733698726395932) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151800) (lf 1080962874132480052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856929895) (lf 1117015860944044108) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008892087498440732) (lf 891813890416492552) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 1368103) (lf 963856088204754972) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 25233924214) (lf 8855473106447699329120) (lf 25233924214) (lf 25233924214)) (node (lf 105562445430848) (lf 7305604288900155785236) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 95118293049477) (lf 774702703892070424) (lf 936857579513495584) (lf 95118293049477)) (node (lf 16174817457) (lf 8265042159511796252716) (lf 16174817457) (lf 16174817457)) (node (lf 14430052505) (lf 7896107289032050409536) (lf 14430052505) (lf 14430052505)) (node (lf 3473717) (lf 138000520839200) (lf 3473717) (lf 3473717))) (node (node (lf 47832447000599) (lf 1080947480969445400) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 98964502691892) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848542244) (lf 963880278534307912) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539313) (lf 5682263782215928414216) (lf 3539313) (lf 3539313))) (node (node (lf 2214830105) (lf 8264961085922410414108) (lf 2214830105) (lf 2214830105)) (node (lf 15235375299) (lf 7379562420672666271798) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792661942320) (lf 1008923970718351446) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1116987274916986924) (lf 8191291192222633558024) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 12416508041) (lf 8486511165991677591580) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 1116992771602710582) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438225983) (lf 1117019159479009382) (lf 69826438225983) (lf 69826438225983)) (node (lf 117656804573260) (lf 999900282278887444) (lf 117656804573260) (lf 117656804573260))))) (node (node (node (node (lf 1335429) (lf 9060565082) (lf 8191102048734865047574) (lf 1335429)) (node (lf 95669055742090) (lf 810742494819418156) (lf 95669055742090) (lf 95669055742090)) (node (lf 7584096337) (lf 1117002666804314170) (lf 7584096337) (lf 7584096337)) (node (lf 3318163) (lf 1130512367248523272) (lf 3318163) (lf 3318163))) (node (node (lf 401417) (lf 819738698957897752) (lf 936849888971980842) (lf 401417)) (node (lf 169328347742228) (lf 1008900880974168108) (lf 169328347742228) (lf 169328347742228)) (node (lf 745549) (lf 8486466149786613104704) (lf 745549) (lf 745549)) (node (lf 3178821) (lf 1130500274902138922) (lf 3178821) (lf 3178821))) (node (node (lf 1261021641035644936) (lf 8486529178191163850776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356244535) (lf 98962086920244) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577847527) (lf 1035937872572366920) (lf 16577847527) (lf 16577847527)) (node (lf 702645113813434392) (lf 8191029983444245594120) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 12013887651) (lf 864776895462899740) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 900819989488533558) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023635) (lf 117656200757334) (lf 2023635) (lf 2023635)) (node (lf 1116992772206690358) (lf 101164465258508) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 2483200005) (lf 1117019160485757030) (lf 8191246163922941165590) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 819749697295401004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728709) (lf 123151745499194) (lf 1728709) (lf 1728709)) (node (lf 3293463) (lf 137998641659924) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 1035911484024504344) (lf 936853188446388286) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1035922480751755308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269340830) (lf 1008911878103760960) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490135) (lf 138001998348358) (lf 3490135) (lf 3490135))) (node (node (lf 1270064576834265106) (lf 774704901707366428) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 175926223028256) (lf 1080962874132348980) (lf 175926223028256) (lf 175926223028256)) (node (lf 1974473) (lf 117656200593484) (lf 1974473) (lf 1974473)) (node (lf 1080947482513244184) (lf 8191102041038283653128) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 125906229436579) (lf 8855337961075482624028) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 9150548930943806783542) (lf 13490512069) (lf 13490512069)) (node (lf 8523800631) (lf 1117019159478976602) (lf 8523800631) (lf 8523800631)) (node (lf 136348770959418) (lf 7453367388276404027404) (lf 136348770959418) (lf 136348770959418)))) (node (node (node (lf 1630343) (lf 7895909108658213191704) (lf 891809487940616224) (lf 1630343)) (node (lf 4362477613) (lf 7896071249239915102252) (lf 4362477613) (lf 4362477613)) (node (lf 14967038103) (lf 125352782102586) (lf 14967038103) (lf 14967038103)) (node (lf 3260711) (lf 1130496975293464602) (lf 3260711) (lf 3260711))) (node (node (lf 99516339658901) (lf 8265042148516679974936) (lf 1071978769453793374) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 9150404814656219037748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806339) (lf 109957203198024) (lf 6778806339) (lf 6778806339)) (node (lf 3424615) (lf 1130525566220091472) (lf 3424615) (lf 3424615))) (node (node (lf 86321998758028) (lf 810733700873879580) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 1116991672091082804) (lf 1597507) (lf 1597507)) (node (lf 1648379043718709350) (lf 1117018059967332428) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 1080949681536499740) (lf 1071957875511640072) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 1324114369164140578) (lf 963856089278496796) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1486237360156401730) (lf 1026920777712959542) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 17249018103) (lf 1117015860944126048) (lf 17249018103) (lf 17249018103)) (node (lf 109960223211592) (lf 855765297221861396) (lf 109960223211592) (lf 109960223211592)))) (node (node (node (lf 94568470126730) (lf 8412490000317058220056) (lf 936849888569327652) (lf 94568470126730)) (node (lf 3959857203) (lf 9150485875051465343020) (lf 3959857203) (lf 3959857203)) (node (lf 2040009) (lf 8486403099391829803072) (lf 2040009) (lf 2040009)) (node (lf 3424567) (lf 138002265882656) (lf 3424567) (lf 3424567))) (node (node (lf 100615582834835) (lf 8265105198911463276568) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 864790090541957172) (lf 12953526425) (lf 12953526425)) (node (lf 15369789637) (lf 1008916274136957000) (lf 15369789637) (lf 15369789637)) (node (lf 3375481) (lf 828743704423596040) (lf 3375481) (lf 3375481))) (node (node (lf 4362346521) (lf 8855256896282189807644) (lf 4362346521) (lf 4362346521)) (node (lf 55530505150531) (lf 8265006136212335362102) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507191877809) (lf 1080981565830021206) (lf 132507191877809) (lf 132507191877809)) (node (lf 1008905281637974068) (lf 6272559594774731063308) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 11879620745) (lf 1008892086894460956) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 105559156588602) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884026638398) (lf 1117024657037197418) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 125353654517836) (lf 7674737328758622568468) (lf 125353654517836) (lf 125353654517836))))) (node (node (node (node (lf 1597575) (lf 136348770959450) (lf 7305703369191469744150) (lf 1597575)) (node (lf 26941055131685) (lf 7896017206044386557996) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430990) (lf 123151745384506) (lf 131956429430990) (lf 131956429430990)) (node (lf 3514795) (lf 1130534357481406472) (lf 3514795) (lf 3514795))) (node (node (lf 663601) (lf 8412535036313332006936) (lf 7453340383171314171946) (lf 663601)) (node (lf 99517816152213) (lf 1116987273641672748) (lf 99517816152213) (lf 99517816152213)) (node (lf 630813) (lf 963875881829974080) (lf 630813) (lf 630813)) (node (lf 3293511) (lf 1130514568553513002) (lf 3293511) (lf 3293511))) (node (node (lf 10268893333) (lf 1026904286380720152) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964701238) (lf 98963160662068) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15503777959) (lf 1117002666804592712) (lf 15503777959) (lf 15503777959)) (node (lf 83571943882776) (lf 792708304429383688) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 55528357404707) (lf 8412580074508629049372) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486466157489772093574) (lf 1026920777310109750) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056371) (lf 1026943867054456922) (lf 2056371) (lf 2056371)) (node (lf 109960491499578) (lf 936825693675978764) (lf 109960491499578) (lf 109960491499578)))) (node (node (node (lf 10000343173) (lf 136348770959466) (lf 882790193923620890) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 864785690750566444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 131948912263226) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 1130488178931875862) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 83571339903000) (lf 909834889216999492) (lf 1220629)) (node (lf 135802505339063) (lf 1080958477025542188) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843297) (lf 9150611986836148224064) (lf 1843297) (lf 1843297)) (node (lf 3211615) (lf 138004682702958) (lf 3211615) (lf 3211615))) (node (node (lf 86871821664394) (lf 774704903854850076) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421873) (lf 8486511179185817124916) (lf 106115691421873) (lf 106115691421873)) (node (lf 1630363545429098570) (lf 7114276940) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 819740903416971292) (lf 7231916385199915925512) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 12148056197) (lf 85767947386908) (lf 12148056197) (lf 12148056197)) (node (lf 1646791) (lf 1035927976699183158) (lf 1646791) (lf 1646791)) (node (lf 16712130791) (lf 8456585306) (lf 16712130791) (lf 16712130791)) (node (lf 105562445021248) (lf 7305586274501646270484) (lf 105562445021248) (lf 105562445021248)))) (node (node (node (lf 900803497552822404) (lf 8486204919017992585240) (lf 108863999754272) (lf 900803497552822404)) (node (lf 1369155863667154988) (lf 8486367059599694495788) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1843415) (lf 126452293746746) (lf 1843415) (lf 1843415)) (node (lf 3244331) (lf 1130512368456482842) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626117) (lf 8855337958876459368472) (lf 7674737351848366751806) (lf 99516339626117)) (node (lf 12416639157) (lf 98961147248692) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 109958276939848) (lf 15369789635) (lf 15369789635)) (node (lf 3457387) (lf 5534653800828964536328) (lf 3457387) (lf 3457387))) (node (node (lf 103364630315148) (lf 8855247889082935050268) (lf 103364630315148) (lf 103364630315148)) (node (lf 5033746499) (lf 100061598400566) (lf 5033746499) (lf 5033746499)) (node (lf 1080995317645164718) (lf 1117019159478976588) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 900814492802809900) (lf 8191210127429340741640) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 8486322024707295297670) (lf 1008892084881145884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624688778) (lf 8855473083357955145782) (lf 13624688778) (lf 13624688778)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 1026930675263766600) (lf 999880487445200916) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 1302663) (lf 9150359763266782461976) (lf 8781505953182282924068) (lf 1302663)) (node (lf 3959840787) (lf 1008900880974053420) (lf 3959840787) (lf 3959840787)) (node (lf 16711950489) (lf 900825487046672448) (lf 16711950489) (lf 16711950489)) (node (lf 3391803) (lf 1130496975964553252) (lf 3391803) (lf 3391803))) (node (node (lf 118209782210711) (lf 963853891597418520) (lf 118209782210711) (lf 118209782210711)) (node (lf 32439015923739) (lf 864790091615698996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062975421309026468) (lf 1080973869248626760) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473785) (lf 8191020976244990836744) (lf 3473785) (lf 3473785))) (node (node (lf 2617548835) (lf 900805692213379100) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 8855301946572114755638) (lf 13490495683) (lf 13490495683)) (node (lf 17248952529) (lf 8486511197877514797142) (lf 17248952529) (lf 17248952529)) (node (lf 100064886734902) (lf 675616912067182604) (lf 100064886734902) (lf 100064886734902))) (node (node (lf 1351817) (lf 9150611967044938924060) (lf 1351817) (lf 1351817)) (node (lf 14966972619) (lf 105560230330426) (lf 14966972619) (lf 14966972619)) (node (lf 17248952545) (lf 1130480481410842632) (lf 17248952545) (lf 17248952545)) (node (lf 136348770959436) (lf 747680004065984534) (lf 136348770959436) (lf 136348770959436))))) (node (node (node (node (lf 1335443) (lf 1080987064931844192) (lf 936849887629803542) (lf 1335443)) (node (lf 1351106279510458380) (lf 810742499382820908) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 131948912148538) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 1130496974353940492) (lf 3195157) (lf 3195157))) (node (node (lf 3422724115) (lf 9150404799263056248856) (lf 909828291610361904) (lf 3422724115)) (node (lf 846777897163571364) (lf 8855446056262632734764) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825498701915) (lf 105560230543424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 138001058758704) (lf 3162443) (lf 3162443))) (node (node (lf 12416393365) (lf 1035911485635477528) (lf 12416393365) (lf 12416393365)) (node (lf 105565935550638) (lf 8265105214304626065460) (lf 105565935550638) (lf 105565935550638)) (node (lf 1974503) (lf 1117002667207360584) (lf 1974503) (lf 1974503)) (node (lf 963853892201398296) (lf 909801896485847048) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 55528894275589) (lf 864776898818342940) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1116992771199696950) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126035161941164210) (lf 1117015860944044122) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 9328869434) (lf 7453250294686092181516) (lf 9328869434) (lf 9328869434)))) (node (node (node (lf 11074117765) (lf 1117024658312331376) (lf 891813891624452122) (lf 11074117765)) (node (lf 16040468655) (lf 94564040261676) (lf 16040468655) (lf 16040468655)) (node (lf 65426780905495) (lf 123152416636986) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326235) (lf 1130507970141470742) (lf 3326235) (lf 3326235))) (node (node (lf 83417800140907063963435012) (lf 8412580072309605793816) (lf 909835988728627270) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 7379517383576880857140) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223393) (lf 1035933475868033088) (lf 6510223393) (lf 6510223393)) (node (lf 3514795) (lf 1130525565012131902) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 8855211860285916020764) (lf 2214830107) (lf 2214830107)) (node (lf 106115557171377) (lf 1026919679543509044) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175177901) (lf 1026943867054456908) (lf 16175177901) (lf 16175177901)) (node (lf 85770967285788) (lf 8191147077034557440008) (lf 85770967285788) (lf 85770967285788))) (node (node (lf 125906229502117) (lf 85769021128732) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 100064014581814) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 8486529217773582450784) (lf 16577781943) (lf 16577781943)) (node (lf 1035933476472012864) (lf 6272586620770541846548) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 1663115) (lf 702645113209454616) (lf 130854232637472) (lf 1663115)) (node (lf 16174686383) (lf 864785694911365164) (lf 16174686383) (lf 16174686383)) (node (lf 15101255881) (lf 1117024657037197370) (lf 15101255881) (lf 15101255881)) (node (lf 3178801) (lf 1130534358689366042) (lf 3178801) (lf 3178801))) (node (node (lf 6641530511650192507012) (lf 1008889885857775640) (lf 7674737355146901635140) (lf 6641530511650192507012)) (node (lf 136902151184567) (lf 1026919677798334516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1035953273856082082) (lf 963880277460566088) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408241) (lf 828739306377019400) (lf 3408241) (lf 3408241))) (node (node (lf 12819095703) (lf 7379517370382741323804) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 1974385) (lf 8456585292) (lf 1974385) (lf 1974385)) (node (lf 1035922481355735084) (lf 8191237149027105013768) (lf 1035922481355735084) (lf 1035922481355735084))) (node (node (lf 1368229) (lf 1080949679992815644) (lf 1368229) (lf 1368229)) (node (lf 44535388921869) (lf 1116992771199942710) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105581) (lf 125352782151780) (lf 2105581) (lf 2105581)) (node (lf 1080973870792310856) (lf 7674638249566820237332) (lf 1080973870792310856) (lf 1080973870792310856)))) (node (node (node (lf 1695903) (lf 810731500911099928) (lf 891813892429758502) (lf 1695903)) (node (lf 12282388643) (lf 1116987273641558060) (lf 12282388643) (lf 12282388643)) (node (lf 6376087627) (lf 1026926274868248640) (lf 6376087627) (lf 6376087627)) (node (lf 3277119) (lf 1130496976098770982) (lf 3277119) (lf 3277119))) (node (node (lf 7896026205551489900678) (lf 1116976278525394968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414162721943142426) (lf 7896107282434980642868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 56631493189671) (lf 8486511190180933402696) (lf 56631493189671) (lf 56631493189671)) (node (lf 3219847) (lf 6051207670890045292552) (lf 3219847) (lf 3219847))) (node (node (lf 3422871587) (lf 1008892084880883740) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 7896107283534492270646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 1026938369899003990) (lf 974947) (lf 974947)) (node (lf 100064886882358) (lf 828744804203675660) (lf 100064886882358) (lf 100064886882358))) (node (node (lf 1515657) (lf 9150620974244193681436) (lf 1515657) (lf 1515657)) (node (lf 16040845519) (lf 109956263641146) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 137997836353544) (lf 3162371) (lf 3162371)) (node (lf 1026938372113596502) (lf 891795194289324054) (lf 1026938372113596502) (lf 1026938372113596502)))))))
set_option maxRecDepth 524288 in
private def p30281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa418f832904ae152c5598db718ba08bc0da848b05ee06546ef84e70b1245e436046118a9e45c428184fd237214d41c685dd0bb617642448db70a9636cc2be85270a5e10046d18cf5011e1844549822f0c1207d47044611842e139c36186110d320ea28dccde50719467601f80688a9f0e348c6854f044637960498e6484470174121820f044618260af85dd0bb617640fb81ff045e090c8b0454f82be3794229916522e20e348c6854f1cfa14d43078e4d0c123a2a307c17d0c1e465e104864b22ff1bfc32a4609a2e246341c68de502be153c73e8535040617742ed8489152608bc0fa81f7232d153e129845322ca39f429a854f0db21824326917f0c1e3a2a8bfd19d0a3e45fc6d5519d9b6645fe30784891c99114e1fd84529cfb447c8dd4de582be45948b8838d231a176c2ec85930b1614648bf91b900b2467410a821704a637942be91a1237e14d48de8e7ca37f36ac2a786d90c1219343078e4d090a3a1a8dec03f00d937968d78de4a33b46e48bf918d02be45948b8838d233a39340be860f0c96181432a82090a6a39648d080971cb546762ee85db22fe080c8ce822f071a46f40fb9194a37b17742ed917f0406467411791b9231a162c2c9851922e20e348d091bd03ee023c70851bd8a6a12146d5519da37245fc8c6858b0b2614641c691710bb61764554919d0a6a15f48d091bb812639ba8dcc38d236b02240498e1aa347017c1ea519d95522abc2a4919ca2ff46341c691a3044645fa8c0c43302a1088e02e8243041e088c8c051a382be17742ec91a304860c8c19382b50699468e8d1815f22ca0e342ee85db236a07dc1178e1f236f016401a8068a36b012c2ee91b500ae04540a851b58bba46c601a803702a9387e0448e1ea34f017c1f683d4a3470e341e2919ea3430fb48da519f8126023c6ff517f811e3812111c05902be090c107832704460ad41004ea38ca21ae434b417582ea084a307c17d03990e368c691711d02467c8d1815f234e3a3c8cd91b1071a3a9c1e8c0951ccd0e3601a817d02be4594728805922fe192c32886050c1e0f4434b8ea907e246d475284b508a610dc751850306ae0e328bfc15f23420aa48bf43d180b2195435083d1236a3a9429a8209042a01b28dac05907a946ce0468e66a36300d402c85dd0bb646a60f991a8a35f081462951a3a31a468c8d6c5dd0bb2165c2c582cf23570d3418f51a9845e01b28d3c5dd0bb2090c8ba51a5803e084a8d1c1ff233546860e5916702ea3a3c121821288a7114c25a519f9c42021c73343d187da0fbc7528ea30a6a0d5c24483d0a33b2aac8cf8ab0a31b46348ce519f8a9a2ada8ced19d1d3e07ac8cb519d83ce466c0448e1b011a37da8cdce67011a381a762d11f1d89466629a8eb0a32f023c704518d83be46328cac097011e384a8c9c05900d9463612385dd0bb24634191832705660d328c8c54d143946368c68e79012639828c6d18d1cce023470381e71d3d46368b8824700b2462c8c7815b02c601fc2ee85db045e085c0f48059231a0f54758518f83d23a428c6c5351526024c72484891ce5462e0c48212a3130ce48c3c2b3063d461601f806b80b201aa324c6fd0c9145d619391750645460e37f8636a30317742ed8233046e01741218183042545c68b88eb6a2ff17742ec831f064e08f41a646e38b2e162c025804d059e1b8a8b8ce7522e23aac0fc808d1c2d45f60ad90f8a2f718b436d864ea2f31c143745177864e45d616d834ca2d301748b4517380b200d4036510d80be44328b8c0931ce945be317817d039645b63078650a2d71c1c369c7010da545a6121820ea2cb016c8b2516782fa072a8b2c0ad026d458e0f8834c8dc701dc03c83268c2b18543715161869a0c8a89bc1b9223943e602d81368643168c87c431f864201f418f46738496157403f83228c331864339418da26e19d20c5c18b031a167a8afc381099214628aed14322b7186c38151598b4a171a8abc5a30bd944ce8998674a2ab09bc8a9c5cb05164546378914f8e02198a309c6f30c261a1c196461b8c361bbc2e5514d8b620e0c220514b84f20a828a4c0b70515451e2d185caa28b444401246838c361a0a8a1c5af0bd945060b9832ea27f186c341832ea27b0cbc157913b8d0619ae382866a8ccb199419786130d0d44e638191378e0a198289ac26d0515438e2a5838321c529e607382ae92772a6c2498a788c67125449d46178c2e18ca899c7050ddd44c6309866f055d1aae38286aaa25f44ac2cf512d8dea1992895c01f0042137a894c0e70885449e12a816f06654496120820c8d1f0dd4003868f0dfa17fa891c5e90ac61c0c38286dca2431bcc37a86ba81570a5c05580dea23f017c1fa836107b14476172911b86020a7a88cc3030bc91a5634a91178db618b288ac50d0a2a167a889c07500f60092888c185030e167a887c04f07ea0e42886c3f707b1442e1ff80828d6b1bf435a5109847e156a257ce11091238521e9c05f06b60f4a255c4af00fe12aa1ddc0490776015a1e9c3ed07a5441e0e181af0049441618585e4a2070c142f251018b92139c87fc6f121fb1c0436150fb8b4614642a290f98b9217ac37790f78e0a1c0a87ac5a70b9543ce2d485caa1e310a42158024a1df09442b450ed84ea0c3c17c50eb831209040eb50e988064392873c4050816351a872c3830749) (ReplayFast.packedGroup 6 0x2ac472781e51c9a183c27c91ac85fb01b405f8b470b2e162c191815f05fa07ec16742fd9c92078c17e41dd817e2d1c2cb858b1566098418f832302be07ec0f282ce817f02fc2cb858b03ba3954725826117be07ec8e7517583f60b2a725c1dd1caa02fc2cb858b15660c4418a8a59145e0b6c8e74bdf97be0c3c18a8cc497bf2f841888b7483bb07ec0ee4683865a1a0c33a41dda2ca02fc2cb858b059a07741308ab317be28ba0eec5970b160b3405f81dd16ea33145efc3151d5907762cb858b059a02fc7568311061e2f8205fc5970b163174521826104b22fdc05f91b922ca07ec1668e4a817f0c8c0ad8bde80db165c2c580bf18ba01b40ee8b4722ea4594565815b0c220c8c167826703aa316462891ad8aaa45da8bac1dd00da02fc5efce531c922d1c30281f9235a2f7c45841dd80da02fc0ee91b89c630c4c5af462783b20b2a0eecc5d0b2e162c8b281fb059a2d7c8e58e3117ed01b605f8c5d0b2e162c0ee806d22ca45d48de8ea12382189c5fb51c18bba17641a451bd8bba1764127834917ed463e8a882888c4f0c4c3138b5ea2eb459462e85dd0b2e162c2ec8345059a2fdc725cb5f1c630c4c756406d9ca6394405f87a9042a38c47258217043a393c70c8211001e01b2718ce5103e6023c6fe41dd842a45a45a3838d1c9e394c30291ad03ba22c47248bdf9c6e04246fe483982be0b3a1c6cb4702b645d43088e9e817f165c2c580bf168e20e45ef91651596056c8ba82cf064607941c64bdf9072394a5a0c5ad094217b241dc673044520e605f8b47042a45a4308815b1c92393c0ee82fd811a37f205fc839017e3a840fd88391d5902fe41d88391caa459471f821517be3a4c5a082fd0cea1c1433082170432388c8e28e31013602fc5a4c26f051120ee41c883b05522b2c10a8bdf1d263ab45a482171d4207e473dd1c71c152f7e02d918e96933ab473d81f303da382c0478ea095972d1c444c15b064d20ee13a82a910720bf433a87050cc2085472a9169168e0c7c1938e4f02be38dc7248e530c0a0b9419c81dd1ca237f410b81090512222241cc2150bba17641868b4915960aa418a830f107620e46628bdf1c9e0844107801f031201f411c8e4d068a0aac17780f91c6d2f7e41d821522ca2f7c8c7c211041e007c03e90f897bf38ec155918f1cfd2b2e5a4830d05fa19d438286ef042a17742cb858b0bb22f7c1888acb239a016c8b282cd16ea0d1412e820f1d212f7e5a4830d168245948e64acb95960b6c1718cc5228e330a565cbe116ea0bc48a38bde85fb165c2c582fd061a2d2417f827504de47348b28b4106222b2c8e081db237a0b4c5ba4acb8b2e162c8e891bd223a0b3456551d18bba165c57b8b7505ae0a7a8e6c2151c9e0174108820f001e060c11c8e4b1ca208740368e1896932d248e681f51ca5473e0f282caa39b392c10b8e51237307ec7294b49861a2d2418a830f198a472c2ee85d92371472e2ee85d9068d4726334868d0df643ca5a4d165061a2d041888b48a387168c30051c1a2ca17742cb858b0bb247025a4d1650bba165c2c585d916924706166834716e92d268b285dd0bb22d245ba91b983f60d225a4c5970b16189a5a0c5970b162f84166862783d20b4a17ec5dd0b2e162c17d82fd04ee09d413780bf17c22d2416b82a1053e189c8ca91650599189e2cb858b1caa2d1c8e0832302be0b3c8dc81d9231902fe8e180bf168237f472981dd83f207cc72882171c9502fe10a8e551c16459471f91c91c4647147188e6b020a459471f91c51c6203a4313862d0dfa1b6c30e864f017e459c0178e8503ba39ea8e4c21b043239ec0f78ea0a387470c8e3c08d1cd545960ac9164817f016c8e28e31017e04e409a800d00d1471602d80a9029204d28e1cb41011a39228e0ce53237b0b6c1728aca96832d1c0ad917516820c8a5a3c24b047a088a5a0c15b22ca46542ee85970b160e34133825d06720c9c15082cf03aa2d1c2aa8b4122ef152c8b8438d82b617742ec838d049645da8bac15b0bba17641268223049645d28d5c275062a0bea381c7050e06455a30dc26f05f6186c33a51799c9e14d472c44af895e37f28b0d179049a17742ec91ab22f246f41268223049617742cb858b0bb20b3c0af9160a37f0fcc04151bd849a088c2ee85d9069a46e618f81d50ce546b60af82b5064d4656054917ca2f3387412586111cfb01fc712c55d0a3e1562361c04b02be1b0a70ec24d04451b0e15a80f88d333a5c88f8e948cbf041c07446539c22447c707461186460b6c1934609811e02248ca91a11bed095e03f832684470e3412b82228c0b0bbc170831e8c0345442e442578126023c0ff8dfe844746348d6918d0446095a245ce870a063b0212bc38d231a095c2458e87012e022474491a11c39153e8d0857c8917153c12b838d1cfa45c42818ec122e2140c1c6848b23420224712448b871a025c7614257a372057c8b2854f071a46348b885350916393412b8215042e08647258e1909fb00fc8c9425782be45940be82090ca6195430086050cbe192c8b382a9063e0ca412b854b011e2acc3048dfc89170e348c6848b0126398a245d171237214d42a7838d061a13f4308848b042e12146db854b1b6614b42938db51b46139c8ab8501a1ee1b02245c4fd0a0205f429a85dd0bb6082432986550c02181432f864b22ce)) (q (ReplayFast.packedGroup 6 0x197e7238e350cbe3a32732c5351c75197e155865e9c533a742818e7e98673a7473f8e3b0bce0aac5ed4bdf825a47ea3cec05b00b2017c70c91eb1cb11b9e02d81370026020a096c3f302590cc6029802b1caa3a4c02d91a5026d014e046808f1cce014c0468bde80a7023c0468e6703ca39940158053011e021404891ff1c5202343ce8e2322e201648d08ebb0a6a203c61983ef0106096412f825d152636cc64f83310d161a3437390ee98673a148b885930b16146475c85031b551e7601580531cca0bd43cf879d012247fc04780851c5230cc04185970b1645d2619cc3b186a164c2c583ef0a3230cc2a68e2e9ccb023c73291b2a3e7147c20a4e65810a0234732517584ba45d45b64e299d4e3af47688e2905ea47bc61a8ecf0a6a3b241fb91f2a3ff47ec1f9812d23fb023c8d951fb8122023c75381fb1d6547661958bee96db47645b651f985c20b2a8fbc2f505562d5a8fac5e70a0636c28f9d1a31d9147be17a85e718753b1e8f78ed107de3b1a8f8ce9907de3a528f7c3f307fa3b0a8f6c3ff07e63b3a8f5c3df0fd147a661d8c2f094230925efc02b047a0c8c19c8e68825b08fc5ef4005827a0012001c2f5000604b424b83cea3cf1bfc35051e580ba08e404146e380ba020a1eace2304423a4a029c02b00a60f54046808f010a02447358e671c3608f419180591ce20ce41f886e2a3830b041934e4b847a392a71cc05f07b11b8e371808287ab014c01585970b160c34046808f010a02447338e6505ea386c02c83d5238247948d18e6f1cda398c22991cb05a638e473a91e3855614d45af51c187e20fec76143d5811a021470d8059011e399c73282f5005647048f283d523c54796026823b0105470602983f72381478e1c085930b16472c28c8e6f1cea398c29a8e509ccb39941108e1a9c5338a41108e98a383024402983f1090a3b228c4c44b1d81459e1fd83ff1d8d09261ff82489d6f0fc41ff8ed09cc3017c1fb83d48a270fec22584b48493092428943c987fe472a029c4810792021404880529ca3140c628422184720882725ce7103b3017c1f681d907b138be0fd8eb68adf023473743c989021214765420b9c4e08cc10c916683b3005c041416580ba0914109802307f20f62015c07d00fe38bc0478085012200ac7288e191cb646845ef91c080a738ac8d08ece8057023c04680531cce00ac8c48e68805702340428e1b012239c48d08e6f00a60904732856f1cea14d4735802b05ea30d41e48c1c805702340428e1b012239c48d08e6f00a60904732856f1cea14d40478e671cd6059417a8e7302c238e4051802b03b23982015c02b02f2392c10551e19c8a122472051d79d723afc88f84891d75471e34c84891d350c5e2f38316a383014c1208e2f025f01b48bc8e5e800b179c24489e280070bd40018005025e0f3410551b9890a30d28b3c32b05ea28da2b7d16700a701fc03e80530ab2023404780911cce15bc7384ec59d8a3b2a89fc5790831059689f8e6a80a7014c0af81651c5e01f4046808f010a02447248e6b1ce639d47338e1b1ce208848d08e65227f39bc17a8535091230d2029c05323ad0596029816123ad014e04691c102ca014c8e346eb80fe01f42b64053811a1bac7398e2f1c92014c7348339011e399a375c1631cd518f606d843482eb1c04375858880a74704046831f0552028c8f08e6f091201fc03b805102ea194435c860d0c5e18f48dc80ed0256467c0488053086e10f409c8e711cda44fc1d9817707220d3c00351e180fe01f4038911f07b239b4011843d042603b48b78e6482cb0384717830d1c92059415580a3012239c426184ab086e03b431686db0c9e05d28ecd1d9061e0c4c61d4b6d96da329418a8beea3bf047c0a84e2fa3be38bc8e051df811a07a473451dd8a6a476e0468e64a3ab023473a516780fe01f4289c5130ab938be8b291d700a238bc046919f1ccd05d603e807122ce072c0ba8e649c5f475403e808d010a386c8e282211c5e3994083809b22ce45ec07451d9977e0c445ab467f8db619fa8ead1d522ca475e0468e38a3ab056c15591c6a3a708f4444465b8d72196a8e8c2b50de5473e0408418a39b012c0b0844f01f51a4637686908307060c119422180b2088410751cb847e15b62b68558a3830234731424180ba09028decea1066544fe04680851cce398489f8e1aa373028c07451ad82b6467611e8322a32f0c44196518b8bba176c11b82350472084a8bbc7070cef1c0433b51618db6196289fc059044a4672750c2fd0d0d09060c482410425392e32d80071c631ae43064bdf8ade1562379c339063d19d61da8414871b44fc33a42fd8dea1bca0edc105051502fe137828a80db01b405f82fd071a076c73580931d411d860f48eac83bb07fc70541dba2ca17742ec81dd1c961d842ee85970b16176c16982cd03a6462c0ed82db045e45820eec7610bba165c2c585db065245845ef82d3059a074c8c581dc97bf0ca45ef8e3118b9392e1a48e4aa2c3290c559831114b1393e0be919722cd392e5ef8bf68ec317742ed805d00b208cc3b0438d9c9202fc0498e5085fb02fc1c691611ca107760ed822e817f01b42cb858b017e2d1c0ee82fd22ca2b2c0ad861106460b3c130826703aa2ac42aa917715510bf603680bf05fa0c7c19c8e5285fb01b40ee80bf168e0bf4130826722d2) (ReplayFast.packedGroup 6 0x12240498e728c173aa4244856f83fe0f42289cde51d1d122e5f78a3f0656086470d4463805638147038dff095e0bd48ec445f83e63a7a1e8c5dd0b2e162c2ec82cb068a2db2097c003004d018e231845f00ad009e0138ea7012639c2013c09707a1000e00180270dd604bc1108e19010e3922013c02700c50f560c98024804f009c0158e1103f23ac2013c027044207f41e6c02b1bfe0f260438df6804f165c2c583cd05a60f2401343cd8792000c0b081fd000b00ac2ee8e17095e38546ff91ef1c0a08840a980051bed0f26375800284731764263802b095e38547098dff097a30ba094cb5f0c6e2d5a031c02b0131009e0fe802b1c0a0bd42b7400380560264001805d0472084c00a822100c604a40fe802682530fbc04140638006017411c8213002a088403181fd004e04a40ecc3f1010504a62c585930a3200ac7018e171c1e12bc8fa8e1480c7000c02e82390426088401585970b161654096813707fe0ff40948e5d1cae395472c8dfd1c9a396c70c806307be0b4c71b8455055610f45c84129800604dc1fe83ff025a017411c8213040600ac2c585950252382c75d8ebd07aa3afc75c806307be122471f8455087a348209bc05d0472084c00a86e2825304b4001805d0472084c110802700c604a4764808b1c4d04a61e4858b0b2e0b4c110812d00ba08e41078129091209845b641299d9e022c7154063803e00542cb858b03f20b2c08d80f8804f00ac709808b1bed000e015800303b204bc289848b0132165c2c582d305ea009c7438e411d9a05f405182ab16ca2d7c2f3854d1d96073c1fd84b50ca210dc35c862f01d9009e17a83810b2e162c1698027090a30d409b853505563a32013c2f50eee2d5c5af8489026e14d41e680a31d1a3b4c8b3817d096a10dc076862d0c561b6c376860b0cb218e400382070252009c0318215027201a4716448b805602642c581d90b261464289812f0b2e000c16982f50cbe3a1c7208ecd09160aac5ae465f8a26076409785970b16000c169865e8d27256c18989748cbf0bd40fe856f8056380c6fd91e31c2d144e0ec812f0b2e162c00182d3005638147498e971cfe38ec74e80a30556144c1c0856f07f612d421b80ed0c5a1b6c32781ef1cee188e0bb81ca8adf3a6c8e385e7177d144e2c9858b1d2a14647148485176d07662cb858b00060b4c015823f025a07640368e551cb237f47268e371cb60124155851307fa020c2b7879c8a27393471b82ab0b1616541e48e5708aa397421e847f1745076600181d90c46013c1c083fd0a2604b411f85970b160b4c04180590cbe3aec8eb8ebd23d6388a32fc2f50eee1e7c3d4879923c20f2c1558e868c47165c2c582d30792197c31181f91d59188e1e491cb025a0bd4311463787962d4a311c5950b1611542ec84c70d2618dc311469396ae47a474582ab1c8918de24486368cbf165c2c582d30056380c6fd8e0b095e47da0ecc23f0b2e162c169802b1c0a3a4c74b8e7f1c76012415581d907fa020c3c587830adf0f2c3bf41d99c76162c2ca83c91d2a115474d843d09122e8a001c1d9000615bc097465584ba020a2b7c1fd0056164c2c58e031c16384470b82f50a6a30d425784530a3239447074003825a000c72d80951c91000e8e5812d03b20ffc1fe856f0c46000c31bce73012a47b2311cec9012a39ba001c2f507b217642638489000630ec61786ff09421a4c08d88a902e239b47388357081a0e1a2b7cebd012a39aa001c6a10caa18dc244800287b300ac6ff80951c2507660158e0503f23a4204cc1fd1c15014e36d86228057014c04c802b011a024472591fc80a7014c03681d9048247ec2b791fd025a476c29a917083b302642cb858b03b245948fe8331a35a474c19c82ce83b302340298e48826f39947234099a3fa014c036802b17be026472a917100b604dc01081d90a6a3aec1ec83ed23f5076604c833104723a4a04ccbdf0056076404c824104761b9c8d18e3481330764029802b1866026402f911f07b2395c0108136813330cc5ef81d900a601b401585970b16397c02d9165026e1b9c1698099015208e434c84b50cbe38cc29a91889c6739d474b465f9c8e3a7474682ab22de197a34cc23900b600ac09b80a901324594029806d23aa39d434c8ec51d0e3904719817d0bce0aac0838b6501d208143168a350db6096c3278be50a8e073a73ac05323ba01b272fc0530056395c71a804f23c930ce0ec802b186612c426191fa9c871ae432881cc98670764029802b1866017c1ec802121f202148fd91a11c3130ce2c58bdf0b260e0428c81d900a601b401585970b2a390c8b286e705a6115411c8c3323aa14d42458ecb1c82179c73a4e438b16164c1c0851900a600ac72f8e4d1cba38d42f3850300ba08e441880829c6b014c09741d983ca014c0488e43010201d4036802b1c6a3b1c7428137003e084c8f885351d12447c0ec8ec29d1347ec1f78ec09d0b396c1f78e569c87020403a805300da00ac1f88eb707ee396c76481370a6a007c1098e989c6b162c5ef859307021464048808100a600ac2ca8e3503b23b4472d8e891d9e140c8b285e71c86115473ac43d1b1138d60298bdf010201d4036802b0b2e162c71a9165026e0b4c00f8213011a30cc73a85351cdd30ce2c585930702146474d8e29186538d6029806d1cbe45e411080851c31))) (q (q (ReplayFast.packedGroup 6 0x1bf618085e48deb09e415146f386020a82376c679225a02fa375c5f904ce0d32374c6f10b951b9e06c84348dcb136426b80248dc7172c36dcea1065d1b5e06d82a48da309bc17f46cf85fa1b52366c26106891b1e266853a8d8b090c44443af86b20ebc1c846bf808201aa357c0b302651ab602091928417082c35786ac8d7b058c25946b989be167a359c36506c6167a358c309053d1abe04681fb20b10ece1d98396845308a48c946ad841607f40fd8f488d5307f47a4438b8716073a353c279053d15ee1d883928aeb00f48c9433f867e179211ec57b0aea17920ecc23d02c60762352c1630d490b460bc820905a2068a352c24b22150e2e751838a8d4309bc17c469f87de0e4234ec3ef08251a6e2bb85710bc90cee19d85e48d33008c1bf468da2220712345c13901811a061aa84e48cfb057c118c0a701f108b611885e3045919be12583228cd3007c05782a10389198e01e806886bf18d4197435d86be0d742cf465f807e08ac8c9463b8cd61982168c63b0cad0b26164859105a1197675183888c3716a430d44af805612ba32cc6f50d9d194e37a86ac8ca31bd433746318dea18c2326c6f50d89191e38086a68c871c0432e456d8dda15b231dc6ed0c8518863768620884b1bf4212448b8dfa122a31bc6fd0d3d18d6346868a8c5f1a3433e462d8d1a19a2315c6bf0d79187e35f86ae8c231afc34e460d8dca1b5a305c6e50da1181e372869a8c0b1b9436345898e0a1622301c7050d9917fe35c86468adf1bfc2b745138dfe144a2c4c6e90b11126635884988adf1acc24c44258d521092003c60d000d15b630380068a27180c003448b8bfe001a242cb470c21118e02e91248157010c05543d780be0f5a0ebc04d03ad084e02e8212841b0174106420f80ba083a108c05d04210e4e027839281f3012c07c40ff809603fa080c04b0201015e024805680d30164034406f80b201ba07ec04b01f903ee02580fa8267016c099413580b604d21cac04f07290e5e02783968723013c1c84005878e001222fc02b0ca5114e1b0910e87b3013487543d5805638521e8c02b1c250f360158e10879300ac70743bb805638321ccc02b1c090d2e0158e02868700ac7004331805637fa17bc02b1bf50bd60158df8849300ac6fe42398dfe187c060420b841608e479d808d20a108e61058238847700f40354239811e024c78f4221860608ba105c20b03fe427a105c1ff012641620fcc03500d507ce027839883cf458431d41dd869617841a140058006165c2c5800522ca0cc2002c003000a1bcc04c41db8a9636aa096c6810d4900160fe806303ba07e4002806d025a000c11e83390646058c126830d005637fc2578e05193e30d417b832d0d0a1c04331860505ae23ec0ed8b2c800b00140eec22103f20f32097c6fd0c6900160fc802b1c0a14d40028e16825b000c8e8802b03f237ea001c003025a3a7c0498e68825b000c0ff81188253001c7188650823300ac8cf8e06800700ac00181e103c6382204cc1fd00c700ac704400380560264001811903f217742ec8347000645942cb858b05a63ac45b69165024601b41e58e3d00c60aac741406380c62da208cc12300da00ac7088dff000a385c29a8e0504420f22002c12d07b1000e0158003000a37f40f38e52800b00143b08002800b17642ee80050692000c120802b023238447528e6f1d2e07cc19582f5006a2ff45fb820b04923b342a4854d17f2147c5fa4119800600142ec85dd069207ac120802b1c0a381c0978dfe800b000c0158129000600ac08c80050006078c120802b1c2e381429a82f523710016001823b000a0ffc2b64005800600ac002812983c6382a002c0030056001408cc1e31c210016001811903c6001208cc003048204b40f1802b1c0a0bd411c40038006394c01581ff1bf903ce01d83ba8007000c756802b03b9018e09483111741009e1fd85188007000c07980630006009c0b085970b160b4c2ec85dd0692114a013c5d90bba000c1a4802700560f547038e671d5604647544063800603cc001802700560f441ea91b5012637fc01a806307e2025c7384453890a2db21eac5d90bba000c1a480270ade00ac70b8dff095e385419585e719490f462ec85dd069200ac7038e671d56046475483d1006a018c73383f1012a3a9a1e8c0871c4104662cb858b0912179c1e88b6d194a0b4c08c816f120103ce8dd8ea4804f000c07982451cfa01741228213002a020c1f9802681e703cc03f807d1c4903ce00180f31d2e0bd40158e111d4a17742ec83491cde0cac0f9803504160ffc031c4b1096a0124031420b97de2ff40158e1100923b2c251849f17da018c5f841f39d2e3a942ee85db041503ce00185dd0bb20d240798e7f1d02398c097c2f508a503ce2ec85dd00060d2409783f30bb6118c25a845f0a260bd40be83d5091603cc317862d049e39a410386570dda19340e58313149207cc117448b805637fc229c32b17ee18ac5f743d5800617642ee834908be016401585db1c0e00d48d48e9e81e700d402480590b2e164c2c5859507a22db416980f501e6114c1dd836903e60f5222fc5dd0bb608cc0a9860b08be122c0448e1a89170bd4245862f865618b65fb862b87962faa22fc2f50056381c7338e21027a24bc10d845f1cf1182e70f8e8e88c717642ee80030692118c305856f8ade) (ReplayFast.packedGroup 6 0x3fc675588210a3e20742d284cb0b8e1bc487e8e7f0fd53fbe0cd875d86161d727adcef70c62013c0248f5b1fde206c1b887ea9fdf013c024839b00f6149c20c881f1ec63ede20287ea9def10cc75cc6310736013c00b80091d723bdc7f78ec91f6e3fb63f5837f080a149c40f4fb79d72013c0248ef31dee3fbc0258fb71fa60424764839b002e00241bf846d0e3a1014293872e9def013c75c8ff1098618c475c8401073601ec20c851f103a3aac41085a50b8e1bdc37786070d560e941b58435083a109c8a687fc9d733bdc1cd8eb91d7a0e847f64eb987363bdc1cf83a11d72130c7f6c08d1fa93f0634d84149d73115c0258ff31f763fb475c8f6f80f6005c004841506fe146c2368e9e9def3bdc22b80491f963bd402480951dd13bde0248ef707363dbc7e080491dd2130c04a8ef4a063171c2c486ee9edf11b40248f6f1ded18c61cd807b009212dc20690310c62104c77a4631896e18c284fc4331e891aee2e687308c6340c4755840d213e130435d863102260bf402485cd0e62047c78c50ff809a01242198f2aa13f0e6c03d90310826427a875c5cd0756184437c509f809210347a59097812607ec79e5031881a0e6c8189097073e023484cc4331d7a418a84bc07b00ee013c75e84b121c141e624a8752a0b3147c20c5051a29e0a3a818d031081a0e6c75e903983f63f7e0478fdea06310341cd807b2062104c7f250358866406e80d810920a940c6219804f0736103475e9015a1823f3e1cf90b89f970e6c75e4fc3829a01a27c4cf89207205047ca4f89828e04ec7c444418b0e16042204fc19d5611ea7dfd029021241827cdc1071fa53e462d185e89f1b005c004853d06fd3e2e18891569f0b004c03b90f89ee701e403b833506490f5603d8077009212c41ea4ee7a29e0a2276dc4cb09c9394e72985cc9db33b647748ed5027a3b9a76cced91db605047884ed9828e04ec76c4f6f80f601dc2594f3b9da23d1a778c30304ca0d32764c04f1d920e841d18fe89d93013c0248ef3073a3bc2758c04b00923b22755c5d71d5601ec03b845b08de12cc7588ed38fa612343e74eb19d6201241d08f4c9da30e841d190b49d9f0e848614ecd8a821792760c72508161cba3ccc79917f13aae03d80771d563b02764cec51d923bbc02580491d9704147824ec980963b14763c0491e313b16762810902163ed2762cfcd020e3fea761cf0d020a3bd2760c5d708de3af48654ebf8212417275ec07b08253aee34d84189d73041c0848fd69d6f012c0248f0f1e46041477b4eb1809e430a755c45b09653aa61968ea78c6a1c32752c7d30e3605cc3da46718212042c7dc461f8c3e19c2751c04f0096012480e8f470212415a74fc72b0e360e0c38f47838a8206fc3c1829e9d3b01340258279059d3a6e0258049203e3d2c084905a9cb301ec72c4e99a2760cba351c17703991a4601a805686eb0f6c1e783750d221a8a74bd11307253a561fe83929d27091c8e04e3b86b638e2076c0a301d91cb60b986db8db61732388c04d00961c8438b87150e5a1c7471d87109d1f012c07d801901053a3637890fd09c93a2e03c8015041a01343b2878f106a1fd440a8e3b0f593a262138e878b82167a742c5fb22313a0626684e49cff0dc42724e7da2e2092c2aa45758bc6054c2ba81509cf309f406582a49cef151c26885369ceb0c4c1974e73808201a2738c345049a1592737d0bd1e9e0e7c8624e6d8c9a1b82735c4cd09ce1e663cc86ca9cd3016402e8541037e08d2733c1b1045939960d882a69cc708747cd4e5f880a158a72ec3270689396e29485429cb315ac20c47459c6e39443a2848f0e81395e87b85ea9cab3f347e0813d1ee1394e378914f017d394624b84910fd1393630286669c9709b405d828a9c9309b48e4828c9c8f016402d81549c8b0c541904e418de2453c5a44e3f840a1e4e02e87931c7e04f40a08fca9c7f1e4c02c805d1ede04ec7c64e3d840a14e253cc5b514f138ee10283cb212e405415590789c6f0c14712450b8a16167a71ac6150ac51f1e10282ff0a7219ee306867a8f27016402e805b1f0240c40a38fbe8ef31f1c3c983110ef11f1e18783150f8d388626684e68f3f1e7c710410180e20064080845d01f138c62d48e308f3f1e7c7e781411f2138ce89887089c43388481a4e2b9c560aba718c2af1c5b172c715c6190df538a618281528c7716a413a828b0c760aba713c5a904ea0c3c89e4e2580b2016c0a94e23828e04ec7c54ba386062e8a710cfc3028e3e123cfc13b027a3dca0c8c49f0f3d063e0c781910b3d387e8c9830b00d515ee1ac857a9c3702240498eda9c3316ac2f54e1787fa0e5a01cc03900ad1c0e38186ee9c2b13348804e1389da384687f85c89c1f13342754e0d8aca382e30a86f69c131b6c8794e07899613445e740b3816643e2702c39b0825380e02380249c03136c2df859e9bff056405681009bfb112c444c3fb072d0fd61fa88889bf709e418482a0863b056c121831c9bf344b43434df7840a152484c4de5862a4572619c3ff22112fe626584e697e3141c5efc6030d812e8e130834c96cb06c414f4b5781aa0b9c15049758bea1792454c5490bd522261b083928f3b17c42f247998c5a0a223c1c59b09ed1dfe37891468eef0b9c15347618b821152382c30103720a9a380c5f70bc91bfe1368313055d)) (q (ReplayFast.packedGroup 6 0x200602680491e5a3da4281881d02e21caa3adc07b00f215721e4c04f00920d0678d8f21073a3c7202acf37073a3cf200ac02b05ea0f540278049002a015478e80491e3601241a081fb1e2d0d0602483c91dd2047c262880107361d6c2f283411c351d6e24d85e30eb50f261ce80491e41015600a802b1d8d005601582f50736013c024801500c63bbc7a38f45073a3d2c0438edf00aa3cfc0a6830710550056015839b009e012400a8ef307923b8c0fd80891e710f2608f8049009e0f241a080551d1702547b14055898a01542f243419f1a3cfa02ac5df00f63d7420a401587aa126c01583410bbe131c4008015073601521a0c3d510020bd401580150bca1314702843d0681381602580491e120e74786434188ae00ac1ea8801002a17942fb85fb06821ee2401c0491d923bd21a0c02b0682047c0b7871e9003126c03d8077009e012c0248017002616542c582f71c7243e422a843d095e1fea3d3ce0b0ac51d6e03d85db0bbe3f042634441873601ec025804905ee3c241ce8fc11e1900560258049002a3b9414c882b029a07ec76b80891e0500560fa843d0012387c04981fb00f2012400a8eed1e4a3b7408f8f8d0eb60834220475b88ae1d6a02ac07b1f8100ae02a88010f4e200c262808d005520ae009800908da037a015c02b009e3f4c82b811f0bca3e3479f81fb1f2a0224827480380f638143d3c7a7074601540278f40900320043d383a305ea0e6c03d804f1dee4052400c7a7074601541cd807b03f63bdc027808f21511e9e02a82f507aa013c85a8fe90f4e2004830804f216a175c86f8fe9023e012c814849b02121cc426385fb0bee07ec38c87330e5e42942b0832b0641200602790df023e012c8148631097a042439247a785ea0154027804b205241840848401216a3fa408f83a50bae1d7e30387310e231bdc2e6405587420e7c17a83d5073601ec02587110ebe015438f8e9f087a47cc815475f87360bd41cf83a10ebe047c1d0839f05ea0e6c03d804f202a1054047857921391d7e03d8feb082a15e40478fdc8e230e841cf82f507361c4404690628e2301ec22b841285eb0e6c2198fcd1f860f5403d804b00920bd4236845d08261c447728ee91f6e3bd2388c3a120710bd61cd8017001210cc1bf83d51f9a01ec02582f50e220e8429384151f7210f402a871e8e233f0c2eb839b05ea11ec02484331f9a0f5424d804b1dca10f41a085f71002131a1a0c7e7073601ec02484151006101477a42f580120e6c00b837f09e63f0c2eb804908660bd42178fcd07aa126c03d8079009e012c22b8455082616f42e0871105e60cfc293855b0ebe3bd47768ef906821584416475f87423f7a388c3d50936013c025839b002e002421784550b8216f42d0859100f610cc22b841306fe13d47e185d71f9a01e400a82a51ee60c04183820d0a4e156c71c87111d16171c37886770ebe0d041d086711fa90d0602680491dd6140c77c433f86820cfa3afc75f0f7e1e9c41587891fe308148764fef8a9614127f1c54b062638627e6c433009e3f4c024804f011a3bca7e1cfc307360f54027804b08663f8c7da843d1f9a012c7da80491dde01ec08481210e3e023c22b913f1fb53f0e027804908663efe7778fe307423f92400c049009a3bac0278ef3002e00242b5837f1df2146c28188009f6f12f421e87fc9f1b004c00483070616037a7b3ce4d09d93d7e03d8f8d08291c0e38191469ebb002470f91931eb714fc2f24f3f80123f0a798c0491f6e466a75cc5a90c03180489a444184363cc21eac3d50092110475c84c31e9a3c8c024809303f63cfa75cc4411d7201247ae8f5b1ece0e742198f5e9f6f01ec0268049002e38e4002c00507993d6e7ad83d49ebb1104024804f07aa3d947adc07b00ee13a622b84b488830f5475c839b009e13a41d1839f08ae11b423584411e83023483344418056013c02584c3098a430c817906902121cc438f85a70b8e1bc4377914f0d5611047a085e505320a2c3894f4180f63bde2b8841489d33ae41ea84e90986023402784330c61396682d83a120ad18c683083a120c513a6046843320c90f5675c863100963aac1ea88211dee3d6c40e83830b4a1ff42e386f121fa39641d0839f09d2117481a872489d30e6c0258433023e1c94274902b0212418a274c07b0026002420c869b0a4e0a6440d876f01be132c7f784e89cb318c475588211eb620742d285c70df2185c378914f1dee0f5475c839b00f601340248f5d023e1c940898fb7073a396479684190d360a643b780bf0f4139661ce839b0a06396403d80491ed210642bc80931e8139661cd80491cb2425a7dbceab104220742d285c70dde43dc87f85030bd2208a7aec6311eb6207477b8eb9073601340248f290a063d3c72c8f4b073a427a7adceb9086618c475c8ef71eb60e6c03d80491eba3d141ce90591e953d763188eb91dee3d6c1cd80491f7e3fc47ae851f1f6d3fc603d90589f7f3aac75c811f0c621c9477b8f5b1042147c2e686f90c2e044c410881f0b9a1bdc30a839d012615a27adc433073e0e841cd807b009e012c28f8419202a40ac08f87250212426277bcf5b1d723bdc318804f1f7e047c04690569f7f3efc40d85270e4a0e6c03d84191fe63ede7db881e9f7f1c941cd807b009e012c7f884191fe60e8c7df4ff3809e012c816810920cd) (ReplayFast.packedGroup 6 0xa3a81ccea91e5540d62df82cea057066c7dccfb921e540a62978b0a9f873f0c57d5015a322287a7f9c4010a8a15f27f7c03f00d13fb60cd8feb84da0a227f4c19b051d3f7e268854d0a6d3f7600a877a9f9b098c1174fcb849a08ba7e1c54d15e93b5e2d38c9687f30fb41fc857c86cf0d9c76b435f86be1c327e0c1b5045d3b5e1ad8ed69f7309b48c74ee986063ba27dbc5cd0de2453c05f828b04da2d7a4d4c12513513be677c85ca9df73bec1904f95a2a217327c6c5c7228e169c2d48bb09f0b01fc1924f7782da21627b9c1691eb93dbe16d82c88dab0c0c4ba464d8daa19347404f69861e38227b1c0150fc93d8600a87e08f6b00543da4f5f82da3d761898e089eb701fc07c475d80fa01fc3ae4f41803e43e279fc5f30bc93cc68de85ca9e5b098c11b4f2b8b5e0c4c2f54f2589a21694818418d831a1a8278fc311228e44cc3504f17a38602fa3aec75d04251aee2d286bb1ced3b7e76f87089e2344e42f54f0da31e1732782c5a30d753c0e36f85629dff16ac2a585e89a2315242a68d109b8f15242a68dc69df715242a68b429df341443784ef78a9a0c8277ac4a30e053bce2fb84c69de31b440c68b489ddb0e0c2824eeb8a92146a626c31118993ba613082369dcb155468a4ee38a920c820e0c1c109ed3b7e17e91469dbb152c70c4ed7836a13da764c0150ed53b1e2d191009d7b005439d4ebb8a92391274fc31523563a4e8bb85ea9d1b2d0c2a68b4c9cd3161c1454de58b5e3792334c0a70cd1386e2d58fee86eb0d4c1ba4e058bf23bc25f8c15f1d252d5e1808b5690070c4c8a1470585ca1c12400c049233e3cc23f5c15d01691e0e1838e688ebf00fc0e2475d804638e23adc3fb08960eba38ec24d06911aee36785ca8d171674167463987fe18960b184b08c4316c42d385ad1bd917fe5fc84e7099a354a2bcc5551a26151c68c45558a961524687455389ba009228dc5a30d15118e1ac869e888317e42be443f86a60f6c1e7440d8a223a520c4c18908c502d605a90f887930c1c3c143bf86160cc62fb8f5a85eb154c04085548473132c5fc854b17e1021601d83bf00ad01562d284cb1d1a1722014c50303990056025804900520bd404280151dfa012c1cd807b0742104c8004015811a0124014804b002a021417a823900aa3c34206839b002e00247f642398092012c17b839b00f63aea00ac0850096012401482f5073601ec11c8efd002a104c7864015809200a40258579002a10340fa8eff03f63c0c1988ed70c421d6c77d830b02761d1a198c40d002a051c10e875d0c7108e602583a11f9608e2042c02905ea0cc41e4839f0096012417b839b011a3ff431280851eed0f26198804b009200a417b82f5079212f47648ed70096012401480871df90f261cd85e31ebe1102198c04b005201241988f0d0af207ec04b8f0286630bd4014804b074208e6046900080ab012c702839f074240aa014c05505ea0e7c0148579011a07ec047904c80ab005417a857900aa00a411c81050662115c1e4807b0092005c2618f23087a1fec7c28f11091238e478f43318bae0e6c21f847a847300a402a82f5002a0e6c11c8331087f02dc08f43318e3a11ea11cc0550af208e42eb87308473015401482f5002a02dc1cd804f009a115c38f8e9f087a10fc21a85c70b1e1664377851921ee15142f48732805301542bc801506d6146c2eb8029020a1cc4875808d005315e42eb8055002a146c198836b00521d7c1d54029802a0bd42bc851b06620e6c01485ff0472115c7b74239802a0bd42bc80550a360cc42eb823922421aea11cc09b0e4a130411c880086630cc41cd8049020e3c8431281fb1c363c5a198c04906611c764018eaa8d17456c2f4451b8736015417a8015002e00243458105081a1c941bf84570e3a3a7c202851b0e5d1a2e17a83a10af201240fd80971e2d0156236845d05ea15e434580551d7a0e6c00b8009081a1ff41c1881d0fd610141bf851b103d1fae2bc868b1d7a10343f54ebd87363af402490971e41015676380549d93002470f405585ea1a2c0248ec900aa024c1e44ec983f615e2345c68b1d8f0e6c75ec46d1d791a2e17a80150af2040c04685ff87360e7c1d0809b009e18c42ff80851f2d17fe2ff81f5208517fe0269047005217fa11cc495047115e600a80b71d6215e4024868b1e96025478c468b873601ec20984570092012c2bc8f0505ea005405b81210e3e10f42618f4c8c4b3d7c03d80090826105470f87008af30234047904b073601ec3128579082918961cd804f05ea0e8480a80851f520054025901f01360134841802903e241bc2ffc177002e00241bf91930d16138410a86250bfe068a745c1c5040120ae86790c90a6a4242401c43d0e3d200621e80ea847308e4314468b80121a2c03547218e1e124439044c584a20cca17ac04f098a415c17a81fb209d1d6e004919285eb023c17a4639881a1d1a310c0770026052c09944c5811a0bd225ec4c50bc90f56310863885eb01240278f1d1d160e6c03d84150092013c78e857901263ce2015c599086900561cd807b002a104c015411f884e10d2015c02b05ea013c024811f1e8e3d141ce8f4a823f0bd4015804f00920f2474582f50056200c08f85d707360f5424d804f0096005423d843108aa16f43ad83c9009a0124400839d097a3cac7b085031039)))) (q (q (q (ReplayFast.packedGroup 6 0x4afe1bc842908694af695e8c2f091e305a95ec48d09263052845c2170d41294e526849314a541b62f081569cc7422c731906ca5770c4c1888a20a5730fc425952b7861e2b4295ac30d064105660ac80faa567056405680f881d70f5c26b835b09ed026e04d80ea8487090c1094181886a115c2c7859d085643c4236818125630b3c165815f01f519963328288890f19dc0ba848705f5031e18480c6a54b092c2ae41318262054293dd2a515711bfe2d786fea153318c1878be6a14f0c441974e8784f23a1a79ecf3d214e0e7c8544e599cb23c621fcc3f9234538ae2d18e2b228d441e102927a818f441c95080c6a52f16fc94f859ea50b4a1494b40c7818e0a82957c31116a14ab61878c5ca5570d6495052a9859e4a9e058859ea54b37cc1028c62a547031c01252a184f609f4012529b86120de494d529f84fe4a7a93ac04d00f249d294fc28100494a761f884128ce719cc001529b81b63f0a94ccf4d011a417294bcbfb062a2de294ac4a11ae13f0e73c82a504f6009257bcfc315ed315662d854d18a94a4e06d82a69033208c40c849d100d372620f84a3229917be2f78e191b5e127c6e45291819e0a9a947c31106262d52946c40521c94a2e18882f8a5130c3c45b48ed91da23e425188eea50f240447bc49d11ed4a16189831116c51d8607b8760a50734742018d62a5031944384527f8b7649f25d7c5a3175d49f614082caa4f72d24188818ca4f339048a3527786223b7293ac04b00ee0c8c16452738b4a3622938c54924df0c4c190526d8e0e43f47404f679ece0a22935cc6716ce039c45c526996ea230c0738c90a4cf335c2478cf4a4cb2c042478afca4c7133473f52619ac6497e2478dbaa4bb168c2d38d92a4b7168c2d48be49dcf066c773525989463e4292bc48f16312cb62478b2ca4ab151c557525391fe123c47452519b6a123c6ae524f832a0802926c1d1059d492e1ac8394a493133429b5129894644a2923d1eb0b8d491617286eaa48717ec2a186fc8e3b3b8c8d9830d0e3949062d48e10a47f066c786cf0d0b0a1c4291ed22b053d48ee189832ca253107c8944eed8a8e3bb291ccab503362d2a781d0fd1e052ebe2d685af175d48de1748346a46b3a9c2f5521b891a486a7adce611eb548ce2498b92a463464c0a9522f8b7a167c2a9c4db0aa545768ae80248e231c4427350438bf2410a76fcedf168144ee89d8434a45b094487784bf066548ae0d481b7004948a617786eaa44f10b426d912ca44b10b47005223891e353a388c6050e2119363269216a06316a48184e579cae1b7281cc3130a9240e2754c2511d51372e5d983131b41371e6e38dcb1ba548360cd920ca443048c0a8521f8c221b2290ec0db0541486e2498a74a433127c2508d6e91db127c25088eca42f133429c4e6b833639aa90ac25121de484e344832ca42345046fc828aa41f124c669520d84da1e62905c6b303e548262a185e4a3df169c8f746898c2a1a22903c07f082548160b9886aa36715248dc4f05a3663c120aac04102a9480e2a48f2aa40316ac67251ff84a215928fec6030db9372e2a38dcaa3f7152c2b251f78bbe0d328fac5490b5e17a232bc1790ada195c10351f38a92158a8f8c26d0b520ab28f7c4d10a8e413a8f6c0150e3547ae2d185a90b4a2f6a8f4c0fb0591479626c81ab09ed478e00a8ed29c770fdc71d51e189a2151c29c51dd8b52169c5615167a2ce10d28ecd1d91666127459351d98942127c58e515ba3b2456a8edd19302ad4766249848d161d475e2498c86a3ab16a42d38b6a9eb7447c8d18f5b08a9474620590eea397124c2468b92a393123c6ce4f918a923e428e3c4931a41470e0688156a29310742c39148a38314f43ce4e358dee101471a44d589b2135474b51bb89463e428dcce0d228d46d62a58562a367451c37790f708fe41823d3c7a7228d46b625185e8a293452421a50e3880a438a8d4ca8f14ef123c53b51a59766123c5ca51a19abe125c5025123881616ac2a584a12245467e0cd85a31dcd464607382f1204144062d185a917c13e567ca828e9dcf451c88086f10b0a3b9a6cdcd9b0926123469b4d9b9b36123c6a15063a0c627a28bcd18922f1463e2498cd6a313125483151799a86125c4f4425f84be08028bac493091a34ca8b7c313168145ae24a8a669a8f45ac247848d1a8d45ae6cf84931a75459e068847aa2c32ef465183131b7945762df84dd0b3d35ee251849f1af5456e588848f1651455e6a4848d22a3124c69e4d499a92123c6d04c7da2a231f42478c98a2a312342498c7aa27f34fc2478d96a27b0dac21a513b86d638427efc04506fd3c167828fdea27311b4475513189a2413a896c5bd0b3d44961b59121816e10d2887d10f2233270c24989eca21f125c24a8d46a2170c4c8798f5d0dde12ec87fd0f72285437e86f8493092a26ea875d0eb18fa125c4ca50eb892612544c750df9a7e125c4f250c9a192352424b89eea193124c24a89c4a16b37142498d50a13f427c588849712a1427e24984951295254e589849712a542660239097808610d2848c54d1fbe45ac70c46138c261722708ce111d01418e24689dc86cf0d9c1eb50618a9a16ac2f4503184da40c282cc4a10bd1413e1c1904f0b95414630186eea09f1bdc3058504a09b09b42d98588a09713442a68eeca087099c1a24e4d9c9a) (ReplayFast.packedGroup 6 0x39c40d84798b5a38cc5a0446782461fea1c2c3850ba6043c755847910410e160878731103e3aaa192ce0b21090ade24a810e81cb3a9c853402d805a1e8415b84670b7201ec21b807709663aac192810f009e41a40b985d30e6100b63d082b708ce16e403d843700ee12cc7558325021e01347b0802d08e21cc40b99048805b0adc2338eab1ec211c43d082b708ce16e403d843700ee12cc7558841064a1dcc087804b00921cc40b98f2320064174083882301ce03941798fd70e0e16fc219914f105e41941478385005a04a22dcc2b708ce3aac38c4467856e043c23387190b721da600a881c8e33201422c8f6088cf0adc087843708ce1f4a2e9c4711ec1119e08784370f420adc19280150ffa11e42dd810f09421e4421b804b103e05cc07385d31ff50c9608787c31d5616e43e284a10f710ade3d083250f6a0adc22c87b8856f1e8419282b7021e12843e2444d861e1fea192c10f056e12ec08785a10b961bec31a832f09260c94226877d0b821c64403444d821e0adc25087f8864b0adc0878325097216842e586fb0c6a0cbc00a858f055209b41879153016e10d43ca85c50f4211c417983b920b50c9615b810f0b8a1e842268ec90eea1da4087807900ee128418983250eda119c38982f302e6414a226c5c1107a1db215bc44d021e1e8403d80770f3610dc40784b30f7616842e586fb0c6a0124976832f25320adc0468f56a5db0134025830d05c20b22407c015089a203c238877a901f203c2d085cb0dde43dc00a844d100611c43f2480f889a1e843d8c4710f691e6e22687a125da1e6c23387b48f371e6c22692ed0b42172c37790f7002a1ec4233877a8f63200c23387e48f371e842e088070f721c0c38cc3110f35113608787a10b4201ec03b80490e32203c22685c10f7212cc406444d901e1ec43d08703002a171417992f3089a1164752444d889a4172979c7b906261e0275fd0211d7e3d32407c7190f421684087807b00ee10dc2598049101a1eee24687ba8e331ec43d087190e060c4438b47b18b8a1e84407880705e61ec475887328f6302dc2d085cb0de2453c3d88774900f1704403480f8f4201dc08785a100f6012421b87c509661ccc406c1731e46023c79847e182ee00a23d0c10f0f424b723d8c0bf0f611e863d0810f0fc2203424680150a461f3a406c51b091a20342a6880ea5e3148c3bd52ef81a2048239fc49509261cfa7b5c04f00923d942818f6aa5db005423887cca5d709b496a47fb84de0bea3d0c10f0f421fea3f3c4930fcd4b7624987f8a56b125439a502d8972158a80bc5450a3539a6281851a9c17012c1559020907b12843ba48238b4217b42f482ab0a061e3c2df882e9033043c3fdc8190942127c3fd4821802a1ff240fc73309421c7a3f0c7a1021e00543f08eab103b11bc3fec7cd09421f923f0c7a10ffa0b6c00a87e10a46170a40dc3150f591ff600a87e10f422014087807b00f201dc025852f107a12cc42087d3204211c439880e70f1e16fc417855b0a96433a3e9c84109422012099c30502651ef63c084a10f211e8600a84591da5043e00a87d3021e11643fe47859c161722087c10f1cd220723b7c43d21091c96026804b0acf166c2c682ce821f043c3c292eb1042169c00a85c90fa61bc429590fd10362fe40ca87250ace1dba3a3c26f0b111c9603c8077009a012c16b8279059244741914567a5d620842e486f121fa132c272836b0dde1e8427fd14f04de45242c4410f821e039c392801508e21f4a087c0150fa611c43de810f04ea1e82087ce69103a208c3a3850309fe4bac39288210b4e171c37c86170dee185437880150fa605d420e810f1f66023c2b3852f103d043e08780b71e013ece0488095022139a600a85230fa51ef600a87d30f7a148c40e4823a5d620842d385c70dde1aac37b860b002a1f4c027804b203a11140fd83c10a5e160c80b902d103e158428247bd8f0a1c9497588210b4e171c37786ab0de2453c3a3804f009601244118fb305ae1dbc3de8f0b1ffe11140858e688f7b1e1497588210e8e208c7d982db0f7a140c19083110f413ece027804d009640741648503256938b6378836b25b91d1e026804b201a1d1c97588210b4e0b8417587851c5a1dba3a3c04b009a1d1c8064f01877a10d23a3c04b009a4bac410872500923c042d3874702163fda3a3c04d00961c947d992ed0ede0b9406d87bd0e8e05a47fb52ed8e4a012c02692eb104238b43c282db0f7a05bc7fb4e2d84da38b415852eb802a11bc3e952e984ea0c3c15652e7a42e0654101822e80d701ac11b52e58b3e10c415252e3849a0d12015c541005613da970c18f042504a60bb81290c4508e62d582388137041404d529186124a42922c301248919762fd84c68053140c32e8028a5bf00dc02b52dda1fa13b25b2c30716c94b6e18385e4a5b3065427652d784de4b5605d9152a5a725b4968c49717354b3e24f9142a59b01f403f855881df03bc167466584de0c4433252cb860a1baa964c31115a907860f082d2a58f166c2c682cca5370c140ab52958622223a939c37d2535367e14090f89af735ec94a8d9ea15342a46654f11a346000a216c42d06d11886310927284b708d411b825b0425031e0e180c69ddf09e47004ecb86223c445a44ec59d8a3c647658eeea58b0f2c84852c387f2000a960c2170659)) (q (ReplayFast.packedGroup 6 0x1ea6102805f00b2017402d80651f3e3e041e581250f511fb63f7848f10151fa640487ed091a1fa2404c48f09262022736c30901b6391a401ce6d100542261028682a0cb414c08490189f13041c7f04e5b9f12396a419c07300e20c8a3d5c01d00160dfa366c3030d991d8e3b18833040a1eaa824c02300420a0a81bc1b125211e7629f879ca0670c0473c4137846a04dc11b500f8b4e3842617d00f185e12544be500f892212344bf50038926125c4bf41c18a820df40e04fd7860e06c41174fcb862248d485346538b5a039c189832d0ca61a1a7e3cbf90a0e06540e382009f7707542994fb38a3214ca0bfc17702fe0a227c9c585051114f629e89ee8d971b2c6e248ed91da4a1c4864e9588aa116474a4f8f84de081417f4f8785ca410a7c1c2f10d993dd618790ed065a080c7e54f6b899a172437886ef1e5f3844773c36b09fd1a660078698851b44841464eb788d20dfa755c48f136938ce18a827505f127961ff89e49c173aac7058e328d4f0b5c3534eab828e38ca65fc2a10bba167a5faccbf17ea0c545b94245848a084a738c3ef072d1a0e876830f0d05194e3288653055e161e2c384449cdb3a9c73a4e699cd2050409d8f929cd33e1c0a390369cb73dd47e9813d1f8d38ce7c7813b1f05382e0a090328f0b1e142b4429b86020a6c1a649e5849615624cac01f01bd24de247893692a3123c47e4939814604aa231c18f04190eb61d6846287130d5c1c448bd80fe105241ac00d1069213e13a82fa908309ac17d483d82c203fa15cc2c105720772278c4f10ff120d6010837e90630dfc011802105060d72417c965091e2582411c9e710ae05cc4cc41599366269c24f89a4815b02b40ac482181fa207e0068056903b128440e817302da213a40ec8bd02d6264240dc81b195e231c0b5899e9037206c4f781691219206e0b9816d10bd2066116880f8d220802110c53f0441203605380fc900f035415347fd860a48a23fcc04703891f9e06d8dfa8bd316942a685e8894b129409591830d6d1f4e2a58e448f7f15247818e208eff152c5fc850121fa0c3436f8e708eeb158c73684e48d9730f418a8bc08a7b265436587bf0a7a27b429689eb0bbe178c4f3877504c2157c72d477585e20d141868edd0e161dd429489e48a7b1efc4f386cb0a7a27ac4f4877f13711f0e19087b923711dfe8a386f10dee1b4c30a8e7707ba46d229ec53f0a7a24e44f289e90a9a1f0c3bf47bf8a3e1efa3e2c7b911511f0e3699217040a25fa3dfc9eb0a4227b42d1851d13ca451c37886f70da618544f489b90f7b1524708924907b6158a3dcc30d25c51ec618d81dc8f5b0c340e382ca8f3710148da462b860218aa3bac54b09961814305861509ca386c2b1839d0a62269a365c9950d961bc437b86ef21fa185487b87750a420bc42fa89e70a52279429689eb0a963b745fc8565061a09341a283030f351e8620289b88eeb1dd44f2852713d61e842a5851d13cd1e864ca877513ca1b2c29389eb13da1bdc30a878d8ac6025c8dc4775932a27b42d186cb0dde43dc37b86150eea27ac3c689391dce254417287a10bd61594186824d03b91e863ba89eb0a9227a23c6c9950eea27ac36586f7060609843c689e88f230b6c0ee478d8a9218323bac6cb0de243f4297851f134e279c2658e7f13711b2e3ba89eb228e27b429082f10a5214c44f389e5134e132c2a586cb049a07f42b286df0dc243f432c84e51c360dac1c0839f073a39bc7a583f322111b2e8a389ed0a42279c29489e5099617d4178878d0f361e4427383010d9625fc4a8862d16911e6e49c819b12a20c041a647758a5a1dd23c8c52105e217d44f38345061a140429689ea8a033b742808bf88f1b0984181914713da0bc43c4c5f506991dd68a389ec8edb0b740ee476985aa452a315c2d50d4d183626686050c1a4b9c27345d3860609942fc83488b7316bc7199142870f0d5c1c344fb813a04aa260c3c30877130c94e4385849a493a192c04b00924bba0b8c5a722a900b62dc838500f601dc259810f064a05c427d802d05c21ef42608790805b0e142dc802d064a05c427d810f21ea1bbc87b85c500f601dc259847b25ba128477f843b0a5e1e3227dc10f0b8a01ec03b84b309f60b6c170847b0ba6148c41845d38b4e012425085230f7e203439544fb802a174a21dd0f50dde43dc2d3804f009a012c2508b410a360c342a282d304d610ec2818f6b0782024487044c1a02e013402484a10a361304824808d1e5d130602785031ed602348344171870a16e4192810f21ea1bbc87b876922de13040b8443b809e01340259089201e13ec21d858889830bbc3d84171870a043c2dc84a121ea1bbc87b85c508f605c4291872b1dfe14bc3974171a1ea128437c862b0c2e039c7d9817109811da696e810e864b043c87a86ef21ee01ec03b84b30ed20c9496e4769821e01ec03b84b325ba43d437790f7002a013c026804b09422d048619085061a39a416485d3a5e21e22192c04d09420c945a045b98fce043a1c2c3850ba620121c2c5b9070a01ec03b84b3021e174c3e9871980963adc38c8fd702123eea38cc1070216400a2e9c8191d5516e608785b90ed21f4a2dcc385016e00b4087804f009a012c75588410ee616b42dc878f0f5a02fc33090f7168217a4186854505a6166c28c882f20c220d22dcc77304da) (ReplayFast.packedGroup 6 0x456436791e090d30b04123486790ea21e4438886921c6219a990c15f01f137ae6f59320a6cf0b5c6fd536585ca4b2a9b1c59d085210ac91586d686bf0d7c76e5361804238e29a7c48f13c14c9693685189fe70e0c2d885e10bc61b0436486030c224c947f990e4a69b4d3c22b934ca6af0c3c1c6934aa6ab0c3c8a0534fa6ae4d54729934ea6b712549ad535389224d4a9afd13318214d760c7822ca6af115c1858307213d4d5622b83070616427c22e935526ae0c2c9adc48d092626da9acc49313794d5e24a935588ae0c2c9aa88f90922214a9aac30b08ae02ec4eb9353891e26e29a8c977017622929a7c30b08ae30ba4c9c0590459263e9a78993091e263a9a7c491092e31ea349c95d0d254d260d381b3004925769a4899f062a2572801d00312f14ade95b8ae690db1694436534d88b60c2c8874b4b9696249a4f5c493092e27aa9a5c30f109d4d26188830f12e545de0b690a6a13742bc84d8561216525fe0b9816912fd450e8d5917722854d1e0f2824104594d1641a843482d705ac65489e902d2241a9a1c13b214d4a161888702a46b48d4942534186221fea5a0c31516813cbe2668f2e976316a42d18bb08b6b2ebc2da8be6a67f35ec6de52e788164b9a82ccd9706e234c281bc1731d4140262d690589f070c0c7c147b1860e4022278c2eb206d061e0c384f08443099411044fb827613ea16ec2dd0f6118862e28620a67b0f0c97f52a985024aa212dc53f04b545162d3904ea25316b48944669801a19a2310c5a30c41135626b84d48c8b0d6432250c199be33ec2508cee858f010c8a242bf8042008c15f80f901fa01f41c781d6857f0afc16386b286b701041ad837e867b0cdc19e85e48d17163c3454f3b9e7643027bbc0d90192154a0b5cf7702d605cc4cd4f779eee230a750d0a71d42451a90fc4010ad143a690f90e8a67714fc8825339861e4cca99bc0e725e511e6073831504ea11e299ac2df25314cce13a8a78a66316b418891971d4e17b2706ce0d0b914cbe1ff8558a65b02dc9104f6f873a4c92596c1d51edd2c5e5968b16a657152c2d58f78a653132c73f532782d243d475090a6a64b132c2824fc18a820c0c1308fc0a647169402a836b22b21bc427f86ee8f33066c3cc4deba64637ac2a68deea64715242a58de6a64337b46fa85471be541968328f42a63f417c81181091e9d3c0e2a48f031d013dee2fd86fc9ef3395c2b147758a961dd2030c0611ef23dea98ed0490d654c6e23592949c9b39345fc5319a08a40340848f28a62f0804123c24703ad45ae8b58930a62b11ac5335313a2e6048297cc30d25f14c4613a81749f8f132c383870921fa19647e344bb8e0612ec36d4f93833643f48a78f9309cd4c3e18891470e061bec25d8635214d4c361888b40a55702d40a75237802a3d8419087e4a023113c41e5007a5ba137c895800f01bd3d9e1378f669cc717d41809236843b013c955406180c23de4803821d2021086603082191cc549b63598390a3eb49b48fa530b8a92485a984cc0502e62fa2983c30f062a31da0a9c153007a054233dc20523c114e629c867b05f1457613c8eef22b906fe37281bf249d4c1618381bf1f854c0e3598394a02f405c28c5301a51e2daa5b7cb6f09262da284ecd7b1ba93cd679a90a10746427297fc11d25bd4bf61759290a5f710242b14f2d8a7e06cc7964777861e05a4704476986021dda16cc3010c56010c3b440d384f20b6406982a2a5f3080c17c52f782d21b6a97ac30b02a14bc62d192f0a5e7173408686170df14bc66d092ef8b46169c22b8d72a427484c2b252ed860e06c435352e7880a34c2313c30104f218ac16a862706894b8e4eb84971a614b76010801101bd4b6655a8aa1081229fa5a5ca0701762d2a95dc49d1b254abe6ce92191b754a9e248853c9217242c24988e8a53b057487c508d840a0e0c84652998bf60c141a3529594ce123453249e593ca45c23bac4cb0ee94a262a38562a50f2d1c191524f8a8213da36bc3090dad08262a48e5e83cf38cc8d5820903ce04aa715c31504ea039c71551bf840a38ca8bdc36b25b141e621a836b09d940260de80dd0549228e83c810e912322448048313062a228a7b6c30506913b560ad814e8d3f0c043b445578a22155a1d8c35907610ed61da869e847f08fc8df450f8a1e02347b6450f8a1e3b520e7c1cf22f603b2057c0af254d380e1ae8e029ee3058407d46ed823603ca287c1ff1ee1142e37687fa881b143c28543b187621032828c4911a6517be2f585a30bdd3a564fc84911b5139562138e949c1714fc1318fd690db4564828886c996f382c72a4c4d989a32da854d24f250a2fd402a90a897eb2fd462b830f17b54a165e98cb9061e313a927d28516ba015491ad23516e20c545f9523586260c445ad4b5d97ea0c4c1888b5ca45348045118a37062a297a900d2bb146a0c3c524500991224a244634891912222827bed285215121b6265850890d721ac246886c9ef33de410d82171ef93de67bc82192011460e80d8f448c8b0d8c21a405380a61912448d295112145be5628a2b03362f02899c313255d30b66168bb1061e325a896cb91092e258a890cd0709263372870c5ad24013e7e4648493119d3e065be849712bd2026213912c8f270b6437a476384a21a0a3a8c05900b6053c3a887630f251fbe879913321d9))) (q (q (ReplayFast.packedGroup 6 0x2004004802d05ca0b6c19f80151d921dec2d4826d00f7454c05b80498452055a016cf6100ee013c13386e3049a00b4397871b1d8215a437082fd228e1cca016c01500ee01ec02782670832043c3ef8e9b08121f22009c01308ae043c22c8ed280271b8c024810d0012004c06f8eb10dc601240b3802c821b1b8c086872082cf11a48f6410d82ce013c16d8e2d002a0124016810d08d21dea086c015021a4bac2598ec882cf002400986e30092037c03b804f04c201a439887650ea61dcc05d81670a1d012603b804f06020b94024804b83e20a9a024c04f00ee01240f8862a80931b8c004804f05ca01dc13080690096012439887650ea620143c780e71efe059e03287f4809338b42e586f70df2185430b87250dc60124390404d86a21f82024c01500920134086c4690e75013600a80b708d21f3407381670219012602782e5009a012c024810f0e1e4c64751849500ee013c133824d0e9e159428185230e9501e62fd834c80ef01e4234807680f301dc1de810f009e01e41728bdf0e7d01e62598077a3c60a6c7b0845708da01dc027804d009200548f68ec90f9a01e43bd82db04021f943ca819524f101e687a86ef0cd6169c00a804f0bf609b49758a790e760c347b64077809e17ec03c807706021a7c1728e5c85373d848f18715032a013c2fd801300121c5c236829b01bd1c5e00a80b7009e036c3268ec905b639243bd4715816e013c026804904020b6c17280150ef63b242d491550f291c3e06a847a8c9b17ec256c305069911963e782a4870b036c3eb42e7873e419a15bc2050c9907b6091934a809f0e1423282e70e921b8c027872b0b4a172c3788677056e07b418482d70e2a036c38b438b8a8e47fa0f6c4b30ef9013e3be846905ce043c0b981ed056e1ce4387838b009e01247cd8f1c8717043c17381730e7200b415b870f071607b403b807b087a12b438c438b871607b4232838505ce0b5c75287808e7311643be438b85ce013402487b5021e05cc78a838b0122411a387c0db00590e2e1e0877c83db013402581ed0e863fda0f6c7390e1e11941c28015009e012c3a18fff011e3fe40f68ff502ee1f6487a90f307151f668de82e68f6b11a43be474382de0b9a39cc2e70efa1ce402580491df91c3e3be82e70e1e1ce60b987b48e1f11942d285cb0df2185c088877d00960f04048900088cb1df42328469021e123440a44658efa11941c242b78efa11643be846908de228c3be84b3070a0b5c234810f256a0adc173877d08d2043c37187430e1e039c0b98e270e710ade3be8469056d1f5e36b87cf8b3a10d23bec0150f92123c3e74749870a1df43eb8f6105da1d22232c2ed08c91f5e3da84590efa0e1425b802d09260bb43fa47bb83621b5a3dac469021d1df629187b50b8a0054173877d246e0c443ca47b5802a13e428f87b50fb61df23dac7df0a4620b23bec5230fc91cd618792c121d91c7e185822e8e2716942a38e0c8dc7005423887ba88eb15047ba4385870a11a41c284590e26043c23a87b50e620b9c38f802d21ea0a1437886e30cee1c5439a80db06121c5e0a8812326961c5a39ac4750e26043c24a870e8e4b1cd424b877c8e2711c41c246e380960134164830d0e4a1a2c40087131d0e1c7c76f873288eb11d41c284b388b211a40164475870a1ed4173807b00ee012c0248eb11d46116423480db021e05cc7fd8475100a10f42598ebe88eb012c08781731ff6012402693191d4a4ad41648e9d061a168437143858f6a0b9c026804b009200547b087d706d611d41c28bdf01aa3af48f6816926323fec3ec877b1d4b0aac704438585ce3b243da8f61002a05c40878f311d4a1f641c2877a9e6311d40688ed3892a3af20b8c475016e005422b87cd02e21e525efc0db06122d5e21a859d05411f66026804b05920c3436d47d785ce11d43eb846d08660344087905502da3af23ebc47523da10cc025804923051eee2368ed288eb012c02481211d8a47b21c2c5a90b961bc48a7804d009209b414483851e611196232847500591ed693a852d0a521ed429882e700921eec2d780150fbe1f5c3ed8f2b0e1618542b2824d0a423f1c3ec47db8a921f6a3ddc5311ec51ed62988fdc8ed3132c1c184e517be386a3a4c46b08b600b2192c53f25b50b9e17384690f690b9e3dd810e82ab01140aa401785de0c045ab87690e8a452c2ce827d032a11b4239845d002e48ac192810f114638b42e3874905cd38b62d385a90f011d2637890fd20f10b9e24a8748802f0bbc73282e708e611b488782ef1cca0b9c22e83012296005c2d385a92259005e3b481b705de3994173801708da06543a290e321be171c716936c9f67077c7d95371892e2602989c49317fd0b9e18080d505ce452c22e91d982a2055c6ff9312a1c709ec5ab411382de3cc404781129f2f151c29bc5370ac505067cb8141027a3f527cbc50f02763e5a4f7c9d71392128c4f74b29a3b2438c5944fa1a6e23ea404b8fa0a6e3022404590a08237046c410536f931a04946344bb18b4e2ec29b6d0f1086927964f28002a6d743f43698e8107c239da29ec493092e14f29b4c3831cb53e267c48f429ccb0c1c732465f8cbe055a8acc18922d20b2a4f5c9eb138212546a2495d80fe1062349c69312ba262a871cb3b09462c7a720c49f093a33b229bc3db0a6d21d672085c68d9f) (ReplayFast.packedGroup 6 0x1fec24384a48c3723447158ce286a311b4608861b061a0c1446d93651616342413a80e714f218ec33680b706a12c1619f8143171e186c186870308ae2dfc2518b80957f080c11047f5861a186e1338e86867f335419f861b0c3e1fd47138c6b1bca127c63449afa182127c2518ce0900339b439747f5867e187c66a861b08da389c45c8e2b08ae319a30fcbff091e300a30dcc111a1a31dc30d8d0721e63da437881730cee236c42780d10246054497a830914e240ac585461b982211b446d82751c62039c68445b9a29e19dc7f68b491c66299c0ca82030a7e0c2c7e6433f99aa2e3c5a88b67067e2e0c81b8edf112611745bf433f88ae33f20a1c143171a347c67c8c0f04ea0c542468d0508ae11b467588d902fb039c25185b882cf303c68f8cf902ce12342368d0482cf31d45c688d902ce33ac22b8d0502e6127c4014167862a44a430f933282870cfc0b387f50c36200413a8abf062a380c3788677109e26bc18a8e030de219dc427914f04ea05f4248814305162c0255fc5a913662c2c8a984950176341c23688da90031fd45c78abf12be3c5c40080bb08da224a30dcd0d170a2c1418a89a90c351fd65a88ad50b5209b48a987f50fb311b49a8433f8272059c19f87d9180e38d472e878f02fb0c5413a85a91c061bc4377867721ee19ac71991ab055e0ab4051817d1d45397671a8b0b1c0648fc3778a710cd6098466e84931a0e11b4743845711b60c349998cec9c6b2e3c5c58e35061a2afc8cf8a2504c23a1c3bd4e35971e0c842a48b88980f0c146868b85160a0c5430d932d1e2d1f666038c0d16a22b54608919f14723974130830d1d0e1dca19fc13902ce335419f8e030de21bbc33b90f70cd63a6c71a85a904ea213c17c82af055a048c051817d1d3a3a8c3ec8c729d471c0c42785a911521204580919f03cd3a762d48b0b22a648fc05b92f514e138d670186f10cee2e3c55f919f1e2e1fec51280b71083048c97a47d99c120a6e049861282cf210414d8e350fb2059c18a89a59366125c66e4167802e3a742d485c70e061bc433b884f0902059c4d24e9d9366236c70184950dde341c33593331a13115c67647d999aa21042d4829b1c6a171c37887d91a1126be4d7812519ed1f6671387d89a1319dc42789b318ee04fc70448419f020a6e4208e351a1216a406d83090b8e1bc437786770cd60a6c91091aa8537005c46d8e9d061a0a6c8904e9da66633b422b91209a13210471a80db061233542d485c70de219dc910884e908338d45c588411a120c3414d877a9a131dec22b8d08908333545c791470df618d4378867716ce036c184919704a20544512812310821eea71ac7e116a2304474d8e35061a0a6c3b94e9b98222d4466a8e359c6a300a74cc261101e3ba2743c5fb1ed939768a386ef21ee16a44548c0a9c930b947324e35a28e1bbc87b8703259e128c6028457180138b630791f09c4f43cc7b486fb0c6a33c60499196935326a46784e038b92451c2d48b8e9a132e3c5c68b811dea2dfa66accd516ce33549838be899fb2e3c5c68b6716a22e045bf84a3250933569af830f22662e3a669c18f04212bf641a800894d3125c666481582ce20524d8c4cb2645269e42584971191268624a88ce9147081490b482da67243b4531820519cd005e06a80169033109c38d4815934a123c4d04805865a1a8412682031031110e20f8481088520064af849517051fd64bb849518091f9610286c6837b06f424b849519a106f64d38493134106b6183843508ca10ac21481bd035a00923f0c9770fbf125c5ff47db9362124467c47d9931a1f5e24b8c648f9b055c020822887cf3dfc805821b20250f8e1378e6a87bf0f8c1edc3e707be0f6c7d243e7a16e0f9c7d343e39f52431c1f190b88f9345f47b647b5a1f238a23caccdb091e33e23c7ccf7091e33623c0c36b0efb4524818417182e2334a3bdcb8309262df23b9d31318091dae632849318d51d9618781731d324cca3a9c15506fd1d3e66c84931a0502be0578cfe8e97336c2498d048e932c0c2498afc867f301c6858d0918da2e1419f8b048e8702b40a8473fa566054239dc0db26cd1ce62cc859d26491cce0ad81508e63483c67e400980124db2163c009058d1cbe00493628e5700249a4472580123dda390c009260906fe00481be8aa700242a9471b801248ba38cc00922b91c5e0048e02847f002411f471580124a5a372c0090dc919560048654830300240c040c78012031a387c00925411b8e00492728d4b00247e1468980124a7a32fc009245512ce00486a483b300240ec40838012020a012c0090049119e00490f0825f22f4263412b84ea4d2c1878e31065e028c09f812b025e12621a8c67708ce054219fc30f0b5209bc8a9861b0c2602dc091825125ea29a214dc2e5253105c62478cf082cf125c2488cce821f16f423d410d8dbe47fa057c49319a901ee004923c80ef131434491fe809f002406b92a2809738d42e3402d814e03ea00ac0af01f500263da80090a62478a009c4d11dd90026004804f00260b942594013801212cc03b804f00260c1406d804a8013013c0098305100200b42fd85e50012005406d865f054d0056004802d1ec200540b8876a8013013c1728ec9002a0b6c3bd826d1ec216a403b880100260c1401685fb0bca002403d402d80263d84027830500ee)) (q (ReplayFast.packedGroup 6 0x4ab289fc3111dc544ee2d485c722671bdc30a912d8a920d448d947c58a921b7c38387c50ac9161e073858714f118ee91a863a80f70b94180859d085610a403d4ebb92ce43246178ebb22f143d638c8e8121e31d344ee848f137d1d3624884971a6d1cde3f68e510e9a490439b47878e6e12543c348459c064d2c1878f69027e24d49998844a0c70dac483c5cd0de243f44b390df21d63a048c49063120e1ddc61f50e3a53602a471450b981a24bd285bc903194e4ce461e508b9786124c5cc5079a2ea44fa3bdc77b1205419e05c81cca0a3152480444d39302125461e41cd8cd6039c1588177039a192c28984d308421622823cbbb091e2e72798c5df0bc208ba0e1cf31178d06be06d8385086a070c0d7503797ba28c41028b609d1b3a3458b4225844a464a7f6ce2b1add3e8e4b78a01127e26747f889868e331c6424b90509e5b358c24b8a089d7b12344dc4bf59d7a2c4a03cc30304c201e25aec49513a12d6e2d385a917591a965e38cab025631021bbc0db035a0dec1bb81b10d4901ae0358244811742bc0458fa296ab2d5431686fb0b9616a42d28bcc96ab2d247f58b5a834f0c2c0338f2c80d7003c0d3806a95b32d745fa4a3d984e28f47f68b54942f2c5c5768ad9142e3fc45614ba98b4a2ea2815c2e51ffd402e71a8bd29fff036c1848bdf05423fe61bd83770e1d3fde2498b529feb2a042498aa29fbb31142498c2291d723ac69793391845013e06b81b70352013a776cb1703363ee45a48b5e81af0c2435882a701ae1c3a027c309009e1c3c15049679dda259a7e6cbeb237e320a4b3c9610926259a7e3c20516b536662a6926e9753169c2d48ba89a13123c2498d9890af342442b4fc392d6125c5cc40e38a4e038a677ccef045d06be0d784669f4f38cc8ab432585de0c927d2c5c501c511367b4813b08993e6e6958d63225234e24a8c95111cd3e1e7c389c1091e277a7c3c497092234e27b9c49711ce3dcc6b14f81990a125c4ce4f7794622ddc5668b61180e2f92552cddb17a22a946258e0319693d8e5ce849712dd3d8658c849712ad3d7e1bc827b11493cc62498b9c9e2b06e44034325860a117406891d882cb0c94705816500053bf64a5848f129d3bd624b849117253bb624a849717293b265d0849712e5382652a8cb8976b2e5c2478bb497e738247644a5594aa32cc8df8bf29da72dc45e08bd3112e40dc5ad4e099c12389c0b988ac9d93329c7138c3c9d8325a424a8bc09d7b123c5954eb1970230f2752cbc11d47124c5cb4e9d92d2125c5cb4e9ba59a0c9a72ecdcd19562f1c54f8e03188138d665c8ddf154e313c701c2050fdd37e687986fb0c6a3d74049923a9a1b389c6244af195e2124c5754d0b8b8a11ea01fc03f0086055a59bcb3709262c524e6cd27092e2732684c49711c533f6236916699eb17ec8814b7f83721a9a19dc2610c990cd619a833a920b0ffc26348238922125c69a416d904605a40b6890493cf2dfc4f34cefa30a08ca66fc955092e2c52603d1470df618d43788677062249e48459196980b123c6d84b81892630624f3cb8113cd300e0c7822e970b124c6934b81892e35025bfc49526b12cee0069192960b0c148e14b03884e11520a9c153157f464c7144a6f856a0b3a532cb1b09262cea4f7c037086926ce05d89ee856b09e415a80fb014e0a82452c0dd114926a680f81091e95033606681208d3f1a7c65349a5892a268a468c3ef24d923362518f8a9197124447e42d585aa1f9a373c37b0dcd229606580248e33276424789ba85c316fc0ea82e101de034c38c487d932e213e2488c9a81df0a0407747f5969237e48cb47e3891e35423efc4931a991f6e06480248ef7124c47047318926349234fc49318fd18ee65988a9197116e613c869f0b72187e05382ce8c374aa495840d3836e034a2dcc65f0c5512962d1864d2532093418685c70e061bdc24d8615243e1972243ccd7092e26b221cd18f1a010d4604b8562867f152497d407985de01e20c6c30d1d0d059e498849714c1050e07187db01c61d2c0ac8305028617e40718b8d181e347c18a8d0b0fc64d945848cf908da345c1338e8702ce29bc7f682050319059e29f91051596088c0a9805709660fe4257415982ce038e0a180e3067e0d4421c91470de219dc0ac85b9062a213c09289a9090e005c4668e2b19be115c24a84a48b731f7c0acc9771bca0564236884b1c56115c4d1443986a2050c19f80e3136610e430d830d136616a423688db0dd2453c72585b91615186e60889b304ea11b422b88db19da29e43368677109e049467d45b986023e1a1a8c0e31f010cfe0718cd51f02269419f8350894b04946774351a28e1c0c1a886f10df619dc31a884f02b20494634917719dd0cfe7c08cd5228e1bc433b833f109e389c9b7433f88da0cfa21cc4951a0d0d465f489771ebe301219fcbe912ee3dcc45240e3867e050c0719121228e1bbc87b877b0ee60c543988439259e0d44243c315228e1bc433b8b0124f240ac3508195157e29921a8c315228e1bbc87b92cf0de2168c67a84cd06a24c4221cd1470b461bc468084cd26220d442dc8b0286a3107406d913a81c70cfc0a18b0506a21fd48a386ef0cd61bc42d4846d096e04e438184570c3e09d4157861b26ca038c46a88cb10fa133421c903081c709d433b85a91c56038c6738aff099a) (ReplayFast.packedGroup 6 0x1a4c1b8870309491d065d885c90dde19ac3e38eeb0c751cbe28d804b0c7723ac64442b58b8a11ec0a185910b360a44397836b0e8218ec2a285190c8a0ebc3a9807f016507365d885c70cde1bec31a82b506e63e048d981cd17ed1e4e22b82d88c77173437890fd0c761e4c7409235064237823c9c79317b918ee5d8804b0f8e3a046a8863b172d1f1e5d88d5f183a07345cd475186d6241c3a0c36b08ae2ec42e486f121fa43d239bc7370fda39441b887408e5f1674148843481df147407746a58b3a10ac214865f054519be74e8ec90d4a125c3378b688d4b258c4b6896106e2403a337c497112a2e449938b52856b0ccc15a832c8cd33f345264373933e125c64442d9a192259c8758f5d1c4e442c4bf88aa81df147c077420ba16a082c76942b586e62242129d00b041748d45f940ef8416005c129820b01de09e42df82eb03aa0b3c165815f250e03543a891bc84a7082c00b820b01de094c2368b5b05d62a942e386f10df643f433b8635056a3e8c97e917b17bd0ad624a8491092e1a92129c45d041703bc10585bf04f2075416b82cf04a60c04315866904f216fc16b81d505960b3c0af8301056a115c13c85bf05ae075416582cf02be0c0415a873b0c56065418690c922f2168c1908e150a8a209416c4253841609e42df82d703aa0b2c167815f061a03bc9438253056a03ec30d8309003202c492e85c70de243f476085b9996a244c97b89f484a7148c129421f925233246c9933918c1082e337820b01de496c2e285c70de219dc2dc821f016e036c3218497183e3d8c46584911fda2adc6c98c611be24cdc13a8205027f04fc17f421f85ca087c37945b98e8a16e424a8643205611ea337c20b05ca03bc92d84570b8e1bc433b85b9092612543218bdf022a0dac0ca8e131a99190e4c38a0112de24fc8df8a08841703bc92d85c90de243f41058aa50c8639b406d872f086a0dac740866f17b9190e92d85c90de219dc7d1864316ee22745b08be50f730c4497b4793a4b619be6f881cd18b1190e7b98f80841703bc92d85c90de219dc22b85b9091a082a2dcca9f1b9a2f1c6e991bf1881139e47e848d1211082e6d98ca1177630dc7018a94828b39b47ff847a822b0c2494940ef828a082c00b82790b7e0b5c0ea82cb059e057c0778793233a045410040ef85ae16fc0ea8279059620cc16b82790b7e075416582cf02be4a1c07780d305c2197c2a983630cde1462105c14504f216fc16b81d505960b3c0af830d0a46190c27383010c560ad433483211dc61c0c2a282d900be204423f820a85b30b6416b81d50b7e16e42a98787871e1462273c64304f216fc16b81d505960b3c0af830d250e094c00a80fb0992136c05383230dea02040ca91471dc61c0c37890fd1c72139c105847f1b45094e13c85bf05ae075416582cf02be4a1c8ce832304a601cc221464384f216fc16b81d505960b3c0af864306020ad439d84572191190e13c85bf05ae075416582cf02be4a1c186919d064601cc12981950886005415a84c906121c44252c91719724bdc4fc444384f216fc16b81d5059e03d4912865e84a70b5c37a92df0401051629185c502861e1c0a280170886094c2368bb10b8e1bec31a86ef21ee29045af8bc516ea4c345d54443802e2ec423685c70dee185422180d52309110e5e58a3523a22dea0a2c7870a4613e452a85c502862ec42e386f10cee0514221830105ca17ec25286430f8e1ee496947c7930a125c60e47b9862a46ac381848111f638ac6b646439dc61ee48d944439762171c37d863504a61f1c5d885c70df618d40e68bf722aa290a0e6c5c70dde1aac37886771c4e46ac64892690886327a0a2cbb1039a05145f08bd31c220dc45d0414585ca171c377866b028a31744928d8f04ea29e418692992341051617283010b8e1bc433b8643028a38540ca911d043f165c92141458bf6360c48b8aa7189e039c13a82051c620bfc1869299068a27e41268145043d07365d885c70df618d480581cd17c2228451a8b7b1c223854128836b032a0cb4262838506e705a434941cd8b8e1bec31a86ef0cd61bc443c892d1c223854266836b06e606541c28a5f118e2ff40e68c9694bf380c262898b02d222da52ac7870a46342a520ca41195232445a08bf69483389c8859155148124b666286fb0c6a1bbc335915510f1094e77191b304a648a23c3c4570f0d1f1e5af8a5f145d18ee8a386ef21ee168c91a863b1dc6343238dc21d0e351e1e22e85230b8a109c2de87871d760c2473680db17be013c15082a706d6136c1c7826b032a054409192b308aa126c7d981df0a8a405c85a8ff51fba384c2bf87c722011e1e172892d1cda43ac8ba8786925b171417285fd063e109c2de892d0612036c21a873f14aa000c88f8e3b08a929561849208925b173437886d30cee43f418f842720c629547608809000645e48758c2f078e13348ba892d0a753b0626484db09ba1394452913c94ab3b04269900b1c4e29528dec2d701aa1bd40d480d308ce0b828c7c1b7008a0a9a8c4c493194d07b60f68eb0a30b31f42d485c70de219dc8ba830902a245de0f692bca2eb16a42e386fb0c6a30bc18782550659073613a9311084607328aec8a50cbe0a9a496c205125a125451550638522418c21a4a5f96ea09448cb487994be292443c933915194556128832d2476))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23542da891082231bc487e89ad13f627cc99489be81af035c293878101862ea42e386f121fa17140a181110556113437184970c2e223c44b89b11131185e5d492d716a511364a2896b12d226c44ad42ab962e25b444d92d716bd04462e280d702861e0417980c31752171c377866b0e6e1df408881951c2a2d5456f8b2115e64ce444241118b8e1bc433b81111d7208642dc88ad089a22fa088c5c7092e098c37c86170dee182c3c184d10f26071c10080510d2208b41018aeb0fde21ec0b492f7055604423c9c50907062c32380c53f046e1c0434880628f072bd43c188868efb1df42dc878790aa272c4cb933913011df64a68949108e4ce44a347378b8e1bbc33586f1229e43f458b87931d721df439b85b48f03035c2e2854f822611ea0b2ccb124c63202089c53f0362098c18382370bee1c0418f800302ca153a06bc5c501ae0bcc3c381b501862ea42e386f90c2e1bdc30587810f623f0c2838b77159a25bc44e80bb02251ec62e386ef0cd61bc48a787b10f761f1c72588ca8f8f27444ce885b2672261a3ddcaf912ae222c3bb8ae28f6306d42e386ef0dee182c28387b11f723ae44e6828710ad141e26886cf0a8e1c4c1018507049a08b40e3880e8f632bd4443878312a91e065d485c70dee182c58b8781171225b45ea8bdd11362eac1c192d517c2161470d47819d7202dc3c0877d00560dac3d887bb1242086450047bb8dee181c94684868f63239410c89be81af1e1c0da80d70b630de41be84330b61035e1838e7901ae0374232479393e624447258b168f0f171406185328f071ddc570477d93f602ec48c44e39f720dac271877c8f03273c05d88f28ea72f445e68bcf00262e9a3a8ce8124c62e7431d8b988e4332c465a8013191918ee2a38f6f251118769948c828b6b4ca447241af8b4e16d200bc301002d04de09b8e6d035d155e2fa8f8287fb0ff42ab45b18f061c8210cc5a925d506fe126821881af1e0c0df40138b62004a063c0c701ad030e29180c28b0343f491f84cd1d0228a4510836b0b4e13fa252c5cd0dde19ac91f878114b1122e406873e87d321847f8887a8187147c061417b917a03fa061c51d0b8a050c1f484a5018605ec2458bd1174e169c5cb804b0a922f4a245c0ef07d217140a184a5018605ec2e686ef09f216a47dc8581091622fc1438c8c891713e424586fb0c6a1bbc37886771fe218744568287805e0a1a30ec8f1224e3602245c86f09162a122c0cfb90b5217140a1817b0b9a160445f848b191916067dc81950b5217140a1817b0b9a1bec31a86ef0cd61bc433b82f30b024ba418781c7100916064568c27091700bc377828784da419a0bdc5cd0de2453c87e86ef099a3a0471092630b720dac14391490b12169c5c840c3894a17140a183e90b9a1be430b86f1229e3ae4145858101862dc40898896818717343788e531d7243f49318b52813f02dc37786f121fa04e42668e811c420db41b58033086a10742c4817b013e030c245861c894b03bc1f4863b15f2129455e463b8b8a050c31d80ef0b9a1bbc3358ac7110a2c84397d33915bd18ee2e686f121fa0fa493180ef0c760fa628e85cd0df618d41f48cb31222449c6ed43e981de0fa42e281430e5e2c5c2e686ef0cd61bc487e82f309f248fc786819f03320a1c1b687530ea21e064398a2f15124ce452147538b9a1bbc33591d524d2230c5ba82b10172390c003436d86da133c2724751861602dc2e686fb0c6a1bc433b87411136449c5ee474d891e36da3a0c15702a21a4409192b326963b14458472f962e1734378914f21fa3ae41458bcf0b0a39fc5cd43e98a460fa2379c40521dd1b8e5639263158116e62e686f1229e43f426687811d01129689d8afa87d3147c37183e90dc614742e281590de648d42528ee30b710fa607783e90e5d1cde05d89cf13364ce44c243e98b9a1bbc35583e88dc703bc28e85c502b21b8c58b472f9f6e2c5a379c4cd0b9a1bc487e914f24c63a041b5914920623bd44b046e3a3ba171c37890fd12a6498c323894a87d30fa405d849111f5191e2488b0e8c772c645758ac124e22c6a00bc2e51e2a005a2b0c80d01fa09f437941379cda1b8a077c0ef026e0fae17583070362201a1f4ca0510b225b44e7912913b90f1e0b48e7484b3239424b8858826f03bc09b85230427098472482e5060e03741e3824123ee3f5a105c5bd0b361e1c38741cd846e08d412c8212826f03bc09b92ed036204543c980ef25da04dc73280dd0362045428e85230b8a147c0a1820b078e09340e643c78362015c100420b81de04dc73281b1022a08ec9a3413781de147497681b1041604da16ccd9b1d0241e2105c45705b217341c286f106d643f463e8d9b1d02082a15ac74d137d04de07792ed0a3a147c2e2830703d2148c0a182b50f761cdc07781b1060e1474976851f0a4607a473c82b5054a10c42e281430f7607343a8866f0f6211ec2a9863b004a1d4c03e8081047604dc20a918b0bbe4b94263851509360da41e38647176219bc2e486ef0cd60c7c397874107d6158424b83e90d26434a31dc19304063e1c3378bb10b921bbc33586f10da643f487a871906e21f1c985863a8ea703bc18381b10a3a4bb428f852303d20ad415287bb03f6084c11d8e668c8f3cb46fc8f8087d72ec433785c90dde19ac37886470e5e15843a0849707d6) (ReplayFast.packedGroup 6 0x1bc433b84a7039216e41f4933915c107264878111167904de377866b0de243f440080db01c610d41b58e8107b104c601480d701862ea42e386ef0cd61bc433b85c5026e0bcc58b8eb9094a02dc30e81310a4e1bbc33589111afe4ce462441318dee185429992bf072a07241c1847b0262039c43988e50de62482098d01d026203fc41e85e1025d07265448d8b0de634a209bc80101b60c2421a836b0c3a038c0a8805502464d2c62440e3837204da014c0d701862ea42e386ef0cd61bdc30585c506160b440718c7118de319c93588b909a211f41798ae904da413415884210392185c29f82630a4e161c63680290c19185e7d28c73036a141a23ec1b1026e3e92071c2d101ae030c5d485c70dde171423e80e306161bec31a86f70c161bc433b8ba90b8a3e940da8541026e3dd417982870a0e3032143cb0711a60a1c672447d8cd643dc06185c51a1e339c46a80e708fa153c58b86ff1a3111f668a8fe31a310b4606b80c31752171c37890fd0dde1714168844708fa185c293866f09a21adc1c1904f0b0e153446346b7991a498c63c466f9752171c37785838b062bd230bc5c501862ea42e380d705a2111c23e82f30dee182c35a826d0c2e3c943378013083e3282337c7771925185e0618ba90b8e1bdc30580d705a2111c2e2847d0d6a1bbc2c1c8c10222323a23ec6f70c161bc487e8e6d01b606c42a781ad026e0dac7408720888f2ea42e386ef0d5619ac46192691922160c65d42d181ae0c2c0618ba90b8e1bbc355866b0dee185430586f121fa171416886f905e6111c131852708fa13443378617070645142a6888d0b0f1aac33580e7088a161c20f8b6c8cdf1bc48a78feb032a1c0423d46179642498c586447d8a4e11f42938ba90b8e1bbc33584a726720a1c57044a7964616e46be44478b8a030c5d485c70de243f437b860b0c2a1bbc33586ab01ae0b4437c82f3229e1cdc22386171fd606542838df91251111e39b85c501862ea42e386f121fa1bdc30586150dde19ac35580d705a21be41798ba909a208542e386ef0d5619ac37b860b0efa0e0c0739339088a1424223841f039219bc26891450a9a1bdc30386f10da6124c25386b722fe081c29d83dd07c243923bec7771bf2364a3bbc4d10b8e1bdc30a860b0a8e4a242838505009606540da839d1c26349239bc0c305a21cdc48d9271123d1cde39b80c30b8a2ea42e386f121fa1bdc30586150dde19ac35580d705a21be4179828716861ddc58a42878de2453c3778feb050e44d23bbcba90b8e1bc487e926306161bbc33586f70c2a10142b4824d07b206d42a083a88e6f030c1688d8724e2362237cc80101b606c42a78435026e0dac74083d90df2004c1c18c4b12260c3c2c346f99b0234942a38e5e87b3243c6be9339188d0b4606b830b01862ea42e386f1229e1714168853f04c6153c1798b171fd606541d4c22f046e0f6440742d181ae0c2c0618ba90b8e1bbc33586f70c2a181c3788677229e43f42e286f905e62c5c7f59135016e00bc30e82d1070604c407388e5124210142b4808f075104c637786ab0de2453c22291492496407407e813101fd0b4610a8d2926520b448768c288df31bbc33586f70c0e030c40080db036210d409b836b0c3a01546a58d7f251a376a30ecd850c3a246235acaed15ea004c57c46179116004c440447d910e16e448742ab8de2453c3779149209904467dc82871d71035e061811101ae0aac5d485c70dee182c968849716fa2e445cc80130a4e3d8a155c0d70186258c4b5896d12be13448a2854d12e5035e2e2847b0c2e044406b80c31752171c155847d0fae030c5d485270b8e1bdc30584971f0232040098c7888fb1bdc30a84970a4e11f435a8a610716336235ac6f1092e1bbc33586f70c1619dc422847d0cdf307c0098c1288fb238c0b4847c8557185c06b80c31752171c3788677055626344988ff112ed185e2e2847b0cde12dc30b86b518e119be4d689bf0c2e124c4f4447d8df618d46aa84c514f50aae30b80c317520aac4cc899109a211f2155c0d70222185c0618ba90b8e19bc29385c705561bda337c6f10cee24f47f889828c2f030c5d485c70dde1aac335866f0c2e324446192690b070e0c2c38447088a160c82785e71989185e0618ba90b8e1bbc30b84b70d6b030c5d485c70df618d43788677092e12440958c1c8cdf361448c8cbb0c3b4ce462846178d5619ac4cd885913f6273c1c1858706262812088c5c5022211ea226cebd136d0446088844c8b6b2dc49318b68889b19bc7d2413fa6522e6a088c0d7018604447d285b5089a213c5d485c70de243f493188bb0b8e1bc487e8e8106d6498c266867717d64c4420e8435016e09d45268c79040a04fc99b45b59752171c37886ef0cd61bec31a844d092e19dc42288a702d24bdc199824f245111f6827854d133d11365d485c70de211347d285c70de243f423e885524c6213223ec5c70dde1aac33586f121fa11f4994878688fb134425b89b50706039c8a28447088a153423e84a70d6a1262226d0fd135627c493189bc85570aac30a860b0a8e004c8ff89348557171c37886771f4504460618ba90b8e1bc487e811118e232ec30e8cb282232ea42e381110de243f41558ba90b8e1bbc35585c50eee05a40a18c51189230a402a838301ce4cdc1b58445016e107421a42ab9232)) (q (ReplayFast.packedGroup 6 0x32d472f8549197104de2d485c70de243f409b816518dd04de9a685a90b8e1bdc30586f121fa1714179813718fe38840ca850700a2321209bd34d0b52171c37b860b0de243f42e282f3026e06542d48e1508ae462209bc50700a23e949948cb480a3098c29f83a880530e2c5394007800e14ac014400780a2001c0148469178a03a62498b9a800f001c028802908d2259a061cef5105d001e00380510052030c5d485c70de243f4234828706d6035e7408ea4800f00a42348006813f151c73b83dd0ac5001e04f80510052030c5d485c70dee185437886ef1d4a001c2c08ac9141a14bc1c58acc800f085402880c32116030c5d485c70de243f4740836b1c4200cc26680510da6453c06b81991362452479282731fee2e541b783e1000e1b1c32d820681af014401480c31752171c37b86150de21b4c560852f1f2e2b3204fc0510052030c5d48b7316ea381c2e386f121fa2dc474086f70c2a1b4c5b98b691f2e14bc5bb4051805214ac04f80c31752171c37890fd00a203a406b813703920a1a09bc0e901ae014409b869e83930dac740869e826f16e457840d781d2014404f802901862ea42e386ef0cd61bc48a78cb31976324406b8a5904e20a1c77640d78f8249a465485c50616035c24582f30a5e0f04660840f203d03a6028809f0052030c5d485c70de219dc87e80e9039204dc0f682b1077a1344377866b0de219dc15583e926720b4656e848d15b507b606d8309050e0dac74081ed02a104de09b8e8107b20dac14341c981d2014404f802901862ea41858e2501ae0ef416885c703921344155915a8393171c37781c90b722cda168c5c70de243f4168836b1d0234942498d7485a3171c25384d105562c7c2498b0c850f200431e427186d601546a58493216d087e187872c81d301446cd40d786160dda04fc029013e11a4875409f8052030c04f8ba90b8e1bbc335846901ae03a409fc85309262132088c111092e124446e411190a2123c426409f88d2027c4e48493136903a624b849511bd035e99c8c2e813f125c24a8d2280a311a4014c0d701862ea42e386f70c2a182c2e2802900a22d9c5c38b891f4a038c179809f144a0e2c2938b8a813f06d429385071715014601480d701862ea42e386f70c160144088809f01d204fc5b580130a4e2dda09fc0c301ae00a40288111013e03a429380290222027c0618ba90b8e1bdc30585c50c2a035c02882f301d204fc10f80131eed087e514838b0a4e2eb209fc4d1175206d42938507175a45142a68be481d32ea42e380e9027e087c511923f16e1087e2688ba90b8e1bdc305821f0706142430386f1229e1bbc0bf81cb0c9e19fc2c08a2d04e20dac8728091074d09c68a285c70dde1aac378914f229213fc8a68317049e184a10fcba7247e28a209fc4d10dee182c37890fd15862b1c50683831c420db40cb819d0a122aec0e5864b0a26108c13b817481d317141798ba90b8e1bdc30a860b0de243f409f81c7043e03a42da421f86d6492c7408ba707063abc1df847a81d3134437786ab0dee182c378914f229205d43a3827304e2087c1c19145229a142422281cb0c9e445c33f80e9062e05bc36d421fa1fa2e9c9318b90838f43f4371413f97521d443a9409f822200a406b80c31752171c37b86150c0e2dd45d5809f027e28bc0e3852717b9071e8ff854b17c104fe3c581310a4e0dac5ee928d1735027e5d4809f0b8d044601480c31752171c37890fd02222f545d485c70dee18542938bd71732397c2a48bda826315040da924f0056479426b80d90fb504465ea8bcd24c62e62028c0d701862ea42e386f70c16181c37886d321fa171440080db01c610d41b580511c0e027c7408ba70ea643942a78a2d172e0f747e3853a813f1bc487e813f179d01465e68e8117a900a606b80c31752171c37886d30052014404f811115d231c45258c6f0b7231b42938c730cf62fa2088c0c301ae00a4028809f1752171c08881311f4a087c29386f70c2a071a10fc6ef0cd61bc433b8e03105a21920e3ca3907163032098cba90b8e1bbc33586f10cee23544168c0a82230a1c687409f81c63e92028c02901ae030c5d485c70dde0144223809f0b060444098852709a2171c37b860b0026181c35a82ab06d643942038c848263111c2688ba9209e2bdc2688ba90b8e1bbc826841f0b72326a088c6f10da619dc52783d9191a2fb4293867b1925027e2e386f121fa200406d80e3086a0dac7408cb1191a1344827854d19710146028852702620444268802901862ea42e386ef0cd61bdc305809f002645142a6821e813f2ea42e386f70c2a1bc433b809f0a8e012c8ff8a72813f2a2c7f88c2a80a3171416882f302620444268802901ae030c5d485c70df618d4377866b0dee182c30386f1229e11f41c18509038e027c2528feb055606541b583a700a20804126808d066512963978884813f171c37886770b72027c1f4816f266d11f63788677229e0f645428b211fe228f21ecc5b9142d0b46098811109a200a406b80c31752171c378867721fa200406d80e3086a0dac7408137228a153471a4137950a3fc46134111826200a406b80c31752171c09b82b10a4e171c37b86150dde0b441ec8111123621c4877840511c50f6637b861516862874877840516290b4637b8615150e361c87784051a4d0ac62e386ef0cd6) (ReplayFast.packedGroup 6 0x404c80e83830a1114ee5b08bd7211a28c2284d1af1555141e2d6904a89e3344468e44e388063582269cd791ba6128c95744a7a4324aec95744a59da20e747a242578102095a23ec1630d7a0204193444787464152222cecf2195107e27a8f5f22350fae1f5841d940612446da440f8b7609e431585f505d20c04313831b03be29ba203cdfd06d10fae2359178879316c41e443e98862167a1eecee51a310abe37286891d11094e40a8253077a0ea41ec82af209612444e243d99a4212444da43c19a1234d42468d40877b123c24b89e3138e412c4ed43a9904626f21d3c12b06ef113418bc495092234c2158c3770026348a157cd3d199e412c69a42ab8556125c49b42ab9266124453a40c78556125c06342ab982a12444bc42538b4e4bbc2488eaa846b4dc460c421f893218dc1e742079c02154c38a41c78b4e44c20e1d341268602fa003c1c3000d068e0ca8f0c800f001c0b6402f862a3b72003c00708da00bc6cd416b80ba016411a41658cae1b1a017c00708da00ba063c48f12f900be003816b005e0594063802f02d603bc15840c78b5217243788677018e0c248bb91de82cb05ac017800701aa05940d183eb09a6380c3198a9a834716a42e486f1099a38441b58435185e107498841658b5205ac0178165040e001c278802e82cb38440b28e148257125c247849313ad014e10f8efc805f070c8ad800708da05ac0e380070206014c2d485c90de21bec31a8677005e125424b84910256305a017c4e1005e400a029c1c702d6001c08184e102724af4017cfb90b521724378914f226a00bc13686ef0cd619dc701830f26961fbc15780a302f2068c02980c0843f125c32341c7800e11b40e39078840f3ac4701893a838f16e48ad41c388da001a0b5c00708da31f20b2c19506d60e1209bca69134503a6247887e81af0c7c75640c797be39b41bc80c68133036406486e4800f001c04c80d701d2115c5e240d782d602644b3800708ae026409b828706d6038c2e686f121fa035a09bc16b02ca04dc04c800716de11642e686fb0c6a1bdc30a81c315a22b149878aba8387070c0e38a2b16b2301c5e541c7838e224c8e88862838f05cc39684c52401070e81b8b611e3e2f920b6d1cb2349059600384570a4e059209bc13702d7115c0034137800e4d3404c81370b9a1bdc30a85c505e605940da85410a3a14ac1d4824d03861c4c2b48b871786100c5cc4165800e026475284270b9a1bc48a790fd1d020dac21a8459016e3e9493181c7172a02fc7fb413788ae147c2e285270b9a1bc487e934d040e06547108ed28133001c22b809904a604dc0b58f69043d04de12980990b52171c378867721fa001c09b80ef02d904de09b8253013216a42e386fb0c6a1bc433b914f000e2c5c0b28fea826f094c04c85a90b8e1bc433b82ab01de038c06d813710824d2a155c007269a094c04c85a90b8e1bc48a785c505e62c5c89a80b708b216a42e386f10cee1d02129c099000e115c65484931905087e4c28495187d05b6071845702da24446e0821f189105b614380db06120dac0a88edb02464d2c628416588ae059439a8c3f092630720b2ca9d10e64d545214137850e0dac624805518a1026609b80ef0132001c0b28457056104de04c8137000e05940b683170a3a16a42e386fb0c6a1bbc87b86f10b8a0bcc17a825324e2115c40d84c524aa417a0b6c137013205940b6800684a7453c1d382ab092e094a0b6c5a90b8e1bdc305934d0b8a06d428e82070a821bec31a82f308ae0ef422c83a90a0e09340b68332877b115c4f54253a26a270405d88e682cb02640b28006813304dc0718253062e001c04c84570b52171c3788677077a49c47fa8ff11fb90ef672e910b0926358a1d3ce8d1e562d32129c13701c6094a1bbc40b2511094e0038457062e02642d485c70de219dc09b800708b214742d48253092632ac6e3804b18d502662e282f3000e4d3409b8541036a14ac28e83a901320c5c88284570bf90c5e293813684a719a4644420785e614bc0284137800e115c09b80ef040e094c158d0c91b32279a129c20721e61bc487e82b1000e0a1c22b836b1d02094a158c007056207242d485c70de243f4003828708ae0dac16c42b18b52171c37b86150c161bc487e800701de3a041b5828708ae11641588fa513d618ec4f342b1800e081c2d485c70de243f4740836b08ae0a1c37d86350cee06c4183853f1eea30ba155ca091b3227f2103c5a9000e081c22b869e840f171c37890fd000e3a041b5828702c907b61118002826f04dc00381ed0b52171c37d86350de219dc1038457055621bc7f888ac85570aac61e923522810aae701830f22822a6a103c5a90b8e1bc433b85b907d2115c1038a1b1fe22b72103c72d22164ada0f6c5a90b8e1bc433b8e090b52171c37890fd1d020dac2138677229e10d405b913514222b4c1028e3315f5072622b90de826f001c09b81c903da081c47084570926240a103c007026e07240f685c505e6081c28f8457055605cc2498f6918310aae6e192711b89081e2e282070a6509c62058d3e840f4d3402881951f722c4c2498457166907b62d485c70de2453c87e8e8109c6115c7d2926310fe2c440b98f6915ad072622c800682cb115c8754137800e116409b85a90b8e147c7d2816515d616e463f41658dee185437890fd24c6))) (q (q (ReplayFast.packedGroup 6 0x1fc2fe8f112411075e1da81d684d3426c25390b083af0a9c219829f0b3a164413d8e7922ba166c172831f000e075c28e852908360bd423d8deb04d210b466a83e7215d10b618f931f1122084c86e426988a210b20ebc2a705ca001c31281d7041f0c7c66a90650b69075e153829f086609ec1348201041e14cc0eb845b010210641cb84a4841f083c2b9426985ca10cc20d84a50c6614cc22d8397010209a2319c433094a0e3c290847a8c4b10cc18f880d0462116c228895d02b20da4349849122c118760d8851f00a1111e2238f188c2f3b14034813e80fb01f4134413f91220c7c09a879f027d04f618f813d0d260da22dcc52d08f515ce20d84a48a2f37ac86744fd9aca125c50544e787be118e4e184911a750c0642e849711d10b961728469002d0b961728463002e0c0415087450b3a3fe421a4463802e14bc06d846289a707c40ee4463802e11bc1728463061a443c4f590c91dc6366a231c1dd049a01ba20fc67d04ae189422a41af835e249a1fec0630b3d08966bd909d267e12746ca41158a4627ac887816d219230bc3e983c080df45e44f5910f2366432200bc2e5002d0126970822c802f01bc00b8039009101be024830125fe0a9a024c04905aa01ba067c05f00b20f7c3e54049809201bc17281b102290126037830105ca4874112806f05ca0c0402480cf25220d3427e906c809309f42c8874500de0b94024830101b62f7c273815125660bf694e8b02844b089417e43f59f124062112c06f05ca0c0406d8bdf231e08940ab42fd85ca0454037c06f08ae0122037c2e500c601ba107c517040101be024845b00de0c045bf92450a664bb41808b7f0c56065402484430c2603bc41f88371086209c87387be80df01bc22d804880df083c0f88049084e15cc20f83f5041e0984037825d0e8a0934922841b05ca0c04194911b0b22139c1fe846309a61d3c1ee85650dc20bf492383e72199134e2dc863d1bd6134c83990931f56086c96c45b9a48e1bdc30a89eb0ad2102c95392e6883f0b941078573248a012421380170e8a0c040f88533054e446c20f80dd0b22166c387842d87ae10b22b9c74505ca01241808573071e136c404827d04f645722b9c20f03e20c04172924508360a9c219851d0c75083e92282e5009215cc382853306020a9c0db874503be0c04150801703ba1c3c13e9321041d15ce92282e50ae609ec14b82010b72091c0ee45b9a48a15cc17280dd0e8a1c3c024841b0a3a0e3c0a18433094915ce06580dd0e8a012489b88190a6514262de85530a31139e8c7821c896712940de44419d0e466c2c08e1c87af3d6c01083d6887b12f420d440f8a123b821b4c40f06d20e7c1d190d6881f434c7a883a121a10ba62598440827b396c76c839f1cd2143c174813d1f890fae1d183a121490ba67e8839f1fa5083e2c8820b071e18e4581407b82c604ba024c07b041e17d418082e901b60a842cb86fd17be463c024861c841f01ec18082e5087a193494c80db0fce474c0a84193841e064a1f3cd1b19b61024682407b85ca01ea1edc8d71192102446743699ea60e747aa407b802e0c041da807a842718dc484840511bd01ee180821307d617ec207862b22360a9c3a2859704f63dec03d8f5f0c2e150a03dc3eb00f60da42fd8e61098d0da603d8647081e080412e83eb2236165c7bd85730602084c15380dd00d216743a2827b0a7608442cd83690a860ff428e888921e2134c41583db0c660f9c31085b90b8d01ee323840f04020fac88d85971ef615cc23582130c56139c73880ef0a3a050c03d841c8c8f0fac18085fb03ca0d3231ec3df1ab9103e1f58301081d18ee252814289e323d447f84a31255103e2fd916287d7005c23d852d07d5084e00b821287d7005c23d85c5081e0faa1eec4f107b914ee387853a8c6f100c20588e687cf0f9c1f5463399ba333c2518ccc8c4f344c67284a319e5187618082e90f11185e133851f08f9184e3ee87cb0f2e1d5c39e87a90fa1111e223905a8b731bdc30582528b6b268442545359f3a3ebc29a8fb08b63150c25e45838b7e47e22c0c24b1d3515e64d790c11c82341a2b0cf37073a3ce2278c57909e11426799821b1e4d11f698b834487cf103c172807a876b00e402b80dd054d01ee21e85fb060201ec0fe834c80f7005c109843d0bf60c0403185090802160473883b5075a144428a84291dde1914359807b08fa158414b8347061a160c0d7931f0a9236545f383e7157106be47a892b035e161e2a48f788b07249c6c88ab517c60f9e07383e68b0317ec03186fd09cf17ec18084e7069a07c4819911b0b3a166c13d874522ba153e8d383688a1310f42fd80630dfa005c10984e7094a114c2a18705226e147421885911c2e334c6f584d31e9e0e8c85e407b80b201ec21a80dd00d1139e2798542894b3cec2528fcf1e95134e86690c70a6a423a23ec05d00f6334a21ec01708f5103e23584d308d6148417a8017081e139c2bc843d134a338221ec2e90ac2408c731847d04ae433c1cb843d2189139e6818d1d11ae2e2c67484791819134e273852105ea005c2078e630a42095c1cb830105d217d41a681f103fa0a9c2198e6f0a924322253c4a709a5139e2738b5d1af1139e731801704261484174840f22d2005c2b08257072e142427344db8b36136c26e853b914a0a82284c53b01ce) (ReplayFast.packedGroup 6 0xbb46f5831f1efa0bd40fd81ff2146023c7ac41a5812e159203bc1a5113e01dc51941a586263f8c1af870b02d218548ff887680ef05a403b40498a4601220accdb9091e358209fc00719862de452e91bf17f504560038ab918c637d46658be724f61d8a059c469221d01a64c484971841012602782ed0a66013c0ff8069022a01240d88309027e0a942c8804f0b36391c0f4815700ce087428c92cd0166054209fc0db00910456034804901b60452034c287009101869118da6809301a402782eb05da0b940fd81f503d2082c18f820f1efa39ec0d2836b085e01242a2840d259a09ec35782450d7e399c3cf841d131227dc15b89408093069418f8f7d1cf6115c217836b1efa056441a86990f5603f409a813f00920c1c7398211035e018415540499efa0c7c15285910b3614641c083af043a020402080490f3e4d3c15341a5863e3df473d845702b210d4232842b0bc203f420e82690a220da40f98401034a2ebc11d42698b32163c39c851907f60fbc263420f85ca001a105c04f03ea01a417282ed05d60a4414c84570866203418f8159000e3df473d820f06d210040f981a504162ebc2c3841c847706942c3820a841f143428a92e484170c0449341f3a04a3c1c1cf902683af25c424b8b9e835f0aac92980c31f0e263c0739215080a0f620d2cd951256039c5f3413f9246249c48a892b113e13c48fa4069809e0bb40348532822b0c24080c10123b501a602782ed05ca0fd402781f503d20b9417682eb053e200423d80691cf2036c1c28e6d0dae165c13585910b36351c2e686f10cee054409182fb1fba43ec080871a80d3036c23d873f1efa036c36b8591070a39b4034820b020301040ab40698a8a0ec4581849b0a360f247ee849319120c3c5d0404f80d2013c18482e508da11cc14f406980d20dac09f811505ca0c7c296852721520214080413d8e2e0a8a034c1150a5a01a4172804f063e0c240f9800700b601647be879f0ea901a621980cb034a115c07e813f009e11ac2e182e506120454234829d0a4e056406e831f060e17740038f7d00ae10c4669806920ca04f20d2c2e5009e045429683f4807700ec02b413f8a3e045209ec877122a23a41b8821a822b045423782e5063e075c2918115822a11ac09e82e5063e075a09ec2e50a4204f428e8158827b04f40fb82e5009e04542908307027e04f414e81a9037206dc236800908ae20d4027829d036e06a4004836b0372065418482e5041d04fe003807300ea069209ec1150a420b9409e813f007611b402b413f800e3df418f843308ae0a8c236827d01fa08ea09ec04f022a1484172813f035e037406a8057027906be3e782a2827b115c0038f7d060e0c7c18480dd01aa20340d7840120ca04f20d7c00700d2139a09fc11508ae0b9429080071efa0c7c02f845308da04fc0d781f38d4a10d20d7c0dd00ad04fe22b836908020fb409e906526c203f209ec1af12450456172804f06120c1c08a81b9053a06a40db8293027e177409e837f06ba1744299413d9fde106c21a8009085210ac213813500ea184c0f981f7027904fe172800706121484887411585ca013c183830907fa148414a82a30b3a09f417a841b063e10d422d84731ce6492c07e8135095604fc76281fd04d21a4c66a811526d22b6214ac3fd0a420bd4172831f085a0c5c216840705ca0ff429082f508360c7c219829500460e5424a4295809e10cc21680dd080e0b94065829507fa148417a841b063e17742e883e7092b0da40fe84ab04d110b602782e5061210b2203c45b07fb0b9402783f586120a7a1f3c6b32226482a10dd09520ea086c7d641019e860234829404f82020f9c736804e834b15640d243e782020f9c732801123b50f9e06d810087bf02047c241a580ba0c7c41b87670f5e210c41f8f7d1bed068662a8c628003068400081a487933114657830f17950ed68b98156822b30b49808315251e2fb2080c10108da04521c7c0071bd637b465e8f2b17b101966b2806514150d8687383e6822b040408a8473221d045608080d5100e06e40ca845d17622d5c1b58e1321bd0406080852f020211bc2348114862f0f74859430197c6039c6c842a79ac234b45cf8a7f1aca321c128865282030ed408042a1882a12920ebc2f5000e3df46f590b282030404172845708d6075c15382a116ae06540dc827d06d6083e07e831f041e3df411dc3f524a5083e5d88e130e31075e080846b08ae0b94003831f101a3df48328300832306442638e61080d0646738854e82030b940eb8833076a040403a80710962083c8328ebf0ef21e8c0c887b2841f1c9c246872283af075c7328b6504f622941da861d05ca0c7c13e83c908660e3c22d80fd041e0d84255823b11da224486d90d507463d5a11dce65079210cc1c7845b16ca0b9413e80fd041e08ec18b43618c3a106a18bc31f20ca1a4c252836107be0c5a1c7c2e508f60564299838f0ae50a5e22d910e83af075c29682e5053d075e14b81f703ad0a7e003910e852f075c0d481b70a7600840dc82e5053e185c0eb81b9052e162c08785330b9e4822087c5b7021d0a5e21981d7052e0b940dc81a9036e0a7c107853b08ce0c7c1fe853308b610b473d90650d6612944ae92b911da3d5c86a839f21b110b63498491092a372c87543fd89b60ff214fc53b00420c7c07e80f908b6)) (q (ReplayFast.packedGroup 6 0x98428e85411d0a03ac17a81ec81c7149c07189eb1d76038e00080e301e22c645ce89c1043211b447340f181c6496c2e386f10cee125c32140e38a3a038a06acf8d0dde43dc07882b507b203544e29259136d0356248846d01a903c67c686f70c2a123c40a849713ba08244f140e388d2038a077c54723c2071c2b28b0d14e62e4410b8fb881c747ac22b80dd902a037415a83a923de0f6206ec497091e012c4ed854713b903565c98b0f04322372065c987092e307a062ca81191235641c58d5e816731ec8dd8c7880ef28ec24b892e80d30d74004d1110d710006034845b001201a42de82e500020b5c13c81d5059601dc419800904f20b942de82d703aa0b2c81a80f7250e03d406e881880ef0b9400480690b7a000413c82d703aa0b2c81a80f7250e4bb40628dfb0dea110c3aa87670f5e38fc41b406980121484071800905ca01a400082790b7e075481a858301e220cc943832305c20204125810080d301a40718145041601a6236800105ca00242df827901c60754165903502be4a1c28e861b256200b426e8019001a045a027cf3d07d61582004c0e300121cec0274065880a09c2004c009018a115c14b400981c6013c03285bb001209e406580d52562077c071804f00ca16ec00480d504f2032c95881d101ba14b435385dd0a620f9c0f5843308d6106c2594065818a02cc17280c500ca06e400480d501c6013c97680dd041e06a423380cb0cbe065413c80ef221e01a42fb843300ee077c95840778b1a0642034c077035e43f436f8deb02250196034852f0012035423d82e5018a038c02792ed041e002406e80690a4e03bc08880d524a61a9c3318057022a07440e98125234e15ac03240ef80ee20541b8846280cb062415580c7131e019410d88692036103a032c0ef0622019429a41258bc61784109813e822b002421880d501ba038c02786a700ae1784065827925da4ac42c6816903222292088c433001103be6f98cc30622316a034c0e30012031403481251a8d01a602786a70bc6037406580c525da083c37281d68013038c027827905ca452c37a85dd035206e40db80090b76077c165883302290026071804f0dea452c03480c525da083c0dc81b70352177413c8009022a0dac2d0852f0e3220540ca81af0d82180c08881f101de3fcc1de8d56842724142ae4077842601da034c2e5018a038c02786f50372263c6f582f50a6611a423882250956494c034906a842731346f1421188161e82107c8370eaa1ebc3b387f70f52205a105c0c5221d075e21984f68363118c24b934e835f13ac70784cb1bcd064e3388ec2822f11a457e41119a5a123c6b840ef9bce36347f98eda818b0314976800081a7084c1ed40c581de00045bf85e3037209e416b86f505ca064c27b91e50b1a135c08880d3018a009441981170599044607781b900020b5c5bf85e30326479427b852b0a4e1bd413c86b109ae03740658110832703bc0dc800105ae10cc37a4111914a1354889861300ae0a82077c0ef0a3e04420b4c25f0325044600080e302d2115c22e87e705ca116486490df22f243ac0de85a31c220dc461781110f7211320b4c2e501c6000431081af02d2171c37b860b0de243f43f380ef0a5e1c641298259090e075c0d88c8283af125c99489fa8363357c69489bf264e30720b4c7e7219245e40b4854d078106be00080e301aa1bd40ca87e708da437c70a917882d318842e285c70dde43dc6179157131e0c442f7413f8bc207942be413d8a021eb411c40ef81de000407187e705ca171409e8f87131e0aac128845700dd04f62e286210b8e1bdc7c3898f0556182c30a825121de01bc234881504a6101415a412588d214ca08ac6a5001232fc895813c82270aac7c391ff131d0406291873881c70b5c000406982e605a44f6400185ca000402782ed000e3df2000c0e305ca000408980690612036c080828680d3013c176820f03ae04fc08a804f05da083c0718069024a280c0d88940824b05a419793570d0e0494328933308ae35c209fc115041e013c17582ed116a21dc44f81b112450456071800105ca044c172804f05da083c5bc8bfb19960bac46280e3027e19e4328933308ae3252071c2e5009e0bb40038f7d00020bac0d780e31baa04541018e0b24f5038e0d782e5009e0bb40038f7d0002038c6e78c43179206c45508e0b040638cc34186770d0a024c19741b1840a093c34140e385ca013c176800701c506be172804f05da001c8eb8cac822b318c4958be702e60e3487640e38926123469d408f9b96326203bcddd1a9e375c6f192c51b4d01261a0863107460b9a000c04f05d60bb417280490372001c0008def124e331c5f18df50b5e317c28e8deb1e563f2c383870d02d219dc31a8a07237e0c2423a8ab480030124295804901c60b9402782ed000e13f4142804909c20b9418f81b9009e0bb40038f7d04220bd46f5907705d601dc10a80010c8219242a0808f035e3b7438386770da607ec0f48fd7210e080c8f0862321da316a047c00716f231d42d7808e80ef001c7be8115041606c476e870d0c6a0cb4128807684231474024420b800e330c5bc813f0a9216bc74941f39a2e336c1e58cf88363001c5ec838f155a0c4c75441af800e0e3c753891d17b20f1c4ff4077955a25042a58076811f3de42028c86809301241728007009e) (ReplayFast.packedGroup 6 0x72424b89cb0b4e172437790f71396260446689d883af1bc437d914f0cee18d40e141c98256027c0e441c780a2027c095887c82cf075426f412b8002014409581672192451c37886fb213e43ac617914f0cee18d418881c3097626e20b3c12b02ce2c6c4e28c2304de071c2d384571a5d071e8a980bb2271059e0958051228e1bec31a86f10cee453c37785a303ae12440e38167038630520b3c46d02cd075e4df894b1e5e25e20e3caeb17d63c5c05d846d1175059e56b87b910fd059613981648257059c24b80c70256071c70885a70b46432422b89d4838f28140dcc5a3036f0c4414d8ea082cf014424b83731336168c708812b86e204ac234881480a30144194853d06ed033e2028e7f018b16fc0ea854522be0e92028c46d00a2027c38c407785b60754596927d1ee1014603b8051013e17140628469019d03160b380c5247e2a0424b8942818b014431580c48313152c8a2416780a218ac02940cf85b617ec13086cd019e3eec10040cf84c207e402b822d001e090a03bc09f0e3206dc028862b08ae147c06784690c4201dc0c486e880ef467c0b381b914f626c403b41b9a28e1bc487e919f092e4ca449e41b780a218ac22b80cf08d2031459385a701ab171c28f81890de1033e16d8e0480a311b404f871900a2027c067845708d2000406a40d18002014a067c0d124b6171c37890fd229e06dc74081b908d2033a0dcc8e7173a392c4e041b7924228047258bdc81a300047b040cf86e23e92062d1470de20aac7c9805280a3147c04f80d104420c0c297807900a206dc2a291eb00f20c0c13385c7018a0c342e940c58de219dc8a790fd0dee080c29f800106420314067860d0d4231720dbc3030a7e099c2fd834904460cd206ec45d01b906be246935283534a1c03f831f03aa4a948c681e3230e018a078c0010d1903762398cfc80f7177c03d40d1813e037429780f1000203420c4d0fd035103c686f91eb0b8e1bc487e818901e1037604f846900021c648f585c70de243f406e81a983523e4c07841a996362d149948b0a83231a641414189a3d6171c3788001031103c655780f114e106267c9909e81e34ca454040cf8002033c5a240dd85561c648cf805281a3437c155919f213d033e0008b1b265240a2062c91713f22cfc7258bd28167152429b409f8a3a00aa037c4a5019d00ae068802b257a05b463e831122ad00ae234806f0a4e034404f8541061605ac015836b08ae18842e486f10dee1bbc36986070c16185487b86ab018a02cc06e81b9035103766c78d191bd24a346af40b381a218842e486f70c161bbc87b86ab018a18842e486ef21ee1bdc30a806f0616150406880dd1f2246cc2a4824d045e080c36786271cbe02cc0c88d2681bb172437786ab0dee18540c440c58c4206bc92f80dd018a123c67b8dad209635ba062cd8b1b662334660409f80de149c06884b70272000422b86210b921bc437b86d30c1618540db80c50c42172437786ab0dee185430586f10da606247758549013e03c41048626813f027c26886bb0a0a0d5c08ac47f043d031608a80c50373027c6024189a4ce062472f848f03b506de93081af091e33dc6b78dad209636ca0d7cd2b1ac6356c66c904b1aa903766158c53181a372461b406f81ba034429385c513d643ac12a806e81bb11a406e41a99a5e35640098cdc8323306c4668d348313354c69b8dc91a5105a65a6892925ae3182078ca7b18362c546038c808133166404c843481c72c5c50f867b15cd034629580d104c2038c28e85cd0de21b4c8ab8d9b07824af42a684d11c7a044a075c0d902ad038e075852701c603c416d8145a53204fc18d917d024b2cec092413f860a054a075c51d02d1034628e80e302d20c140758541045e08dc12082db04021a4416e80d10eda05447a0824281d705a42e280e3027e05142ef85d90fd203ac27b859909ae10d48b380d901920aba075c0eb0bb20df41bc868909de3a2423d40eb860a03440ab917301d505160a2816901c604fc1828345061a05b66cd91571dee0f020b4c1690002037429385cd0dee185484f89eb22f206f48648c2f0a92168c2b180d325ae084206ec4570c42149c06e8f8682d3149c194846d08ba18842e386f70dde182c30a90f713d645e40de90c90a7a15241588d272012350208ec11d0769051616d80e2827f0b6c3264125a1c61ed2075c2db04020ae409040e381d605b407580e30a4e001c2fd8305208e04fc2478124827f2e6c38e8ba0824b2ee438e8bbe822f2b042498ac481d703ac08b80071f82080c2d485c90de219dc7d392bc822f03ac0718007060a00042d4915b0b9218043788d9b257a02dc33b811324423e3a089d21b235103be58d86f3161503ae29380ef0a82001c0758e8500061604088c261044503be08985a90222171c37b86150de21b4c000846908ae045408b8cdd01de14746ac41178dee185437886d3091e027c28e8db0822b1d346af411381c6044400383050bf61c7423685a90b8e1bbc355845708d2499c0898d3711ca44a46944113891e012c2a5851d1b55044629392610a4e16a42e3846d0dde1aac37b860b12a2115c2348f9b091e36cc6b78cf70a3a412c6d641018a3a2d12015d24f013200aa07bcb0b080a2c6a071c0f7000e038c29380f113d503de00380e30a3a3f0429380f1040645e436789e681e3)))) (q (q (q (ReplayFast.packedGroup 6 0x74e0cd8b490cce18145fc41d18166339467685f521c21f149b58ccc821b3e4c08641c380022bfa0dfc195013d02ce2908ceb016606fc28e8ce2837f339c2668ec719d902ce2908ceb19ce065404f8ce3099a33b42d191470de21bdc70886d30c2a147c67480b319990606005805682db18d4316862f0385053e2e49147029d05a668f8c750622303a0a7c5a51a2505369648ae8826716342cd81e1258d038e39284348157035400340a99e923d342448f1281170bbc5d1407da4da234414b40519faa3c840839000809b11ec290805108f6093c042802b00a211ec099852d009a01f4219841b01c501f62dd807d06161d0c16482cf0e66367c0a8407d8a5a09c403e404d8056014423d81330a5a16ec054843325ba0534026872b0156187a026c4ab0402106c04584a50af2013475f910900fe00b20a6c5bb042614b410d807d840201f48ce8258815300ac028847b015204ce1cb808100fe0c8c12c40a98a5a04ca028c5b900a200ac0ea81eb03ca02a40a6841b08660a7422380931e6905361858743029902a60f5841b03aa053c96e83950151053e0998395057e0536762808a8267106c255808b026615e47a68fe7028b042c82e4133895639647df881b02662ca4476881d136504ce2228f4c80a3075429985bb03d601442ce93030836075421780e3894a0a72054cfdf0965022e255841b01a623b4865408387e6156a028c1d50a6616ec01583a700a2150c20d81d303a208340ef81e503d60a7404180d9004a10cc2528f350baa1acc22385e505760534045832b18f9020e17a843524961ab40a78083015a3b12041c41b01a60a1c85081bf1f510146140912e8057009c29580270a4e0b6c02880270526020c28e802b0c420b6c0ca81bb03e213d43268181016e134c2e3830d0de2453c369828f162e3bec0b480e316890146028802681070b6c01380510526051413e802680a314a423d4027808611a4013404da10a41c486790c3009a42ea021c0270a46020c013813305b603ec7808043063602a41d3404385b6098416480ad014e010c18280d92461010e298910f01be010c028413383ca020a07dc58f0495020e3c8830d004e14c416d852f010502c691f8a64810705b417a84ab044a145a03bc12b221d009e013807705b6020c0ea831b01621a2c04240b1903e03ea013c07705b6020c2df82990bf62e8c28f81d5063608ac09983370caa02c42b380270b62131a013c3ff004d02c603b831b01f602c4016934482670b6c2fd8ba30b7e084c0ea834d0c9a08040ca81c50ebe003402180fb02663b1465b885d1092217c93c8846810701dc14c822b06360c6416d829b04be020c299429f825606c203bc2990bf60b6c11581dd04ce0a7c2df81d500ee2cb493e84c7117a03ea14fc2db03ba0a6e1338532853311ec115c46b05b614b42fa8299049e0e9c881808505360984100822b08363e8214ec4ab05ea0f742bc90ce853714b42a1408580ae02144f7429985b617d40f284ad074d0a5e1fd84c68283050481d81411c463f2214ac5f5025d0a4e2a081b51f82090474c429185ea088a0b4c1691411020e041841105d23bca143c86710c909f629481b084f746d425c8efe84e74aac21a42718b76116c109824f038a1fe484b4269a5ba191200ac015225603ea12fc5df0bc60d32054c30504c2097c05a917d01521b9c8ed415581b2055421a425f84c215d419e4259a4fe47a2129c30506360d1a127c5bb049716642ce861a84770dc48749328843b0a04053821c8473395c8ff423594e2066c585421f86c237442718d1a843b075481a421b80860712075c5a31dad019e03380ea8433090c12082ca80bb01744c94213803e09fc0e892b0842308bc1208200841f453c33b8112822b0d4c08a40d580020352105c5f9267507b65a3832683b70dd492441d7816a10d2097c261022f0c14177834c822702fc99687fa81ab045c8ab8113025e085406a8493091a2e4c0eb8c14825f03542498ac115ae04bc6f241d7a28e1bbc33586f10cee168c18a8f6b0415035608b80d5228e1bbc33586f70c2a1bc433b8113042a075c0f681db172a44b41078c1683b7035408b811303ae07b40ed91470dde19ac3788677042a2f1461f820f862a082e4d88e2d0d4107b68e48d4483af045c06a91470dee18540898215167244b459c8ac5228e1bbc33586f10cee168c56e831504ea075a0edd1470dee185437886d30b461ef2097c49f09262c3a089c11722b648fc089411788d204bc13080d503923a1c12b811702c613a2097c469039217ec06a813f024a05740974125827e049487c411784ae105432e40d5839217e413380d50a7e4cec1fc820b0005035606a811703b616a453281ed247e3dac52441db83b62b4208bc52f09c203547d28211022e147c72291470de219dc2d1820f233e3dac4d88aa8841f2c5c8df9014822f451c378914f022e083c5a44211a28e1bc487e82d1233e290c9318a3a841f138408b916f0926467c51340d58392099c2fc8e8701aa4cec105c22304ae147c95240d5841611a422b8bb101a9082e0e482671d0e0c342fc83210e06151424d82230cba15c488141eda47e2aca0edd23f1469075e71987d30c1e0ab20e4c00100a6071e0d1812b800204ac04f8e950256027c0e3805118fe2c4c4dd914703ae08d20e3c12b013e3a540e3809f0256) (ReplayFast.packedGroup 6 0x10d401ec03d039904d602280591d12135c9a68541036a05ac157845701ea117402b845b1d9a04d40a0c13305a104d62a081b5042101662c981c108b2117402c805700c5016628e80590006149c0fd829080b315041b3404588b601142138435016e09e422b826b05c9013e0248093009d011e0f181a11de20692022c457074e011413f8281008e01640128359269a109c09a8761253a460209ac28121f210cc97a404788ae4d342198157074d0116140827f269a115c022804706f6010412d845b0836055c0958135043e050488c42e788ae116c03b422d83ea08b2172cd470b9a1bc48a7828b22b50b8606482d788ae0e9a099c33d02650b4613185fc85730ae48ad426984d20e42167c1fb09490b362d38a8c8593000404d416982d2075a15fcffd1e36041c7e842b996924af215bce21162d06b673681ac856b3e4c34286df24590ab600082f285570aac37b8615055a22cc45b88b10a920ac61a88564855b149c45688b105561bc487e852f03f2498c45342ab916e451c45a42a785c6000422d846f00990a9608886d4849f093c76e42a38a5a1e3a106c52902e107e646a81f908d63e7a0fcc1f9041a1e3c29389a711b205c446d9147247e1bdc432830b0a7e098c28f860d0a9a234a106c8d9041a05c446d9147099a168c2a486f10dee384436986150a6e2322106c9a711b2138446d91470a9246cc37b86ef0642093430a90f7061a08344678e871172480c14342a1a266451a14ec17301c90a4e1f7867480cf0c2c033428782e20a1c29482970f2a0a74293816d05250a763ca91470de2453c14e809f032a49e43ec828e853b149c0b682a10a3a149c3c7829d029d0a860b6878f060a17ec16d82930a3a0f743e1429d8de2453c14d8c1117d228e4128822b0a3a302214dc1bf16910a5e14b874a853306fc93c42978a4e05b4149851d228e1bdc30a86f10da61e3c1ee851b0ac612e495e8cff1a0219ec53342938f1e30445388d190a3a08143678d12850f05c45c78287171a027c0ca927916a10a1e5be849308d62e0a13ec30512e909ee75a804c84e30b6c366425990ea4af2127c4cb0a961c1c384870b21fa196430a8edb1c360e742b142398b66152c189823884970c5410b423f813644b458b4191906a0642115c54b237108a62348414844f11bc2348d468443065409541f9800203a20f9c6911c5103a6074888283af345c0f990911a3d069658b854d169d052e53e854d14f504ee2a481a481bb1b1411940c19c222c5a04dd257165d02462a487a6811b083c3784011804600440e2408786220c8201ac47101b900c6822824b00620f0c1154031847e3f6404d907d006202440fc9081044200d481e809d0276122412780c0806b3a0c0eb80871f3202340498f2920f600d411484bd044e052a0ebd20703ad052e0a591b683af026c11f81d6849f0f5427d409b81360e6c7418093010e023483d8f991e5200d43568e1f0452098c21e409b813602343768f28813708ac1dc80f3049e117405040918496421421d825920fe07e4840823f1fb20e6c04884ab086e113c1c3809b201902462618091210509661db844b07f60e441b1823f0eb610d204dc695013507e6822824b03f24112127c437201a0eb483f84c10edd07e61f68e83011a3ca41e184150826093c7cc803523260efc0fc424f810e411206fc00101bd08fe822823f04970254841423fa08a4cf4115c08d1e5102461e280911e510896000802b01fd0886822808d1e52040c1e28691010e3e6210bc2050a920be429c862f0afe1c34454420d8a9240b47c841118a4214b42ab82f5022107c6107870683df08dc0fe81fb00c506a62cb858b0222088c943831f035207ec41c41eb8eba43e20d6c0db03590696454870b0c2a06942c341e585b62e8a0f1cdaf091e355a0ecc5ad0a9246b20b0c001162d054e0078994823b40140858fbc819b098406683050239033606682ef04ce054c1cd8161094a09843568b0482c30fc40b092990831054e177826702a60fc40b09299082d058671b81d882a7054c0b082ef03fa3c620a9c16105de054c0fe8f47019b38dc066415382a60584177825d04ce4cbc0f181fd1e9e140c0f28f2883c70e2434b916d012a3d2c0f181ef21061a8c83740cd85de09841fd80cd0ca9054e0b0815305de1aa20b0c2ef03d503360ae8161019a2afa0f5c08d0122416a0a9c30504c2017c1fb865502ba054a0f0c0250d1249320e8c23f1209070e1868556828709b41899210826f116c05040e581ca4c32050c0a1038502ce0df8fb88143028467185270142338c294813719d233b467580b319ca451c37790f70dee18542a58321061a43840a18c671c1a09ec1268e8719c1050e0a18cec82db06d404f4143980202cc87080a119c609bc18881431d9617ac0ca87070e1a19dc31a816d2516465c4d18203049a085c53185410e3d050e0598ce50a9a339a050c0b319ca33b48708c01028602840e88ce881430c4413784cb1dba0d7c99587070e1a12fc87e914f0cee05d40b684e5017e4d04050835507ca120c212849883a302cc67690e11802050c0db852d19d5050e600826f0166138467690e119ca319c0e88ceb0286172493c919f0de21bdc0ca8a6305b619dc30a830303c233a482192f9044107862a5878c83a307842968ce905e2074467341e1980202cc672830314c6)) (q (ReplayFast.packedGroup 6 0x2e62938c3081632cbc54a923f1b49028e4ec84971a6501a60348cfb08d202c2034c0691b7a11cc05c406980d236ec051851f1b61028e0348dbb0b9a1bc487e85271b524ca469e40698172028c1548001166602f428e8da900d20dc469e40bd9b62000459985cd0df618d437b8615017a32940648a9902da36a44d88c3a8147000459985c5177e028c7dc81bf1b5103268778095098902f605c800116661734378914f017a065404f8da903362a6403c9156817b000405e8b32817302c40648dbd00024bbc2e586f1229e2ccc05c8da9013e065405ecb49187502e60008b331202036405c80bd019236f497785cb0de243f469e8f0d2652498c1b681991b6215b428f86d91b76154402540d9819236f400092ef0b961bc487e8b331df2454c0ca8585013e36a473f8d3c81af106c80f40c988d602c68a88da0814702ac6de4069977e11cc6de923f153200146b9900f1b6d00de000803680a309648ad40478b5e3a7a022c6f10b9900de0028026802b11cc0154011800202c4000919f22b50036100818b08f9002601b80630a3e149c13385f902061bac5d181dd060a00240a990070436080412382c305760fa2004c06302063b140af800d05820af41628201002a00442248008801b057c07c801f001a2fc474540378a5a040c29781f700ae00dc348929b053d00e616b8025804a4d340a884570072036c05b845b000a011418f820b008e15046a380d50b9a1bdc30a80511ca64af2028c23f167d01169a68045008e177c1308348808f00e4012934d084e055406d80c900a201a4130804680d31d142a9405188b200e4105843308b61d140284047800a4d3421385bd10120a0c0c28c02808b10cc22b934d08b21174012842702aa015c06d80b708b6001415680071efa42ac7a1804507460e7c857869d215901160fc8c751a3e34145c68143161100e622d802508ba1164002842708ae10cc01c82ad000e3df406b40398b1607cc01c841f07ae000a01cc3bb049204e41c084510896447c22f82f7095e24e434e863f07a204b421f402588b60014012845704c2001c6a34025a69a00140228149007200940238007063e01a47be8eac80d3016c02280d90192154c2de80db029200142138809050606149ae404783ba097c06e4025804a016c22c804700a304c429940478866011201cc45d000a0ab4022814904c208b422e8005055a01140a48261269a1b141a485df03ea3ba2012c263008a14fc0a4934d046e032401c82330146001418e805108ba17c415685d9032a0c7406c80c900b6009406d8123000e080c82482451efa489c02390b280a344140f58002808b0114028802100d2028e2fc82650f9101a6213843500a20d641bc802108b2116c22b80050a661174959810f05f901663ef8dc280a31164213843508b6115c22e800500ce0dfc29381b508364acc04f8057043e242c024c19300a101160028459269a116c003845d055a115c95981570d223b144854039830608da002c459000a07d421385c1008a0164002804908ba00e40348e8908b600241b284c9032a4d340fb81df0a661a6c16584a5061a05c438881d703c502060fa80398072018a03bc5d903c9012600281b3084e01140248e010b82001422e8059269a0dfc21a82e1058e389406f4049800a07dc0fa8062800b117422c8004807b090c7984005807a001402c934d084e01242ed843503de01dc1ad8003250e06a428f92cc80ef176c13082370d220462024c005084e10d4022803d1c0201641bf8041269a115c22d815700ed00f69a68045000a016422d84270a6614fc131822f046e1a4401e8063086a0b6c1ad80030ce606a201ec5c1084e3a240c784df06ba10d2002c05908b6001429f853303aa00f402c8005084e01142ed8e0108ae116c7ef80491d1214fc2068081006e07fc0c0821d0a11020620d8081059e07ec03787250379020602e872500ed00f602c800508b600f2024c427008a016400285db08b6445401ec53f0a6500169a68005001e00f2002c059008a170421380051d12028c024818b02cd01260518049269a05ac01280c905cd012607080490b82011416980051d12028c9a6842709ba063c1c9822f010201fc099832281c301242e0804505a60014744856701464d3422b805908b6109c58181630bca0cd42fe80ed031e0382076c51f09bd028e02280051d1201249a685c100460d9458185e50146159c169833502c6090c070d19d1e61028e002804500923a2422b845b269a179412081411e610016024934d00ae10cc22b82a9086e0d0c1dd82f700660014011834f039a471412480ed014618a4289817702f20d2c1208398800b018c21380e1000a443400181630909001603185c1084e115472a911f0006387415980052335038617b80630b820aa421b84f901c2115488f8003056646541a5824902ee073a070c5930b82112c8868003056618e428c404988660b5c06c8057026a07ec07a845705ae03642138451269a015c09a86c301c205ac05b805908b601140248003009f18248cd4049835a081c88285330aee0b6c0248d470b9a1bc48a7804f03f24c2405f915a809301240fc92f302d2078a09ac0f5269a05ac02c845b008a109c03182070a66098c108405980b2115c9a6813508b63b3416d85270bf904d6295804500b23a2426c8541269a109c0da813506fa) (ReplayFast.packedGroup 6 0xdc428f8db9080a3c0c6da40d1802a34ec0508da70d821b7499481e30a3e36e41048db4815f02bc0218d46815f34ec0508da706e200045988a9703363d9c61c40a19b6a02842938db88143028428e81e3006634ec6a3802508d201a46b88015002647f43cd40a180662a5c2938db9187201a46da8001166209bc10b824b061a0c445de8ca305b64a646a34033814200cc057846d10a102be24b8033014211b446e4033814200cc021c469002900ce05781b10066034405d80a1096e4bc41108ef8806700cc05789e10002253c28e81c713b100ce05780db138e27844ed803305520e0c05084b725e2172c37b860b0de2453c87e8001129e010c4ec84cb1cfe21b40bf81cb0ade192a021c52713be004c4ee40338002253c021803281b7115c05040af88d60282052c4cd1dcd028e05c8c3681434d6c971404381662592019c1c90145005609d8014805f00040154015806614840578157005e010c00a80330002284c296878f054a2ba40a680a4805f010c01980db01ba00bc292817108e607e409b84cb062a09b42d5933302fa19b430c914f0cee4c443868feb1c96108c70c81990a9a079a017c0db01ba0c543c7802f0e121944019845b01424ccc23981f881bb010c019931b0fc203743c7854b09f21dcc18580150066038479f40db81da010c01980db147228940868a4b01ea11ac8b540f5802a00cc07a827c821b010c06d8a390622029207ac54b0abe13e401985dd1cfa4a5408693351495036e2a5855f09f2005406d881506161794070c2f522e1036e01985f3037a00cc2fa85f30bc21dcc086876a814b152c1af80932425010e05280dd0f1e010c01982870f32066c135826f16a216ec171813c814b0004932404788d6456a021c0db008605c426580010b5600cc07a878f0a9648340708ad508b63864280932b04ea011c0508707033a065c0ba80a5084243f476d83e50d1d03d6000803308e607e4096920d15d1036e01982390545005609d80010e9200540aa85e30066176c06d817123821e3c2ef8ecd01ea057c249816714da299c230846d050e02840a781f882cf03d42f185db01b605c401991c10f1e0944143903908d610e20afc0f50bc6177c2ed80db02e23b3401991c10f1e335c530825120720a1a07ac5e30066176c06d817123821e3c2ef8ecd14e2346412880f52112304207ac28701b700cc151815f01ea29c400a8c7700660ad406d40f5802a03d463280f502be29840cd8cd7220e2ffa086c31103e249da07ac0330546059c249815f006614840b480f50a96043207ac0f5006505a698a803282cf124c00a803308d631aa0afc13b087204ec890813b02be059c66885e30066176c3ce878f08b6028482884730e1a07e431a8173214e1dca0b3c15f09c204ec24987d50bc600cc2ed879d0f1e0a1422d80a108e607e40a78b8305c601320a7c0e7029d057e00a8154829f480c94086fe802b0054933413b88d600ca07ac46b19fd005600a80ec81bb14b40194015802a055a021c52900650056019820d002a010c00b80330a422e1c58385af04da39ac09d81c314d5010e270855f0066010c18685570a85010e2d5813a802b005401982df002e205422d85410bbe176c097833b0fd2010a00ac033002e176c22d80dd0eae005206ec0dd0066148416f845b21c214a40b880ed0aaa005c2f185df01ea1dfc0cd8b1715aa1f1436988a281eb00cc29481710a42005c6878c0907c62c1a076c2a300650376019820d002e2c2c68c8c1107c629c206dc46b1a0d00ce3ca800101ea057c0b880ab0b9a1bc487e80db056e2c2c58b8e810066173437890fd0dde43dc37b86150da6115c0508169029e1e3a06dc79502be05c405585cd0dde43dc37b86150de21b4c33b914f21fa03d4786819f02ce071c0768025061611b405081f901b603743c7816918e2044c60541699d0215248f981d903b503b63ca815f02e2059c2d1923f0b9a1bc487e86ef14da3a04266836b09fe03b20b3c1711e1a065409581710b9a1bc487e8d191d020dac26680011e1a08d48a786ef004a452405085a70e8e30420afc79502be1384059828682bf149c3c78001162e0a8458540f581ea0a5c0b840f58f2a02ac00084390e9203d43c7851f015e26c43b940f58f2a173437890fd1d020dac26680010e921bdc30a86ef09c2004407a80050142169c27f877281eb03d4533833f14c1055e66e848f00d10556632848f18d1054e34892df02ad053e06d846d03f1044e18881128187014c7dc80c282934af49998d7482871734378914f028308845a4411781aa437a066c0cd022d04267b2902f021241a2035c06b19dd04d61478b49130602ec45741339a4e123c6b5413188d62e146bb412d85e20022090c5cd04561bdc30a80972369043e2ce826b051903e612891b3162d03be0778afa81eb05c40088a7081db28e40008c0f02e230448cf8ad481c32c2c18a8ad481bf3b14090925281bb036c3c7923f05b6037c0d180dc81bf29b41508a7081bb0cec09540db8a3e053c37790f70002036c5858b17160e418422b80a109462c0206dc0db01ba17dc081819b0256037c53589b11471037e29f933b04c6069c02b83f900c6000c16d883a81b73c340008b0b228e036c37840dd8002065428f80db0de2053a06dd0fd229e0adc7108b491815036624f84a3174902f65289205151d))) (q (q (ReplayFast.packedGroup 6 0xcec061830502a601ec1df853f07f22b2c242803302c612ba03dc5fb03ca0c141308e87004a030c0a98441082a3a1432e807b0969030e2fd812e817b165c8ac8e908173023c63c40b398c62d3c6f18ab907c637ca052c19b1c99028e59280bb13a502862e686f70c2a4a2404b871281232aa45588121156500fe0fb8062800f000400380a1032a030a003c04702da011c0008007012200fc58b85cd0dee185405180f725120402051c00123663b8c126818d22b500fe0508007032a3e5405b8305007e464c94d40918122000405081950136496c2e486f1229e2d245b080910002026c05980468143027c02340918a4e011a047c48f006501a684c80f0808f011c0034065894600ca023c0d500661f8c023805901aa451c03280330dde1aac22b848f1a4a44a4470406581aa2ed202cc0d520f1011e023832500d1011e0238117008e035485a804701aa168c02c87fd0066172c37786ab00862f044819129004a35d202cc04701aa016400a804701aa01940488d4b0122124c6e0404780d2023c8a386f10bf60c0c02380d504c23a1c18682570e060c84107849b1892131c2a684150a3e311a047c069008e035400a808f1bc2354406a8bd30b5217243788303080a1e141268e87061a083c627408f9bbe0efc70285d30066095c8d18d51079607fc1e64069808e035409581951f723a72023c01701aa2fd2021c48d0067011c021845b00660c1404780b90206029402180a10916028c00b801500d22ecc6b380e7017a10140968d9c817b02e40508043014a005c178812d01ad01a603480a1095602e405180a5002e00540218403017a034425082f1025a106c86540d1808614a46b440bd8146029400a840300d202e4021801706e202f4290812d02621dd46b740bd8146029400a804300d20284255808f094208ec05e8521176d02f60198305011e02e408180430916464205cc04308e602e2051c04308d6028a058c4a50029028e021845b08e6023c5c98c151a622374690847900d1023e0218521011e02841e0408f8086011c16f852d0a520004019808f1b4a204c5978c370146044414a833b054d028e0e98a94811f010c22d8047008614a42fa80a500020054034808f163a30946b4826f049e1e6418682711505023e034854b008614a405280152246023c23590590ed1023e02180470a5a14a429080010066202c6cb933508ee39f40134047808e034464580430a5a32840478c9d014a00542358c99224601a2047c521008502361bc837d0d11011e000808d008e010a046c08d08e6010a046c08f017202c4051817300d2066c33280bd011a30da05ec0a3011e0ad405840a381620284047819b00d202346ce82510fea4af2047c0bd006600940508033017a0c2c71280a30086036c04791c7011e02e40b980690942200c919408f814202e41948d6701ca2ecc047826d14f21944343832f01260cb2072c0a3014200cc05e830b1c4a010c06dc2e308de0a9c031806700ad02f6050806906522a3c05e80d11506039451f40d188b6010a05cc8dd0086124c23588f8816302840519078814b11bc02140a38a52010a050c46b00850236296804380d202840518043233e036a021c0a50a4e028c02180b1040a02840468c9b00023c7c59540b181720292051c0a50abe034405180d1006602c418580a10b9a1bc433b914f011a036c5a48195013e044c64d40db81a2000405285271655034600080430142173437890fd01a203b4587926301b503b602180a10b9a1bc487e8e8106d6133437785a309fd034602180a10b9a1bc487e8c1524c6005423492bc816328fc0468a5103720282021c0430a4e0292021cda30142029428f85cd0de243f40588d371b564ca402140b1816202842d181b7257902c60468c9e814b0284052816d016203440008b2a81a3028403485a30162173437b86150de21b4c0688001165e1ef458740d182c202c601980a506160854050808d0b9a1bc43698677229e43f437780690b4602c46508db31b4a3c342668e81033e0dac69c914902260dbc1f081650b1102c60588c35011a028403480b117de09548d940b1814201a42d1808d0066029418585cd0dee185437886d30cee453c0898c9b193e1ef463d40a58142023405880ed014a03445288a9300d215240438a3e81a30284046923f193603446d140a581ea01a405880a10b9a1bc48a780ed169230d48d980a10b9a1bc48a780ed16920a140588a3f04a2029207ac1bf014103b605880a1011a00045778b171432034612891b300d102c60588001165d02c60508285016206fc05085cd0de2453c06840e199e23a8206dc01508d2456a068cb49186d02960468aef16922fba046c0d1014a41e406d826101a202946188001165602840348033060a3a1c186808d228d036e06880a51862000459580a100d200cc1828a9101b6368a052c0a10066035416d80a50bf60cec1298124814b00048ad92bd01a202842e686f121fa1bbc03485a31b36029416c40dd8eda00da068c0d1014200cc0b684e1000201a41828527165e2a546d980a301b7451c37886771e2e4cb47c740d1814201a400080d1013e065495e927922b5034605080690066000418285fb0e3a2c5c14c8c34815f0dc402140a180d202bc113801501a2180c06d80a103c5036e01980251ae2141c6da40a1844e34ec0508da7002a) (ReplayFast.packedGroup 6 0x115c04d8b1700262baa011c09f02da00040c380988027173437b86150c16005428e8023002600a2011c5cd0de2453c0008030802300142e686ef21ee1bc433b852b001e00042348eb10022329c8ad8055216900460028010803700cc00285cd0dde43dc3788677001e00042478c7f18322c4c02a8d50800b001400d800f20f1006e00280098b9a1bc48a78001013e065415c400580460004234846d08ae00240158e370009002616d8595010a018a002c45708da11a401185cd0de2453c16d8005000204ac0ca801f0012006c01f802a803704ac000801b001601d40c081c5082a09a427a806e8047001c23480070a560162002c00f000a001c0b684591762008c013807b0b961bbc87b866b0ef600f40128045216a2d047514045801e1cc201ec00f0d9605245e04027800a001c22c8bb1000204ac0ca846900a1008e0028471000d00160138195025609840138195000a0b740b680231e8242e2013c00500f21734378914f00020ae2002c16d000a0004007803d032a009c3d2877124f220a2013c005000201dc013403d85b60c0c130800100ba009c2ed858b0b2e08bc10982188073173437b86fb0c2a18d40644037806e337c24b8959129249dc4a34037962a2c6c56b927715d500d62e686f1229e2d240654025801e2e0200fc5c505562d240744011801e124c85a8eb1261e31fa007c08f0022138401280d50b9a1bc487e914f03920b54027800f003e008c0ca84ed1c4217fc15b836b0fe216fc087804680470984027805d006e1db401e808a803f003c0e480250b9a1bc487e8011085210ac130801f00ba019c233401f832a1cac71087f0801f009406a81c90022138401a858f0046007c00d800f009e00dc16d81e122ca42e201ac01b004a00440e4804f01aa138401b84710d3200d2012c1c90156004418580250b9a1bc487e914f00721674135827900960114740836b086a02dc05f8aeb227e2c6a025cad7183a0a2c8928e808073012c01285cd0072000425b86f10da643f4008830b0272011474085491dd6045492440398dde43dc37886d3002200e4012809d010e320a025cd5f0b9a1bc487e8e21032a1b5c58d85cd0de243f4740836b099a308c2e686f10dde004401c84ff0b4e34ba023c0e30b3d0096025801100a60094023851f0122322463c8c81228e1bbc87b8c830066128c2f44091809e082a023c01100a6009402584e10fe632146b180d5009e01ec023830d04c20372029c001018e050c029404b8122012c6114091809602446b1851f13623562048c04b00022c6a025d1470dde43dc37890fd002200e40258087099a3a04710836b032a04ac0d692bd0b4613fc8ad40879a52350c9868c1c8097451c37d86350096307467890a68097451c37790f70de219dc8a790fd00223a04710836b032a04ac0d6804b077e147c0198595086a3c1405b8c1b017e2c52025cc1f00aa026a023cd2b1dbe3512022c5cd0de219dc8a78c1d162e320c0898d5e8063306c5a48b148023011406a80310022011c00082db0b9a1bc48a792cb162e05045214047800200442e686f11f262c5a008c04501aa173437890fd1c420654315803105b60024023801102561ff443540478062011413380d505b6173437890fd1c420654326812a8063011c2e686f121fa1bbc000803101362adc2d1804b099a3a041b584ff1489012e0238ab10063011c0258ab30062290a025c0470b9a1bdc30a80870096158c04a86f1229e43f437784cd1d0215241b58a49017e02dc27f811f0599021e02384f901420242025c095008a035416d80470b9a1bc48a790fd009602fc05b8031155e2acc0ea8e8106d610d404b846d08ae165407d4031812a011406a85cd0de2453c5a4819f008e02fc16d867721fa1bbc15485a3010e02bc0188090815f173437886d3013b1524775924908fe00ca025c0471492012c521403183aa00c472786d1013a04a204bcaa308122a0204ac001008e287c1508b168097025c8d94047808a03542e686f10da619dc87e8f93008e012c00082db162e0adc74085490a8e06740cb8b4503aa00c457386a30fca081432583e106a6479c28983cf04ee049c17f404b8b9a1bc47c982c8808f17343788f930592173437b8615056101160258011008a48fc0234055a682030c7c5404b80aa294c02a8a4d008a01540008a11146e02ac2e686f10dee181c87e8a5b1362115c057846914ae03ac2728015018a012a02ac5cd0df618d437b8615008a015455b8255066602542b44087899e1a043a34055808a173437d86350b4603845228055066602543c24055808a173437d863501c2095452240458a3e01140438032808b01140088f9300a9021e068848f01822a0451d814b010d030602a923f146e147c4d88a5680ab0004236851f01d2033c0608aeb00aa2bd2067cb1b168a015605780548183033c23485a3002a0dc406040cf95ae05bc75040478002173437b86150136011c50f846901dd011e02385cd0de2026c37b86150c0e43f42d1812108d2005406d80e515d62bd402580af019d031620280c481cb173437d863504aa465a06dca0f15a61bcc56b40d780021734378914f04420ae2023c4e108d2011a068c48d14ed030e2408032809f013c2ec81ff1745013e03180c30006098402740c38672046203dc4690bf607941308e8704ae098474385fb03ca)) (q (ReplayFast.packedGroup 6 0xa601680288083106c0024029808600a201fc02f0056106c0698004807b1a4428781fd01123f6a009c0131e8500ee24e84a31a9100260048094800716ec0014039801202e201bc009196100d62eb80028053002465740239b06127c6ba4005800611cc001800f08d600cc00280290045001682d802b006a3d2c081810b13523f9421980a7016247342288453015a001201ac00308de040c01a809d25be3f9201ac00308b6000c0818eb308d611bc0c088210a520a9a018c085250500be2398002805b11ac001402b8a62000a012c025028a3d3200bc4a3093e2722004c033000611ac00481ae801b14a40014009800617d4182846f08e60024348806b03fa015c96f8061016a46c2004c0030a5a11bc235841b000600ac007846f001a175c29085d10012005c058931d072900ae00185d7001211cc0078e37005d0026001800d08de11cc2ca800908690036001830508de11cc00689750bae00ec031400d8006148400785d10bae176c18284331c8e10bc2378473005e00ec01587cd001900ae001800f08e6176c18284331c8e00bc27985d1085e11bc00b8069036620c2006c0030bea0032014c02911ee2432014c4a3093e23ba013c5210005006e2968002800f020425181088007000c00380328007000c00d808f0061006e019801b001e123c01a8311004d006e047801a804f00a42d6802700ca17b2014c0652661009e38686350126429a012cfe7005a3afa011c4ab2195000e001803c800b0014019401f800a0056054808b218640fc24490be802742ac04690ac80233d0c0088087011601fc855857b215900468298f4320ca042c1188fe0801f116c22b803c800b0264863400388da027c0078003000a193416d8e870cba095c114400f800a193416d8e8700061974182807915961a6a004d2df00c5000e2358001000a126c00982db008e000c743830d00f2048c004800f004e450c01440098012142c330801f21fe0042009c00508d61934023400980ce0a2a002c46b000a07ec133825d008e01e494c812302ba0024193400588ae07ec002826104ce000423580510bf611a42638415117a01d403781fd00c600bc112825720ca4c7c75f85e70a3a0172002c00508d609741338013007e005401181fb219a14ac0fe84f31e9e021c85e402384ce07ec29581fd09e60a4c7a790bd011a431200ac46b1c5e33d402340139866020c32e400588d6013c133824d0002001426584570026003c04d8015006e1b8432c8e1b08d20202009c26104ce0934000846b0006008c01286671fd202fc00940258c0a18545fc91fb0095008e0528024802b003c8fd809a801317ec066807b1c6e0b6c326865507ee12a4017858b00da27948cc80bc800702dc2fd846b000600e404f929b060a05440048ef30d5a10d42ca80b5047a056c7b64009800602dc04f846b060a054494d80390fd61ab421a4003816e11ac0018469008e11ac22b929b060a11b43488151015a014a001c46908ae17ec1778049098e0b6c0bd85fb0092131c23580b705de0144234800108ae000c21a858f0b2a167401988d1001202440ff807c801310d42ce84570bf6131c2c7859511a200cc2cc840108d6015420a83f303f607a47438519061a013c9958007891e008a001c2db00920bbc23580510bf6131c05b842f06d610042348457117a000c00485910b8614742068005000e3a0401986c90c2200542478107023a00ac2a48022801317ec2638469117a000c0008009032213cc67a809e801311ac217836b00a2000405b84570b3e0d742778007000a3adc740803300821b0494d90f7008a01640ec800881230164251800880fb042403e8f0f020a3c8a03ec0b7011a042c15f404985de115c02482db107901262fd80b705de11ac02884c308d2115c05084350b1e16542ce807d03fe012405182bf010e024478e40a38216041478480911e15028605b809f2536010403d9192813f11ac0234009801e02ec004409da03e041482d4099a1961224820400387a607b400140978eca315a04ac3df083100561d5801481230e7400a408d873e0052045c3a10029021e1d18014810b102c00a408187060052037c07f00dd01e603d813e80ef0fbc1d9406f80ea0742035c3c50109019e137826d002100e6048830304ca17e429f803906624b0c03582228073024401c40619daa3db2002c00500c1017600280b280b300140514055800a0562029c00501bd01460029252809f00140f1404b800a48e2023c005036101160028b4a807f00146f5403d800a351a01cc005221d00de0028b24806b00146964031800a321a015c0051ac100a60028ae4804f00145674025800a2ae2011c0051ac9007e0028c62803700146104013800a291a008c00516c5003e0028b4e801300145054007a4a20016004801b000e04ac00781950b9a1bc48a7800108ae11a4236851d002a007c002829b006a04d41478289017616144bd8189131500162e686ef21ee001c0028001006e026a007c0d7000f001c004c5270035001e019800f000e1fb40b6848f000a1edc3f980390eb1001e019801b0046027c0dd81ab08ce06540b68011000e1734378914f0002123c004846d002600942df8027053600c460e8f051845009e002800101362bac50a80f916350096040859e8027027c0ca816d0022001c2e686f1229e0014000808d021e) (q (ReplayFast.packedGroup 4 0x1c27080090006000410984ab009a00cc02d800b0032007402f81811d2e0052006c59500d6018a003c00d0056001c4788729122e240c2508009000212ac13d4007800e006c0184007802200240018001042612ac0198007009a3ad401d8022800f002c00c801d00e201cc03a81810ffe3a5c7478006802304cc6df80371bb2243c14e8c468013006c007802f001203fc01588bd001203f401080ff00fe00ac1c890111bfe004471c801f0065004600780090056046a004c02d007e00ac0078029005a004c01984ab0022417425180d900720c4c00d800920a50046007802f00560044009933d005200b4079803309561a440128f7f1f6a40840a38017003625741394025805e0044009933d0056041401e4013805e00ac008869103fa3e82008c02f0056003c01480271d8a10cc8c18013000a02c40438dfd072e385c7a68f4f04ae179c00840138036003c0138077005e00ac7628433005200b44ae91cf0012020c95c8013263e179c01240298056010c0148027005a35240238173008210dc0408045003635245f28085000a01dc82b4041805a00ac00d800f008100c66a4841b00620012020cd490082364a023c02d007f006c01f404581ce3fea021c043004e00bc48f40438052009c0168bdb0086003c0994043812e3522020c0850081) (ReplayFast.packedGroup 0 0x35005a009c007802f0056006c20d800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30281 : (runProg 6 (evenMask 217) (s30281,get4 s30281 0) p30281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s30281 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4602,(R Z7197 u80 80),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),(R Z5051 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,(R Z5523 u93 93),Z2030,Z2030⟩,⟨Z3318,Z5976,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),Z4790,(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5267 u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2299 46),(R Z5603 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3613,Z6408,Z3613,Z3613⟩⟩,⟨⟨Z545,(R (R Z4882 u109 109) u127 127),Z545,Z545⟩,⟨(R u126 Z1539 126),(R Z5355 u109 109),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2631,(R Z5689 u117 117),Z2631,Z2631⟩,⟨Z3875,Z6751,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z840 65),(R Z4973 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5446 u109 109),Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z5804,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4334,Z6920,Z4334,Z4334⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4666,(R Z7254 u28 28),(R u65 Z32 65)⟩,⟨Z1105,(R Z5208 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R (R Z5540 u93 93) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3415,Z6060,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z396 1),(R Z4812 u127 127),(R Z7692 u28 28),(R u1 Z396 1)⟩,⟨(R Z1337 u122 122),Z5296,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2407,(R Z5629 u109 109),Z2407,Z2407⟩,⟨Z3663,Z6500,Z3663,Z3663⟩⟩,⟨⟨(R Z593 u80 80),(R Z4898 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5384,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5717 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4018 u109 109),(R Z6788 u80 80),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4991 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1825,(R (R Z5463 u102 102) u127 127),Z1825,Z1825⟩,⟨Z3018,(R (R Z5822 u109 109) u127 127),Z3018,Z3018⟩,⟨(R Z4394 u93 93),(R Z6982 u28 28),(R Z4394 u93 93),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4730 u127 127),(R Z7357 u28 28),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z5228 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),(R Z5569 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3488,Z6212,Z3488,Z3488⟩⟩,⟨⟨(R Z462 u42 42),Z4833,(R Z7749 u28 28),(R Z462 u42 42)⟩,⟨Z1384,(R Z5316 u102 102),Z1384,Z1384⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5647 u117 117),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3775,Z6632,Z3775,Z3775⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨Z1650,(R Z5408 u117 117),Z1650,Z1650⟩,⟨(R u126 Z2816 126),(R Z5733 u102 102),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4080 u102 102),Z6838,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩,⟨⟨Z909,(R Z5009 u102 102),Z909,Z909⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5488,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z3060 121),(R Z5839 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R Z4456 u117 117),(R Z7058 u28 28),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z4768,(R Z7461 u80 80),Z247⟩,⟨(R u84 Z1219 84),(R Z5247 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2274 108),(R (R Z5585 u93 93) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3563,(R Z6296 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z493,(R Z4853 u102 102),Z7824,Z493⟩,⟨(R u84 Z1428 84),(R Z5335 u93 93),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,Z5673,Z2560,Z2560⟩,⟨Z3828,Z6723,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z749 71),(R Z4955 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5428 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2888,(R Z5750 u102 102),Z2888,Z2888⟩,⟨(R Z4240 u117 117),Z6862,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5034 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z1929 46),(R (R Z5505 u117 117) u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3203 126),(R Z5861 u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨Z4506,(R Z7128 u28 28),Z4506,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4624 u109 109),Z7204,(R u65 Z19 65)⟩,⟨(R (R Z1046 u5 5) u23 23),(R Z5055 u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2044,(R Z5527 u93 93),Z2044,Z2044⟩,⟨Z3322,(R Z5992 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R Z4795 u117 117),Z7615,(R u8 (R u7 Z337 7) 8)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5281 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R (R Z5607 u102 102) u127 127),Z2310,Z2310⟩,⟨Z3617,Z6432,Z3617,Z3617⟩⟩,⟨⟨Z551,Z4886,Z551,Z551⟩,⟨(R u126 Z1545 126),Z5361,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2637 u52 52),Z5695,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3883,Z6756,Z3883,Z3883⟩⟩,⟨⟨(R u65 Z849 65),(R Z4977 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5450 u117 117),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5810 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4350,Z6925,Z4350,Z4350⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4692 u127 127),Z7265,(R u1 Z37 1)⟩,⟨Z1118,Z5213,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5555 u93 93) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3424,Z6084,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4818 u93 93) u109 109),Z7713,(R u65 Z418 65)⟩,⟨Z1341,(R Z5303 u117 117),Z1341,Z1341⟩,⟨Z2432,(R Z5634 u117 117),Z2432,Z2432⟩,⟨Z3697,Z6524,Z3697,Z3697⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4902 u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1606,(R Z5390 u109 109),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5721 u102 102) u117 117),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4028,(R Z6808 u28 28),Z4028,Z4028⟩⟩,⟨⟨(R u84 Z892 84),Z4996,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5476,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z3022 57),(R (R Z5827 u109 109) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z6996 u28 28),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4737 u93 93),(R Z7420 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5234 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2219 108),(R (R Z5573 u93 93) u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3498,(R Z6236 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u106 Z473 106),(R Z4838 u102 102),(R Z7756 u28 28),(R u106 Z473 106)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2507,(R Z5651 u127 127),Z2507,Z2507⟩,⟨Z3782,Z6656,Z3782,Z3782⟩⟩,⟨⟨Z683,Z4939,Z683,Z683⟩,⟨(R Z1656 u80 80),(R (R Z5414 u117 117) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2827,(R (R Z5737 u102 102) u127 127),Z2827,Z2827⟩,⟨Z4098,(R Z6842 u28 28),Z4098,Z4098⟩⟩,⟨⟨Z932,Z5022,Z932,Z932⟩,⟨Z1876,Z5492,Z1876,Z1876⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5845,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4470 u102 102),Z7063,(R Z4470 u102 102),(R Z4470 u102 102)⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4775,(R Z7471 u80 80),(R Z294 u72 72)⟩,⟨(R Z1232 u72 72),Z5252,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5590 u109 109),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3570,(R (R Z6312 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4857 u102 102),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1433,Z5340,Z1433,Z1433⟩,⟨(R (R Z2584 u52 52) u58 58),Z5677,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3833,(R Z6733 u80 80),Z3833,Z3833⟩⟩,⟨⟨Z770,Z4960,Z770,Z770⟩,⟨Z1706,(R Z5432 u102 102),Z1706,Z1706⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5790 u109 109),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4254,Z6877,Z4254,Z4254⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5038 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z1942 46),(R Z5509 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z5865 u117 117) u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4524 u102 102) u109 109),Z7145,(R (R Z4524 u102 102) u109 109),(R (R Z4524 u102 102) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4636 u109 109) u117 117),Z7227,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5195,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2064,(R (R Z5531 u93 93) u127 127),Z2064,Z2064⟩,⟨Z3331,Z6008,Z3331,Z3331⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z4800,(R Z7649 u28 28),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1317,(R Z5286 u109 109),Z1317,Z1317⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5621 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3635,(R Z6456 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4890 u117 117),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1557,(R Z5366 u102 102),Z1557,Z1557⟩,⟨(R u116 Z2645 116),Z5699,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3982,(R Z6764 u80 80),Z3982,Z3982⟩⟩,⟨⟨(R u65 Z856 65),Z4982,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,(R Z5455 u102 102),Z1813,Z1813⟩,⟨(R u121 Z2957 121),Z5814,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4366 u127 127),(R Z6937 u80 80),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4706 u127 127),(R Z7295 u80 80),(R u1 Z44 1)⟩,⟨Z1125,Z5219,Z1125,Z1125⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5560 u93 93) u109 109),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3434,Z6136,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u93 93) u117 117),(R Z7738 u28 28),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5307 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5638,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3742,(R Z6548 u28 28),Z3742,Z3742⟩⟩,⟨⟨Z626,Z4925,Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5395 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5725 u102 102) u109 109),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z4042,Z6818,Z4042,Z4042⟩⟩,⟨⟨(R u84 Z901 84),Z5000,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 Z1847 116),(R Z5480 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3032 57),(R (R Z5831 u109 109) u127 127),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4418 u93 93) u127 127),Z7015,(R (R Z4418 u93 93) u127 127),(R (R Z4418 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z4743 u109 109),(R Z7438 u80 80),Z141⟩,⟨Z1197,(R Z5239 u109 109),Z1197,Z1197⟩,⟨(R u108 Z2224 108),(R (R Z5577 u93 93) u117 117),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3505,Z6252,Z3505,Z3505⟩⟩,⟨⟨(R u106 Z479 106),Z4843,Z7769,(R u106 Z479 106)⟩,⟨Z1392,(R Z5326 u127 127),Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R Z5656 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,Z6688,Z3789,Z3789⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4945,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5419 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2851 u23 23) u39 39),(R (R Z5742 u102 102) u127 127),(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩,⟨Z4112,Z6848,Z4112,Z4112⟩⟩,⟨⟨(R u84 Z945 84),Z5026,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5496,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z5850,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,⟨(R Z4484 u109 109),(R Z7074 u80 80),(R Z4484 u109 109),(R Z4484 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4779,(R Z7528 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5257 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5594 u117 117),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3578,(R Z6332 u80 80),Z3578,Z3578⟩⟩,⟨⟨Z525,Z4870,Z525,Z525⟩,⟨(R u84 Z1438 84),Z5345,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2596,(R Z5681 u109 109),Z2596,Z2596⟩,⟨Z3859,Z6740,Z3859,Z3859⟩⟩,⟨⟨(R u8 Z776 8),Z4964,(R u8 Z776 8),(R u8 Z776 8)⟩,⟨Z1724,Z5437,Z1724,Z1724⟩,⟨(R u116 Z2916 116),(R Z5794 u109 109),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4292,(R Z6891 u28 28),Z4292,Z4292⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5042,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2012 71),(R Z5514 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3301 126),(R (R Z5870 u117 117) u127 127),(R u126 Z3301 126),(R u126 Z3301 126)⟩,⟨(R (R Z4540 u102 102) u117 117),Z7155,(R (R Z4540 u102 102) u117 117),(R (R Z4540 u102 102) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4646 u109 109) u127 127),(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨Z1079,(R Z5200 u109 109),Z1079,Z1079⟩,⟨(R Z2081 u72 72),(R (R Z5536 u93 93) u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3339,Z6040,Z3339,Z3339⟩⟩,⟨⟨Z387,Z4808,Z7659,Z387⟩,⟨Z1326,(R (R Z5291 u109 109) u127 127),Z1326,Z1326⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5625 u109 109),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3653,Z6476,Z3653,Z3653⟩⟩,⟨⟨Z580,(R Z4894 u117 117),Z580,Z580⟩,⟨Z1584,(R Z5370 u102 102),Z1584,Z1584⟩,⟨Z2665,(R (R Z5704 u117 117) u127 127),Z2665,Z2665⟩,⟨Z3998,(R (R Z6783 u28 28) u80 80),Z3998,Z3998⟩⟩,⟨⟨Z873,Z4986,Z873,Z873⟩,⟨Z1817,(R Z5459 u102 102),Z1817,Z1817⟩,⟨(R u121 Z2961 121),(R Z5818 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4380 u93 93) u102 102),(R Z6961 u28 28),(R (R Z4380 u93 93) u102 102),(R (R Z4380 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4718 u117 117) u127 127),(R Z7300 u80 80),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R Z5223 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2202,(R (R Z5564 u93 93) u109 109),Z2202,Z2202⟩,⟨Z3445,(R Z6176 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z443,Z4826,(R Z7743 u28 28),Z443⟩,⟨Z1375,(R Z5312 u127 127),Z1375,Z1375⟩,⟨(R u46 Z2456 46),(R Z5642 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3756,Z6576,Z3756,Z3756⟩⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨Z1637,Z5400,Z1637,Z1637⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5729 u102 102) u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4066 u93 93),Z6832,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5005 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1855 108),(R (R Z5484 u109 109) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z3047 121),(R Z5835 u109 109),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4434,Z7048,Z4434,Z4434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4747 u117 117),(R (R Z7447 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5243 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5581 u93 93) u117 117),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3522,Z6272,Z3522,Z3522⟩⟩,⟨⟨(R u106 Z484 106),Z4847,Z7779,(R u106 Z484 106)⟩,⟨Z1423,(R Z5331 u93 93),Z1423,Z1423⟩,⟨(R u121 Z2542 121),(R Z5660 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3821,Z6715,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z742 71),(R Z4951 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5424 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z5746 u102 102) u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4212 u102 102),Z6855,(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩,⟨⟨(R u84 Z997 84),(R Z5030 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5501,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3195 126),(R Z5856 u127 127),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4494,(R Z7097 u28 28),Z4494,Z4494⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4783 u127 127),Z7572,(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5262 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2288 108),(R Z5599 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3593,Z6360,Z3593,Z3593⟩⟩,⟨⟨Z540,(R Z4876 u109 109),Z540,Z540⟩,⟨(R (R Z1469 u30 30) u61 61),Z5349,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2613,(R Z5685 u109 109),Z2613,Z2613⟩,⟨Z3863,Z6747,Z3863,Z3863⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4968 u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),Z5441,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2923 116),Z5799,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4320,Z6903,Z4320,Z4320⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5046 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),(R Z5518 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3305 126),Z5960,(R u126 Z3305 126),(R u126 Z3305 126)⟩,⟨(R (R Z4550 u102 102) u127 127),(R Z7191 u80 80),(R (R Z4550 u102 102) u127 127),(R (R Z4550 u102 102) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4610,(R Z7199 u80 80),(R u1 Z16 1)⟩,⟨Z1023,(R Z5052 u117 117),Z1023,Z1023⟩,⟨Z2041,(R (R Z5524 u93 93) u109 109),Z2041,Z2041⟩,⟨Z3319,Z5980,Z3319,Z3319⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4791 u109 109),(R Z7592 u28 28),(R (R u71 Z333 71) u72 72)⟩,⟨(R Z1282 u93 93),(R Z5277 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2302 46),(R (R Z5604 u102 102) u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3614,(R Z6412 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z546,Z4883,Z546,Z546⟩,⟨(R u126 Z1541 126),Z5356,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z5690,Z2632,Z2632⟩,⟨Z3880,Z6753,Z3880,Z3880⟩⟩,⟨⟨(R u65 Z843 65),(R Z4974 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R Z5806 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4340 u109 109),(R Z6922 u28 28),(R Z4340 u109 109),(R Z4340 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4670 u127 127),(R Z7256 u28 28),(R u65 Z33 65)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R u57 Z2099 57),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3417,Z6068,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),(R Z4813 u93 93),Z7704,(R u1 Z398 1)⟩,⟨(R Z1338 u122 122),(R Z5297 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2413,(R Z5630 u109 109),Z2413,Z2413⟩,⟨Z3665,Z6508,Z3665,Z3665⟩⟩,⟨⟨Z599,(R Z4899 u117 117),Z599,Z599⟩,⟨(R (R Z1603 u93 93) u127 127),Z5385,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5718 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨(R Z4020 u109 109),(R Z6790 u80 80),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩,⟨⟨(R Z887 u20 20),Z4993,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5473 u109 109),Z1831,Z1831⟩,⟨(R u57 Z3019 57),(R (R Z5824 u109 109) u117 117),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4396 u93 93),(R Z6992 u28 28),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4732 u127 127),(R Z7406 u80 80),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),(R Z5570 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3491,Z6216,Z3491,Z3491⟩⟩,⟨⟨(R Z465 u42 42),(R Z4834 u117 117),(R Z7751 u28 28),(R Z465 u42 42)⟩,⟨Z1385,Z5318,Z1385,Z1385⟩,⟨(R u108 Z2485 108),(R Z5648 u117 117),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3776,Z6636,Z3776,Z3776⟩⟩,⟨⟨(R u46 Z659 46),(R Z4936 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1653 u80 80),Z5409,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z5734 u102 102) u117 117),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z4086,(R Z6839 u28 28),Z4086,Z4086⟩⟩,⟨⟨Z910,(R Z5010 u102 102),Z910,Z910⟩,⟨(R u108 Z1862 108),Z5489,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z3069 u127 127),Z5840,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4462,Z7059,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z4769,(R Z7463 u80 80),(R u8 Z259 8)⟩,⟨(R u84 Z1221 84),Z5249,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2275 108),(R (R Z5586 u93 93) u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3564,(R Z6300 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z496,(R Z4854 u102 102),Z7826,Z496⟩,⟨(R u84 Z1429 84),(R Z5337 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2570,Z5674,Z2570,Z2570⟩,⟨Z3829,Z6724,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z751 71),Z4957,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5429 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5751 u102 102) u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4244,Z6864,Z4244,Z4244⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5035 u109 109) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,Z5506,Z1931,Z1931⟩,⟨(R u126 Z3208 126),(R Z5862 u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4508,(R Z7130 u28 28),Z4508,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4628 u109 109),(R Z7205 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1049 u5 5) u23 23),(R Z5056 u127 127),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2047,(R (R Z5528 u93 93) u117 117),Z2047,Z2047⟩,⟨Z3323,Z5996,Z3323,Z3323⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),Z4796,(R Z7633 u28 28),(R u8 (R u7 Z338 7) 8)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5282,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2313,(R Z5617 u109 109),Z2313,Z2313⟩,⟨Z3619,Z6440,Z3619,Z3619⟩⟩,⟨⟨Z557,Z4887,Z557,Z557⟩,⟨(R u126 Z1546 126),(R Z5362 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2640 116),Z5696,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3884,Z6757,Z3884,Z3884⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4978 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5451,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2954 121),(R Z5811 u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4356 u117 117),Z6927,(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4694 u117 117),Z7267,(R u1 Z38 1)⟩,⟨Z1121,Z5215,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5556 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3425,Z6092,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R Z4819 u93 93),(R Z7733 u28 28),(R u65 Z421 65)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨(R (R Z2448 u109 109) u127 127),Z5635,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3716,Z6532,Z3716,Z3716⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4903 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1614,(R Z5391 u109 109),Z1614,Z1614⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5722 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z4030,Z6810,Z4030,Z4030⟩⟩,⟨⟨(R u84 Z894 84),Z4997,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5477 u117 117),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3029 57),(R (R Z5828 u109 109) u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4412 u93 93),(R Z7000 u28 28),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4739,(R (R Z7434 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),Z5235,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2220 108),(R Z5574 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3500,Z6240,Z3500,Z3500⟩⟩,⟨⟨(R u106 Z476 106),Z4840,(R Z7760 u28 28),(R u106 Z476 106)⟩,⟨Z1389,(R Z5323 u117 117),Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z5652 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,Z6664,Z3783,Z3783⟩⟩,⟨⟨Z686,(R Z4941 u102 102),Z686,Z686⟩,⟨(R Z1657 u80 80),Z5415,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2830,(R (R Z5739 u102 102) u117 117),Z2830,Z2830⟩,⟨Z4102,(R Z6843 u28 28),Z4102,Z4102⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5023,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1879,(R Z5493 u127 127),Z1879,Z1879⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5846 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4472 u102 102),(R Z7070 u80 80),(R Z4472 u102 102),(R Z4472 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z4776 u109 109),(R Z7487 u80 80),(R (R Z295 u72 72) u102 102)⟩,⟨Z1235,Z5253,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5591,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3572,(R Z6316 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4858 u102 102) u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u84 Z1434 84),(R Z5341 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5678,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3835,Z6735,Z3835,Z3835⟩⟩,⟨⟨Z771,Z4961,Z771,Z771⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R u116 Z2910 116),(R Z5791 u109 109),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4266,Z6882,Z4266,Z4266⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5039,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1947 u54 54),(R (R Z5510 u93 93) u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5866,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨(R Z4526 u102 102),Z7147,(R Z4526 u102 102),(R Z4526 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4640 u109 109),(R Z7228 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5196,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5533 u93 93) u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3333,Z6012,Z3333,Z3333⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z4801,(R Z7651 u28 28),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1319,(R (R Z5288 u109 109) u117 117),Z1319,Z1319⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5622,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3644,Z6460,Z3644,Z3644⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4891,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1560,(R Z5367 u102 102),Z1560,Z1560⟩,⟨(R u116 Z2646 116),(R Z5701 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3986,(R Z6769 u28 28),Z3986,Z3986⟩⟩,⟨⟨Z859,(R Z4983 u109 109),Z859,Z859⟩,⟨Z1814,(R (R Z5456 u102 102) u109 109),Z1814,Z1814⟩,⟨(R u121 Z2958 121),(R Z5815 u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4368 u127 127),(R Z6938 u80 80),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u117 117),(R (R Z7297 u28 28) u80 80),(R u1 Z45 1)⟩,⟨Z1126,Z5220,Z1126,Z1126⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5561 u93 93) u109 109),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3437,Z6148,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z430 65),(R Z4823 u93 93),(R Z7740 u28 28),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5309 u117 117) u127 127),Z1372,Z1372⟩,⟨(R Z2452 u127 127),(R Z5639 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3743,(R Z6552 u28 28),Z3743,Z3743⟩⟩,⟨⟨(R Z646 u93 93),(R Z4926 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5396 u109 109) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2713 116),(R (R Z5726 u102 102) u109 109),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z4046 u127 127),Z6821,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5001 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1849 108),(R Z5481 u109 109),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z3033 57),(R (R Z5832 u109 109) u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4420 u93 93) u127 127),Z7040,(R (R Z4420 u93 93) u127 127),(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4744,(R (R Z7444 u28 28) u80 80),(R u8 Z152 8)⟩,⟨(R u8 Z1198 8),Z5240,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨Z2233,(R Z5578 u93 93),Z2233,Z2233⟩,⟨Z3517,(R Z6256 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z480,Z4844,Z7771,Z480⟩,⟨Z1393,(R Z5327 u93 93),Z1393,Z1393⟩,⟨(R u57 Z2524 57),(R Z5657 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3803,Z6708,Z3803,Z3803⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4946,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5420 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z5743 u102 102) u117 117),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4114,Z6849,Z4114,Z4114⟩⟩,⟨⟨(R u84 Z948 84),Z5027,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5498 u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u108 Z3107 108),(R Z5851 u127 127),(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨Z4486,(R Z7075 u80 80),Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4780 u117 117),(R Z7530 u28 28),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5259 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5595,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3579,(R Z6340 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z529,(R Z4872 u117 117),Z529,Z529⟩,⟨Z1443,Z5346,Z1443,Z1443⟩,⟨(R u116 Z2598 116),(R Z5682 u109 109),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3860,Z6741,Z3860,Z3860⟩⟩,⟨⟨Z777,(R Z4965 u127 127),Z777,Z777⟩,⟨Z1728,Z5438,Z1728,Z1728⟩,⟨(R u116 Z2917 116),(R (R Z5795 u109 109) u127 127),(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4306,Z6892,Z4306,Z4306⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5043 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z5515 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3302 126),(R (R Z5871 u117 117) u127 127),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4544 u102 102),Z7164,(R Z4544 u102 102),(R Z4544 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4650,(R Z7249 u28 28),(R u65 Z29 65)⟩,⟨Z1082,Z5201,Z1082,Z1082⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5537 u93 93) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z3341,(R Z6044 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R Z4809 u117 117),(R Z7688 u28 28),(R u1 Z389 1)⟩,⟨Z1328,Z5292,Z1328,Z1328⟩,⟨Z2401,(R Z5626 u109 109),Z2401,Z2401⟩,⟨Z3656,Z6484,Z3656,Z3656⟩⟩,⟨⟨(R u108 Z581 108),Z4895,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1585,(R (R Z5372 u102 102) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2693 116),Z5705,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4002,(R Z6785 u80 80),Z4002,Z4002⟩⟩,⟨⟨Z882,(R Z4987 u117 117),Z882,Z882⟩,⟨Z1818,(R (R Z5460 u102 102) u117 117),Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4386 u93 93),(R Z6972 u28 28),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4720 u117 117) u127 127),(R Z7302 u80 80),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2204,Z2204⟩,⟨Z3446,Z6188,Z3446,Z3446⟩⟩,⟨⟨Z452,(R Z4827 u102 102),(R Z7745 u28 28),Z452⟩,⟨Z1378,(R Z5313 u93 93),Z1378,Z1378⟩,⟨(R u46 Z2458 46),(R Z5643 u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3760,Z6580,Z3760,Z3760⟩⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨Z1639,(R Z5402 u127 127),Z1639,Z1639⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5730 u102 102) u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4074,Z6833,Z4074,Z4074⟩⟩,⟨⟨(R u84 Z906 84),(R Z5006 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,(R Z5485 u109 109),Z1857,Z1857⟩,⟨(R u121 Z3048 121),(R (R Z5836 u109 109) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4438 u109 109),Z7050,(R Z4438 u109 109),(R Z4438 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4748,(R (R Z7448 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z5244,Z1212,Z1212⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5582 u93 93) u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3524,Z6276,Z3524,Z3524⟩⟩,⟨⟨(R u106 Z485 106),(R Z4848 u127 127),Z7788,(R u106 Z485 106)⟩,⟨(R u84 Z1425 84),(R (R Z5332 u93 93) u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2547 121),(R Z5661 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R Z6716 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R Z4952 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2876 u127 127),(R (R Z5747 u102 102) u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4218,Z6856,Z4218,Z4218⟩⟩,⟨⟨(R u84 Z998 84),(R Z5031 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R Z5502 u127 127),Z1925,Z1925⟩,⟨(R u126 Z3197 126),(R Z5857 u117 117),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4498 u117 117),(R Z7118 u28 28),(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4785 u93 93),(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z5263 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2293 108),(R (R Z5600 u102 102) u109 109),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3594,Z6368,Z3594,Z3594⟩⟩,⟨⟨Z541,(R (R Z4879 u109 109) u117 117),Z541,Z541⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5351 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2625,(R (R Z5686 u109 109) u127 127),Z2625,Z2625⟩,⟨Z3864,Z6748,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z819 1),(R Z4970 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u106 Z1753 106),(R Z5442 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2924,Z5800,Z2924,Z2924⟩,⟨Z4322,Z6905,Z4322,Z4322⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5047 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2021 71),(R Z5519 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z5964,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R Z4590 u109 109),(R (R Z7192 u28 28) u80 80),(R Z4590 u109 109),(R Z4590 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4614,(R Z7201 u80 80),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5053 u117 117) u127 127),Z1032,Z1032⟩,⟨Z2042,(R Z5525 u93 93),Z2042,Z2042⟩,⟨Z3320,Z5984,Z3320,Z3320⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),Z4793,(R Z7594 u28 28),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1288,Z5279,Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z5605 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3615,Z6416,Z3615,Z3615⟩⟩,⟨⟨Z547,Z4884,Z547,Z547⟩,⟨(R u126 Z1542 126),Z5357,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2634 u52 52),Z5691,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3881,(R Z6754 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4975 u93 93) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5448,Z1779,Z1779⟩,⟨(R u57 Z2946 57),(R Z5807 u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4342,Z6923,Z4342,Z4342⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4684,Z7257,(R u65 Z34 65)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R Z2105 u42 42),(R (R Z5551 u93 93) u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3418,Z6076,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z405 1),(R Z4814 u93 93),Z7705,(R u1 Z405 1)⟩,⟨(R Z1339 u122 122),Z5300,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z5631 u109 109) u127 127),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3670,Z6512,Z3670,Z3670⟩⟩,⟨⟨Z609,(R (R Z4900 u117 117) u127 127),Z609,Z609⟩,⟨(R Z1604 u127 127),Z5388,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2703 116),(R Z5719 u102 102),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4022,Z6795,Z4022,Z4022⟩⟩,⟨⟨(R Z890 u20 20),(R Z4994 u109 109),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5474,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3020 57),(R Z5825 u109 109),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4400 u93 93),(R Z6993 u28 28),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4734,(R (R Z7413 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z5232 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2213 u44 44),(R (R Z5571 u93 93) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3493,Z6224,Z3493,Z3493⟩⟩,⟨⟨Z469,Z4836,(R Z7753 u28 28),Z469⟩,⟨Z1386,Z5320,Z1386,Z1386⟩,⟨(R u108 Z2497 108),(R (R Z5649 u117 117) u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3778,Z6644,Z3778,Z3778⟩⟩,⟨⟨(R u46 Z661 46),Z4937,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1654,(R Z5411 u127 127),Z1654,Z1654⟩,⟨Z2825,(R Z5735 u102 102),Z2825,Z2825⟩,⟨(R Z4092 u109 109),(R Z6840 u28 28),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z915,(R (R Z5011 u102 102) u127 127),Z915,Z915⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5490 u117 117),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z3071,(R Z5842 u127 127),Z3071,Z3071⟩,⟨(R Z4466 u127 127),Z7060,(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨Z267,Z4772,(R Z7465 u80 80),Z267⟩,⟨Z1223,(R Z5250 u109 109),Z1223,Z1223⟩,⟨(R u108 Z2276 108),(R Z5587 u102 102),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3566,(R Z6304 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z497,(R (R Z4855 u102 102) u117 117),Z497,Z497⟩,⟨(R u84 Z1431 84),(R Z5338 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5675,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z6731,Z3830,Z3830⟩⟩,⟨⟨(R Z754 u80 80),(R Z4958 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5430 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4246,Z6866,Z4246,Z4246⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5036,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u46 Z1935 46),(R Z5507 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5863 u117 117),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R Z4510 u127 127),(R Z7132 u28 28),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4630 u109 109),(R Z7217 u28 28),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z5193,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u8 Z2048 8),(R Z5529 u93 93),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3325,Z6000,Z3325,Z3325⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R Z4798 u127 127),(R Z7645 u28 28),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5284 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5619,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3620,Z6448,Z3620,Z3620⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4888 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1553,(R Z5364 u102 102),Z1553,Z1553⟩,⟨(R u116 Z2642 116),(R Z5697 u127 127),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3886,Z6759,Z3886,Z3886⟩⟩,⟨⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1791 u3 3) u39 39),Z5452,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2955 121),(R Z5812 u117 117),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4358,(R Z6934 u80 80),Z4358,Z4358⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4698,Z7273,(R u1 Z39 1)⟩,⟨Z1123,Z5216,Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R (R Z5558 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,Z6100,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z4820 u93 93),(R Z7734 u28 28),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5305,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u109 109),Z5636,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3719,(R Z6536 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4922,(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5393 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5723 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z4034 u117 117),Z6813,(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨Z895,(R Z4998 u117 117),Z895,Z895⟩,⟨Z1845,Z5478,Z1845,Z1845⟩,⟨(R u57 Z3030 57),(R Z5829 u109 109),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4414 u93 93),Z7001,(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4740 u102 102),(R Z7436 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5236 u102 102),Z1182,Z1182⟩,⟨(R u108 Z2221 108),(R Z5575 u93 93),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3501,Z6244,Z3501,Z3501⟩⟩,⟨⟨Z477,(R Z4841 u109 109),(R Z7762 u28 28),Z477⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z5654 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,Z6672,Z3784,Z3784⟩⟩,⟨⟨Z695,Z4943,Z695,Z695⟩,⟨(R Z1658 u80 80),(R Z5416 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2836,(R Z5740 u102 102),Z2836,Z2836⟩,⟨(R Z4108 u117 117),(R Z6845 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5024,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1888,Z5494,Z1888,Z1888⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5847 u117 117),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨Z4478,(R (R Z7072 u28 28) u80 80),Z4478,Z4478⟩⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z4777,(R Z7502 u28 28),(R (R Z296 u72 72) u102 102)⟩,⟨(R u57 Z1239 57),(R Z5254 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5592,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3574,(R Z6324 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4868 u109 109),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1435 84),Z5343,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5679 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3854,Z6737,Z3854,Z3854⟩⟩,⟨⟨Z774,(R Z4962 u117 117),Z774,Z774⟩,⟨Z1715,(R Z5435 u109 109),Z1715,Z1715⟩,⟨(R u116 Z2911 116),(R (R Z5792 u109 109) u117 117),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4278,(R Z6886 u80 80),Z4278,Z4278⟩⟩,⟨⟨(R u84 Z1007 84),Z5040,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),(R Z5512 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5868 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4528 u102 102),Z7149,(R Z4528 u102 102),(R Z4528 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4642 u109 109),Z7232,(R u65 Z26 65)⟩,⟨Z1076,(R Z5197 u102 102),Z1076,Z1076⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3335,Z6020,Z3335,Z3335⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4802 u102 102),Z7652,(R u8 (R u7 Z343 7) 8)⟩,⟨Z1320,(R Z5289 u109 109),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5623,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3647,Z6468,Z3647,Z3647⟩⟩,⟨⟨Z574,Z4892,Z574,Z574⟩,⟨Z1566,(R Z5368 u102 102),Z1566,Z1566⟩,⟨(R u116 Z2647 116),(R Z5702 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3990,(R Z6780 u80 80),Z3990,Z3990⟩⟩,⟨⟨Z864,Z4984,Z864,Z864⟩,⟨Z1815,(R Z5457 u102 102),Z1815,Z1815⟩,⟨(R u121 Z2959 121),(R Z5816 u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4374 u93 93),(R Z6939 u80 80),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4714 u117 117),(R Z7298 u80 80),(R u65 Z62 65)⟩,⟨Z1127,(R Z5221 u127 127),Z1127,Z1127⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3441,Z6168,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R Z4824 u93 93),(R Z7741 u28 28),(R u65 Z431 65)⟩,⟨Z1373,Z5310,Z1373,Z1373⟩,⟨(R (R Z2453 u109 109) u127 127),Z5640,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3750,(R Z6560 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4928,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1633,Z5397,Z1633,Z1633⟩,⟨Z2735,(R (R Z5727 u102 102) u109 109),Z2735,Z2735⟩,⟨Z4062,(R Z6829 u28 28),Z4062,Z4062⟩⟩,⟨⟨(R u84 Z903 84),(R Z5003 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1850 116),(R Z5482 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3034 57),(R (R Z5833 u109 109) u117 117),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4422,(R Z7043 u28 28),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4745,(R (R Z7445 u28 28) u80 80),(R u8 Z159 8)⟩,⟨(R u8 Z1202 8),Z5241,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2241,(R Z5579 u93 93),Z2241,Z2241⟩,⟨Z3519,Z6260,Z3519,Z3519⟩⟩,⟨⟨(R u106 Z482 106),(R Z4845 u117 117),Z7773,(R u106 Z482 106)⟩,⟨Z1421,(R Z5328 u93 93),Z1421,Z1421⟩,⟨(R u121 Z2535 121),(R Z5658 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3805,Z6713,Z3805,Z3805⟩⟩,⟨⟨(R Z703 u110 110),Z4947,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u1 Z1668 1),(R Z5422 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5744 u102 102),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4116,Z6851,Z4116,Z4116⟩⟩,⟨⟨(R u84 Z952 84),(R Z5028 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5499 u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z5852 u127 127),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,⟨Z4488,(R Z7077 u80 80),Z4488,Z4488⟩⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4781,Z7531,(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5260 u102 102) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2285 108),Z5596,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3589,(R Z6348 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z535,Z4874,Z535,Z535⟩,⟨Z1461,Z5347,Z1461,Z1461⟩,⟨(R u116 Z2602 116),(R (R Z5683 u109 109) u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3861,Z6743,Z3861,Z3861⟩⟩,⟨⟨Z811,(R Z4966 u93 93),Z811,Z811⟩,⟨(R Z1734 u42 42),(R Z5439 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2920,Z5796,Z2920,Z2920⟩,⟨(R Z4310 u127 127),Z6894,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5044,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2016 71),(R Z5516 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),(R Z5872 u127 127),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R Z4546 u102 102),(R Z7188 u80 80),(R Z4546 u102 102),(R Z4546 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4654,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨Z1088,Z5203,Z1088,Z1088⟩,⟨Z2083,(R (R (R Z5538 u93 93) u102 102) u117 117),Z2083,Z2083⟩,⟨Z3412,Z6052,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),Z4810,(R Z7689 u28 28),(R u1 Z392 1)⟩,⟨Z1331,(R Z5294 u117 117),Z1331,Z1331⟩,⟨Z2402,(R Z5627 u109 109),Z2402,Z2402⟩,⟨Z3658,Z6492,Z3658,Z3658⟩⟩,⟨⟨(R u108 Z587 108),Z4896,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1600 u93 93),(R Z5382 u109 109),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5706 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z4006 u102 102),(R Z6786 u80 80),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩,⟨⟨Z883,Z4988,Z883,Z883⟩,⟨Z1819,(R Z5461 u102 102),Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R Z5820 u109 109),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4390 u93 93) u109 109),Z6974,(R (R Z4390 u93 93) u109 109),(R (R Z4390 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4722,(R Z7322 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R Z5226 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R Z5566 u93 93),Z2207,Z2207⟩,⟨Z3447,(R Z6196 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z454,Z4829,(R Z7747 u28 28),Z454⟩,⟨Z1379,Z5314,Z1379,Z1379⟩,⟨Z2463,Z5645,Z2463,Z2463⟩,⟨Z3762,Z6584,Z3762,Z3762⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1641,Z5403,Z1641,Z1641⟩,⟨(R u126 Z2809 126),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4076,Z6834,Z4076,Z4076⟩⟩,⟨⟨Z907,(R Z5007 u102 102),Z907,Z907⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5486 u109 109),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z3058 121),(R (R Z5837 u109 109) u127 127),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨Z4442,Z7052,Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4749,(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),Z5245,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3528,Z6284,Z3528,Z3528⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4851 u102 102) u109 109),Z7790,(R u106 Z486 106)⟩,⟨Z1426,(R Z5333 u93 93),Z1426,Z1426⟩,⟨(R u121 Z2548 121),(R (R Z5662 u102 102) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3826,Z6720,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z746 71),Z4953,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5748 u102 102) u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4226,Z6858,Z4226,Z4226⟩⟩,⟨⟨(R u84 Z999 84),(R (R Z5032 u109 109) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1926 46),(R Z5503 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3199 126),(R Z5858 u117 117),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4500 u117 117),Z7120,(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4787,(R Z7589 u28 28),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),(R (R Z5264 u102 102) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2296 46),(R Z5601 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3596,Z6380,Z3596,Z3596⟩⟩,⟨⟨Z543,(R Z4880 u109 109),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5352 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2626,Z5687,Z2626,Z2626⟩,⟨Z3866,(R Z6749 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4971 u93 93) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1758 106),(R Z5443 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2928,Z5802,Z2928,Z2928⟩,⟨(R Z4326 u102 102),Z6906,(R Z4326 u102 102),(R Z4326 u102 102)⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5048,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2022 71),(R (R Z5520 u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3315 u127 127),Z5968,(R Z3315 u127 127),(R Z3315 u127 127)⟩,⟨Z4594,(R Z7194 u80 80),Z4594,Z4594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4618 u127 127),Z7203,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1044 u5 5) u23 23),Z5054,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u8 Z2043 8),(R Z5526 u93 93),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3321,Z5988,Z3321,Z3321⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),Z4794,Z7604,(R u8 (R u7 Z336 7) 8)⟩,⟨Z1296,Z5280,Z1296,Z1296⟩,⟨Z2308,(R Z5606 u102 102),Z2308,Z2308⟩,⟨Z3616,Z6428,Z3616,Z3616⟩⟩,⟨⟨Z548,(R Z4885 u117 117),Z548,Z548⟩,⟨(R u126 Z1544 126),Z5358,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2635 u52 52),(R Z5692 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3882,Z6755,Z3882,Z3882⟩⟩,⟨⟨(R u65 Z847 65),(R Z4976 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5449,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z2947 57),Z5808,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4344,Z6924,Z4344,Z4344⟩⟩⟩,⟨⟨⟨Z35,Z4688,Z7258,Z35⟩,⟨Z1116,(R Z5211 u102 102),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5553 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3422,Z6080,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4815 u93 93) u102 102),Z7707,(R u65 Z415 65)⟩,⟨(R Z1340 u122 122),(R Z5302 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2425 u15 15) u39 39),Z5632,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3672,Z6516,Z3672,Z3672⟩⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5389 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5720 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4024,Z6798,Z4024,Z4024⟩⟩,⟨⟨(R u84 Z891 84),Z4995,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5475,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3021 57),(R Z5826 u109 109),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4402 u93 93),(R Z6995 u28 28),(R Z4402 u93 93),(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4735,(R Z7418 u80 80),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z5233 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2214 u44 44),(R Z5572 u93 93),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3495,Z6232,Z3495,Z3495⟩⟩,⟨⟨Z472,(R Z4837 u127 127),(R Z7754 u28 28),Z472⟩,⟨Z1387,Z5321,Z1387,Z1387⟩,⟨(R (R Z2504 u80 80) u110 110),Z5650,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3780,Z6652,Z3780,Z3780⟩⟩,⟨⟨Z663,(R Z4938 u93 93),Z663,Z663⟩,⟨(R Z1655 u80 80),(R Z5412 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2826,(R Z5736 u102 102),Z2826,Z2826⟩,⟨Z4094,(R Z6841 u28 28),Z4094,Z4094⟩⟩,⟨⟨Z917,(R Z5021 u109 109),Z917,Z917⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z5844,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4468 u127 127),Z7061,(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨Z290,(R Z4773 u102 102),(R Z7469 u80 80),Z290⟩,⟨(R u84 Z1226 84),Z5251,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2277 108),Z5589,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3568,(R Z6308 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z503,(R Z4856 u102 102),Z503,Z503⟩,⟨Z1432,(R (R Z5339 u93 93) u127 127),Z1432,Z1432⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5676 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3832,Z6732,Z3832,Z3832⟩⟩,⟨⟨(R u8 Z769 8),Z4959,(R u8 Z769 8),(R u8 Z769 8)⟩,⟨(R u65 Z1704 65),Z5431,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5789 u109 109),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,⟨Z4248,Z6875,Z4248,Z4248⟩⟩,⟨⟨(R u84 Z1004 84),Z5037,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,(R Z5508 u127 127),Z1937,Z1937⟩,⟨Z3231,(R Z5864 u117 117),Z3231,Z3231⟩,⟨(R Z4518 u102 102),(R Z7134 u28 28),(R Z4518 u102 102),(R Z4518 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4634 u109 109) u117 117),Z7224,(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5194 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u8 Z2050 8),(R Z5530 u93 93),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3326,Z6004,Z3326,Z3326⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4799 u93 93),(R Z7647 u28 28),(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5285 u109 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5620,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3632,Z6452,Z3632,Z3632⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4889,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1554,(R (R Z5365 u102 102) u109 109),Z1554,Z1554⟩,⟨(R u116 Z2644 116),(R Z5698 u117 117),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3974,Z6761,Z3974,Z3974⟩⟩,⟨⟨(R u65 Z854 65),(R Z4980 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5453 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2956 121),(R (R Z5813 u117 117) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4362,(R (R Z6936 u28 28) u80 80),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4702,Z7275,(R u1 Z43 1)⟩,⟨Z1124,(R Z5218 u117 117),Z1124,Z1124⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5559 u93 93) u109 109),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3428,(R Z6112 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u93 93),(R Z7736 u28 28),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5306 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5637 u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3722,(R Z6544 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4923 u93 93),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5394 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5724 u102 102) u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z4038,Z6815,Z4038,Z4038⟩⟩,⟨⟨Z899,Z4999,Z899,Z899⟩,⟨(R u108 Z1846 108),Z5479,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3031 57),(R Z5830 u109 109),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4416 u93 93),Z7010,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4742,(R Z7437 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u8 Z1196 8),Z5238,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 Z2222 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3503,Z6248,Z3503,Z3503⟩⟩,⟨⟨Z478,Z4842,(R Z7767 u28 28),Z478⟩,⟨Z1391,Z5325,Z1391,Z1391⟩,⟨(R u57 Z2515 57),(R (R Z5655 u102 102) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3787,Z6680,Z3787,Z3787⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z4944 u109 109),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1659,(R Z5417 u127 127),Z1659,Z1659⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z5741 u102 102),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,⟨Z4110,(R Z6847 u28 28),Z4110,Z4110⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5025 u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5495 u117 117),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u108 Z3103 108),(R Z5848 u117 117),(R u108 Z3103 108),(R u108 Z3103 108)⟩,⟨(R Z4482 u109 109),(R Z7073 u80 80),(R Z4482 u109 109),(R Z4482 u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z4778,(R Z7526 u28 28),(R (R Z297 u72 72) u102 102)⟩,⟨(R u57 Z1242 57),Z5256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5593,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3575,(R Z6328 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z522,Z4869,Z522,Z522⟩,⟨(R u84 Z1437 84),(R Z5344 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2589 116),(R Z5680 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3858,(R Z6738 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u8 Z775 8),Z4963,(R u8 Z775 8),(R u8 Z775 8)⟩,⟨Z1718,Z5436,Z1718,Z1718⟩,⟨Z2914,(R Z5793 u109 109),Z2914,Z2914⟩,⟨Z4286,Z6889,Z4286,Z4286⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5041 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z5869 u117 117),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z4532 u102 102),Z7153,(R Z4532 u102 102),(R Z4532 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4644 u109 109),Z7241,(R u65 Z27 65)⟩,⟨Z1077,Z5199,Z1077,Z1077⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5535 u93 93) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z3337,Z6028,Z3337,Z3337⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z4807,Z7654,(R u8 (R u7 Z344 7) 8)⟩,⟨Z1322,(R Z5290 u109 109),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5624 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3649,Z6472,Z3649,Z3649⟩⟩,⟨⟨(R u108 Z576 108),(R Z4893 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1579 u15 15) u23 23),(R (R Z5369 u102 102) u117 117),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u116 Z2649 116),(R Z5703 u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z3994 u93 93),(R Z6782 u80 80),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨Z871,Z4985,Z871,Z871⟩,⟨Z1816,(R Z5458 u102 102),Z1816,Z1816⟩,⟨(R u121 Z2960 121),(R Z5817 u109 109),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4376 u93 93),(R Z6941 u80 80),(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4716 u117 117),(R Z7299 u80 80),(R u65 Z63 65)⟩,⟨Z1128,(R Z5222 u93 93),Z1128,Z1128⟩,⟨Z2189,(R (R Z5563 u93 93) u109 109),Z2189,Z2189⟩,⟨Z3443,Z6172,Z3443,Z3443⟩⟩,⟨⟨Z440,(R (R Z4825 u93 93) u127 127),(R Z7742 u28 28),Z440⟩,⟨Z1374,(R Z5311 u127 127),Z1374,Z1374⟩,⟨Z2454,Z5641,Z2454,Z2454⟩,⟨Z3752,(R Z6568 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4929 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1634,Z5398,Z1634,Z1634⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4064,Z6831,Z4064,Z4064⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5004 u102 102) u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5483 u109 109),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z3046 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4428 u102 102),Z7046,(R Z4428 u102 102),(R Z4428 u102 102)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4746,(R (R Z7446 u28 28) u80 80),(R Z189 u72 72)⟩,⟨(R (R Z1204 u20 20) u23 23),Z5242,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5580 u93 93) u127 127),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3521,Z6268,Z3521,Z3521⟩⟩,⟨⟨Z483,Z4846,Z7777,Z483⟩,⟨(R u84 Z1422 84),(R (R Z5329 u93 93) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2541 121),(R (R Z5659 u102 102) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3806,Z6714,Z3806,Z3806⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4949,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5423 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2874 u117 117),(R Z5745 u102 102),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4208,Z6853,Z4208,Z4208⟩⟩,⟨⟨Z969,(R Z5029 u109 109),Z969,Z969⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5500,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z5855,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,⟨Z4490,(R Z7079 u80 80),Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4782,Z7538,(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),(R Z5261 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2287 108),(R Z5597 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3591,Z6356,Z3591,Z3591⟩⟩,⟨⟨Z538,(R Z4875 u127 127),Z538,Z538⟩,⟨Z1464,(R Z5348 u117 117),Z1464,Z1464⟩,⟨(R Z2611 u122 122),(R Z5684 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3862,Z6745,Z3862,Z3862⟩⟩,⟨⟨(R u1 Z814 1),(R Z4967 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1740 106),Z5440,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2921 116),Z5797,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨(R Z4316 u93 93),(R Z6902 u80 80),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5045,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2018 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3304 126),Z5956,(R u126 Z3304 126),(R u126 Z3304 126)⟩,⟨(R Z4548 u102 102),(R Z7189 u80 80),(R Z4548 u102 102),(R Z4548 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4662,(R Z7252 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R (R Z5539 u93 93) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z6056,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z395 1),Z4811,(R Z7691 u28 28),(R u1 Z395 1)⟩,⟨(R Z1336 u122 122),Z5295,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2404,(R (R Z5628 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3661,(R Z6496 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u108 Z588 108),(R Z4897 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5383,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5707 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4014,(R Z6787 u80 80),Z4014,Z4014⟩⟩,⟨⟨Z884,(R Z4990 u127 127),Z884,Z884⟩,⟨Z1822,(R Z5462 u102 102),Z1822,Z1822⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5821 u109 109),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R (R Z4392 u93 93) u109 109),Z6976,(R (R Z4392 u93 93) u109 109),(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4724,(R Z7355 u28 28),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2209,(R (R Z5568 u93 93) u117 117),Z2209,Z2209⟩,⟨Z3449,Z6200,Z3449,Z3449⟩⟩,⟨⟨Z461,Z4832,(R Z7748 u28 28),Z461⟩,⟨Z1381,Z5315,Z1381,Z1381⟩,⟨(R u46 Z2469 46),(R Z5646 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3763,Z6592,Z3763,Z3763⟩⟩,⟨⟨(R u46 Z656 46),Z4934,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1643,(R Z5407 u127 127),Z1643,Z1643⟩,⟨(R u126 Z2813 126),(R Z5732 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4078 u102 102),Z6836,(R Z4078 u102 102),(R Z4078 u102 102)⟩⟩,⟨⟨Z908,(R (R Z5008 u102 102) u117 117),Z908,Z908⟩,⟨(R u116 Z1860 116),(R (R Z5487 u109 109) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3059 121),Z5838,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4450,Z7056,Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4750 u127 127),(R (R Z7452 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5246 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2273 108),(R Z5584 u93 93),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3545,Z6292,Z3545,Z3545⟩⟩,⟨⟨Z487,(R Z4852 u102 102),Z7798,Z487⟩,⟨Z1427,(R Z5334 u93 93),Z1427,Z1427⟩,⟨(R Z2556 u117 117),(R Z5672 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3827,(R Z6721 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z748 71),Z4954,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2878,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2878,Z2878⟩,⟨Z4234,Z6860,Z4234,Z4234⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5033 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1928,(R Z5504 u117 117),Z1928,Z1928⟩,⟨(R u126 Z3201 126),(R (R Z5859 u117 117) u127 127),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨Z4502,Z7123,Z4502,Z4502⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4788 u102 102),(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5266 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2297 46),(R Z5602 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3610,Z6404,Z3610,Z3610⟩⟩,⟨⟨Z544,(R Z4881 u109 109),Z544,Z544⟩,⟨(R (R Z1472 u30 30) u61 61),Z5354,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2629,Z5688,Z2629,Z2629⟩,⟨Z3868,Z6750,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z825 1),(R Z4972 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1761 u102 102),Z5445,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2939 57),(R Z5803 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4328 u102 102),(R Z6907 u28 28),(R Z4328 u102 102),(R Z4328 u102 102)⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5049,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2023 71),(R (R Z5521 u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z5972 u80 80),Z3317,Z3317⟩,⟨Z4600,(R Z7195 u80 80),Z4600,Z4600⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30281 ok30281)
