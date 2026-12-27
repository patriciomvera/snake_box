import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26488 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 963869282075574283) (lf 286725) (lf 286725)) (node (lf 129204361732267) (lf 7084360466799689891884) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 1035944469373648980) (lf 44535388921869) (lf 44535388921869)) (node (lf 1712305) (lf 7010501423015074758682) (lf 1712305) (lf 1712305))) (node (node (lf 7526974222789667537028) (lf 1026932874555457612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 918833286473154612) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 693631310174011404) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 8781532974780047196196) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 774704904257503260) (lf 270359) (lf 270359)) (node (lf 105015911211163) (lf 1026920779055136822) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 909808493555531796) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 7453367408067613327408) (lf 3195211) (lf 3195211))) (node (node (lf 88521290514576) (lf 900819985864507432) (lf 88521290514576) (lf 88521290514576)) (node (lf 112713432342661) (lf 918844283602698312) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603336999258325028) (lf 84666153648150) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539321))) (node (node (node (lf 1597587) (lf 100064618610742) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 7896107278036934131756) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027432077) (lf 1053959967663194198) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 7231862355198526914592) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 117657073090646) (lf 1433759) (lf 1433759)) (node (lf 11363446580124630417428) (lf 1026919677798645812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 7305604284502109274124) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 8191147093527231856678) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 837755301054070812) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 954865384040333370) (lf 106115691405487) (lf 106115691405487)) (node (lf 1745053) (lf 7305631310497920057364) (lf 1745053) (lf 1745053)) (node (lf 3473749) (lf 936856480001851448) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 105559559241768) (lf 12013887651) (lf 12013887651)) (node (lf 12027664488512367419458) (lf 981894678385999944) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15504007335) (lf 882795691481792534) (lf 15504007335) (lf 15504007335)) (lf 954848888546885643))) (node (node (node (lf 882795696851353733) (lf 1035930178205564986) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449485359) (lf 981879285223211052) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150621008329054142554) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 7674737335355692335136) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 126450683084811) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 9150422830154240180278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 6272640659568023879692) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 7969876236634862157862) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305635348) (lf 954848891365916700) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953567408) (lf 918839883542921280) (lf 12953567408) (lf 12953567408)) (node (lf 1004422578034032798) (lf 6494019607249497178132) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3514795) (lf 7674737351848366751806) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 112156629106728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528773) (lf 9150539935839179931724) (lf 4899528773) (lf 4899528773)) (node (lf 1876169) (lf 107756703383574) (lf 1876169) (lf 1876169)) (lf 100064618266664))) (node (node (node (lf 1663115) (lf 963880280480464968) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9150422829054728552500) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 1117018060370149476) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 7231889378995314442276) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 128652189614186) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 918834387998048310) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 909804095509299212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244351) (lf 7453340383171314171946) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 963864884028997672) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1116998268757999680) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7453367392674450538516) (lf 7181492323) (lf 7181492323)) (node (lf 3539307) (lf 8781650089261079969866) (lf 3539307) (lf 3539307))) (node (node (lf 31338833174565) (lf 1026940568519524392) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 8634103159368411021388) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 972886377069330454) (lf 130857655943338) (lf 130857655943338)) (lf 8456044555)))) (node (node (node (node (lf 1106053) (lf 1026919680415924276) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 8486313016404165951532) (lf 129205167055019) (lf 129205167055019)) (node (lf 12248998395249496195084) (lf 8486529211176512684116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974899) (lf 765696602806763546) (lf 974899) (lf 974899))) (node (node (lf 9961593105864873607178) (lf 981901273039798283) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12550840499) (lf 918833288486420532) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 792710503452557324) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260687) (lf 7969903257133114802212) (lf 3260687) (lf 3260687))) (node (node (lf 466965) (lf 8043591149838238384156) (lf 466965) (lf 466965)) (node (lf 104466155389082) (lf 864793389479493690) (lf 104466155389082) (lf 104466155389082)) (node (lf 1558295504352788506) (lf 6051225691885624573972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440973) (lf 7453376415266868084784) (lf 3440973) (lf 3440973))) (node (node (lf 105563922071696) (lf 1116992771199516712) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789605) (lf 765699900402040854) (lf 15369789605) (lf 15369789605)) (lf 3383707))) (node (node (node (lf 172037) (lf 100064014286859) (lf 172037) (lf 172037)) (node (lf 1351106279510409228) (lf 900814491930394668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465227) (lf 1035945570495938646) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7453250305681208459296) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 117656200593419) (lf 1187857) (lf 1187857)) (node (lf 12148162724) (lf 98964503003188) (lf 12148162724) (lf 12148162724)) (node (lf 103367511405016791359471638) (lf 720652909951582220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3408169) (lf 891803990382542886) (lf 3408169) (lf 3408169))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 102263037886522) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 6125057704176870785044) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 972886377069330488) (lf 3408215) (lf 3408215))) (node (node (lf 55528357437477) (lf 105561572507688) (lf 55528357437477) (lf 55528357437477)) (node (lf 118211393151171) (lf 1117002666804510792) (lf 118211393151171) (lf 118211393151171)) (node (lf 16577781959) (lf 891803990382395414) (lf 16577781959) (lf 16577781959)) (lf 981870486713761803))) (node (node (node (lf 335889) (lf 102263910547514) (lf 335889) (lf 335889)) (node (lf 7449468967) (lf 1116987273641721900) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1035953265466703968) (lf 14966972615) (lf 14966972615)) (node (lf 16712130777) (lf 8191327234213792120864) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812127763) (lf 136348502524000) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 9150449851752004452406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401685) (lf 8191102043237306908684) (lf 5973401685) (lf 5973401685)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565))) (node (node (lf 10805813403) (lf 1035913683048071196) (lf 10805813403) (lf 10805813403)) (node (lf 12953452704) (lf 9150539929242110165056) (lf 12953452704) (lf 12953452704)) (node (lf 1004422578034032798) (lf 7969786154746709934100) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457381) (lf 7969930293024530235454) (lf 3457381) (lf 3457381))) (node (node (lf 1368103) (lf 112158642372648) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 981896875395989580) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 118753161838614) (lf 1925227) (lf 1925227)) (lf 109960491499560))) (node (node (node (lf 24740957888517) (lf 981894679258415176) (lf 24740957888517) (lf 24740957888517)) (node (lf 11215908654132681342992) (lf 9150449850652492824628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 666609712141336588) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 855774093315080228) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 774704900767809564) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639465) (lf 963870382258569270) (lf 3825639465) (lf 3825639465)) (node (lf 119311441764553) (lf 7453340366678639755276) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 7969903260431649685546) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 94566456066088) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 9150611986836148224064) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 8781532965983954173972) (lf 15772459235) (lf 15772459235)) (lf 3359091)) (node (node (lf 3288670245) (lf 125351037239336) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 1035940072937799756) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438324327) (lf 972891874627551254) (lf 69826438324327) (lf 69826438324327)) (lf 918828891312324652)))) (node (node (node (node (lf 1597573) (lf 864791193073483830) (lf 1597573) (lf 1597573)) (node (lf 8633913991695816810634) (lf 819749696624312364) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 1053958869493825620) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 882790193923817498) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 1026937272601968724) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 936825693675896844) (lf 119311307530389) (lf 119311307530389)) (node (lf 3408153) (lf 6494019617145101828134) (lf 3408153) (lf 3408153))) (node (node (lf 729145) (lf 9150395794262824747036) (lf 729145) (lf 729145)) (node (lf 69823350956087) (lf 7896107285733515526202) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 7010456383720266088468) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178833) (lf 882809985133166648) (lf 3178833) (lf 3178833))) (node (node (lf 6644097059) (lf 963872580610506792) (lf 6644097059) (lf 6644097059)) (node (lf 8412670170696942895236) (lf 8412679177889687191624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365639) (lf 909815090625380374) (lf 61029808365639) (lf 61029808365639)) (lf 810733704162213916))) (node (node (node (lf 2483134469) (lf 918836587893719098) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 918828890439909420) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1035947767908532314) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 909815090625576992) (lf 7986798679) (lf 7986798679))) (node (node (lf 270353) (lf 1026940571136852058) (lf 270353) (lf 270353)) (node (lf 12148048020) (lf 1026919679543509044) (lf 12148048020) (lf 12148048020)) (node (lf 135804653084887) (lf 6125057699778824273932) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244331) (lf 999890383050047526) (lf 3244331) (lf 3244331))) (node (node (lf 8043618171440365453450) (lf 900805695837372444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 7527172407557188288576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825498701911) (lf 7231862348601457147924) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391835) (lf 999910174259494968) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 981894675969933352) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 1026930674659786824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 1071947978161569814) (lf 135805726941383) (lf 135805726941383)) (lf 1026906486276390940))) (node (node (node (lf 1138699) (lf 1116998269764829248) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1035922480751755308) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 1053968763756265568) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438225983) (lf 7010510435711887654948) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 8456503307) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 900819987475267638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401673) (lf 7453250294686092181516) (lf 5973401673) (lf 5973401673)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031))) (node (node (lf 10805813397) (lf 1026906485403975708) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 963875881829974080) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 909808493555810324) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408231) (lf 7969930296323065118788) (lf 3408231) (lf 3408231))) (node (node (lf 10847144907794660253730) (lf 1117009263874179112) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119310502125765) (lf 9150566957436944203852) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545428901930) (lf 972881979022753814) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060483112))) (node (node (node (lf 81000833945388945089052676) (lf 1035937874518523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 7896107282434980642868) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 666609714423037964) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 972867685371543588) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 954848888546983964) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023593) (lf 9150566945342316298294) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117012018962530504) (lf 7969930265536739541004) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162439) (lf 855780690384846896) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 918833285130780712) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1053947874377547840) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 1400875) (lf 8456503336) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 963886874932985940) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503584176538181550126) (lf 6125039693076896153626) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94567328907308)))) (node (node (node (node (lf 1204363) (lf 963870384875814966) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9150422824656682041388) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 7453340374375221149722) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 981902372551442443) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 981883681256456244) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 6272586616372495335436) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440925) (lf 792724797640802342) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 819740900531290140) (lf 50029859676187) (lf 50029859676187)) (node (lf 96114251527134608856825886) (lf 7822338323837052616762) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1794261) (lf 6272613642368306118676) (lf 1794261) (lf 1794261)) (node (lf 3342673) (lf 999903577189630008) (lf 3342673) (lf 3342673))) (node (node (lf 15235063971) (lf 1116994970222805032) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 963880279876485192) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 747687700647411734) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 900805692213133323))) (node (node (node (lf 13221601413) (lf 981886979388424203) (lf 13221601413) (lf 13221601413)) (node (lf 96768634421388) (lf 8634040091381441675308) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 7453340377673756033056) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 119856096591962) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1053941277307781172) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568621101266) (lf 7674584201973245181964) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3440941) (lf 7969849215037097885734) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 8043735265026314502172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8486403099391829803072) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 8781388850795878055956) (lf 69825364451407) (lf 69825364451407)) (node (lf 3539291) (lf 999917870841004088) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565637) (lf 1117002666804314152) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1117002667207360584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2040039) (lf 909823886718533654) (lf 2040039) (lf 2040039)) (lf 85771236130844))) (node (node (node (lf 614411) (lf 918844284475113544) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 7896026217641687826484) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 128651317035104) (lf 114912858317001) (lf 114912858317001)) (node (lf 991329) (lf 8191102056431446442020) (lf 991329) (lf 991329))) (node (node (lf 5704491029) (lf 1117019160754192486) (lf 5704491029) (lf 5704491029)) (node (lf 66524279136309) (lf 7822338321638029361206) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 8191147079233580695564) (lf 6510288981) (lf 6510288981)) (node (lf 3473723) (lf 7969786166841337839658) (lf 3473723) (lf 3473723))) (node (node (lf 1302559) (lf 819749693805658152) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 981890280339488832) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 1071938082557067284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391851) (lf 8191327255104513048646) (lf 3391851) (lf 3391851))) (node (node (lf 1035923583015338118) (lf 1026938369496236072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 1053954470105055308) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962027) (lf 909834881834975254) (lf 131407411962027) (lf 131407411962027)) (lf 125353654517800))) (node (node (node (lf 112711552868493) (lf 954875276826345483) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 8633977045384704884788) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 7453151215494289850380) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 7453367401470543560740) (lf 3195149) (lf 3195149))) (node (node (lf 5838921751) (lf 1116978477548240924) (lf 5838921751) (lf 5838921751)) (node (lf 1414164371814629402) (lf 1053942375477149750) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006221000) (lf 747678904554274836) (lf 136354006221000) (lf 136354006221000)) (node (lf 3342663) (lf 972874282441310256) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 98962489376808) (lf 6510092321) (lf 6510092321)) (node (lf 112713432342723) (lf 8043699260418551283784) (lf 112713432342723) (lf 112713432342723)) (node (lf 8634112179769926238370) (lf 8191327227616722354196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408249)) (node (node (lf 90068884478223274941366282) (lf 126452293746728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 8412697198885266473044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 7231844337501482516506) (lf 16040911023) (lf 16040911023)) (lf 819754097288069172))))) (node (node (node (node (node (lf 548869) (lf 981883680853491723) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 7379508371979579588652) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1053958868151566420) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973613744) (lf 747682204297248794) (lf 15973613744) (lf 15973613744))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8412634130898297126964) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 720652908340887564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162383) (lf 7674737337554715590692) (lf 3162383) (lf 3162383))) (node (node (lf 466967) (lf 8412490002516081475612) (lf 466967) (lf 466967)) (node (lf 102816351084699) (lf 1035927978309894198) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275530) (lf 936830091722407956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244363) (lf 7674728336952530599984) (lf 3244363) (lf 3244363))) (node (node (lf 105563922088092) (lf 918834384642424872) (lf 105563922088092) (lf 105563922088092)) (node (lf 125908377215173) (lf 7896161336625625464904) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603336999258325028) (lf 909811792090447894) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075))) (node (node (node (lf 1597603) (lf 100062001020939) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458404) (lf 900814489917128748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13758931085) (lf 1117010363385905238) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 747685502832132128) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 1035945571099918422) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 1035926877187604532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 7453178237092054122508) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 8781442903887011250214) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 7527136358968959959068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 9150548933142830039098) (lf 106115691405471) (lf 106115691405471)) (node (lf 1679517) (lf 7674566191972782178324) (lf 1679517) (lf 1679517)) (node (lf 3490133) (lf 972885277557686328) (lf 3490133) (lf 3490133))) (node (node (lf 15235113123) (lf 1026926274868150312) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347394) (lf 1026930672914923592) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577847527) (lf 999889283538255894) (lf 16577847527) (lf 16577847527)) (lf 954848892238331932))) (node (node (node (lf 1368199) (lf 1053944576715079738) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1026915279752134700) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1035947769519194202) (lf 13893198023) (lf 13893198023)) (node (lf 1117028512710705334) (lf 7969885240535582031904) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14027202705) (lf 126453166162016) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 7379562420672666271798) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 747674507715854348) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 8191237165519779430438) (lf 3309873) (lf 3309873))) (node (node (lf 1279038238836817932) (lf 963856090620674076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953567392) (lf 9150503900445091135552) (lf 12953567392) (lf 12953567392)) (node (lf 122610177982622) (lf 7453250299084138692628) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375461) (lf 7969885257028256448574) (lf 3375461) (lf 3375461))) (node (node (lf 1026919682161262724) (lf 1026932871938015272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416071) (lf 954875279644983372) (lf 5436416071) (lf 5436416071)) (node (lf 16711983305) (lf 108856349229078) (lf 16711983305) (lf 16711983305)) (lf 102263909990440))) (node (node (node (lf 1155085) (lf 963880280748900424) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 837768495193604148) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 1053968765098475622) (lf 14027432081) (lf 14027432081)) (node (lf 3195139) (lf 7969759141945038684196) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 136348502573176) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639543) (lf 8043735279319965663286) (lf 8120639543) (lf 8120639543)) (node (lf 6510288969) (lf 936825693676175372) (lf 6510288969) (lf 6510288969)) (node (lf 3277119) (lf 7674728333653995716650) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 981879282806915112) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 105561572769856) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 7674728321559367811092) (lf 6913024067) (lf 6913024067)) (node (lf 3285391) (lf 8781650092559614853200) (lf 3285391) (lf 3285391))) (node (node (lf 2751782949) (lf 1035947767908483112) (lf 2751782949) (lf 2751782949)) (node (lf 99739700883462732043010058) (lf 9150611993433217990732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 999907975236206614) (lf 129207784521898) (lf 129207784521898)) (lf 9329164328)))) (node (node (node (node (lf 1138821) (lf 98965107228724) (lf 1138821) (lf 1138821)) (node (lf 129205167022243) (lf 9150395803058917769260) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 9150611997831264501844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811091) (lf 7453250302382673575962) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 981901276328181844) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 954862083492184116) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 76969572220940) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 7969930278730879074340) (lf 3293455) (lf 3293455))) (node (node (lf 729109) (lf 810733701276532764) (lf 729109) (lf 729109)) (node (lf 102816283967642) (lf 8412580091001303466042) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070875) (lf 6125012668180596998164) (lf 14967070875) (lf 14967070875)) (node (lf 3457357) (lf 7969885249331675054128) (lf 3457357) (lf 3457357))) (node (node (lf 2617548835) (lf 100064014286888) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167502018) (lf 954873080621727816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 87964688580630) (lf 15369543845) (lf 15369543845)) (lf 85771235426332))) (node (node (node (lf 303109) (lf 100064887291958) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 7822338316140471222316) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1053959969005453398) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 7969759139746015428640) (lf 8523800679) (lf 8523800679))) (node (node (lf 139277) (lf 117657073336406) (lf 139277) (lf 139277)) (node (lf 12148162708) (lf 8486529193584326639668) (lf 12148162708) (lf 12148162708)) (node (lf 122610110882003) (lf 7010483400919983849484) (lf 122610110882003) (lf 122610110882003)) (node (lf 3457321) (lf 909818389160460326) (lf 3457321) (lf 3457321))) (node (node (lf 6862900449933387776138) (lf 864776898818342940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 1026922978078392378) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034767) (lf 6272631656766815633428) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424599) (lf 999907975236206648) (lf 3424599) (lf 3424599))) (node (node (lf 55528894308389) (lf 918844280247222312) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486173379) (lf 109959619280968) (lf 127007486173379) (lf 127007486173379)) (node (lf 15503777959) (lf 909818389160312854) (lf 15503777959) (lf 15503777959)) (lf 981870490002604060))) (node (node (node (lf 598033) (lf 900825487650652224) (lf 598033) (lf 598033)) (node (lf 7449600047) (lf 94566456492076) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1053967664244621408) (lf 16040714439) (lf 16040714439)) (node (lf 16712122584) (lf 6272640672762163413028) (lf 16712122584) (lf 16712122584))) (node (node (lf 10403094675) (lf 136347495694347) (lf 10403094675) (lf 10403094675)) (node (lf 135252682399922) (lf 864791192469504054) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287348809) (lf 8781397853597086302220) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473717) (lf 8191264187117543702566) (lf 3473717) (lf 3473717))) (node (node (lf 10537361557) (lf 1053928081825988636) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 954868682575216704) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 855765297222058004) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506533) (lf 7674737355146901635140) (lf 3506533) (lf 3506533))) (node (node (lf 30239724216359) (lf 981901273039798312) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 8412697194487219961932) (lf 5973352521) (lf 5973352521)) (node (lf 61030076604459) (lf 122052099375126) (lf 61030076604459) (lf 61030076604459)) (lf 116557292929064))) (node (node (node (lf 42334217674757) (lf 109960223260744) (lf 42334217674757) (lf 42334217674757)) (node (lf 11215908654132681310224) (lf 864790092957876276) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 6051198665889813790732) (lf 5839167571) (lf 5839167571)) (node (lf 3383707) (lf 882795691481956388) (lf 3383707) (lf 3383707))) (node (node (lf 810733704834072708) (lf 810733698323644444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279119913) (lf 8412679167994082541622) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043093) (lf 7674728317161321299980) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178821) (lf 8191264189316566958122) (lf 3178821) (lf 3178821))) (node (node (lf 14966595743) (lf 819754091852234792) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1026926276613275712) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 7674737328758622568468) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 3825541157) (lf 126450683084840) (lf 3825541157) (lf 3825541157)) (node (lf 129207314784459) (lf 1053954471447314508) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438291535) (lf 999913472794427414) (lf 69826438291535) (lf 69826438291535)) (lf 954857688331354156)))) (node (node (node (node (lf 1204359) (lf 900819990092513334) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 8412535047308448284716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027432139) (lf 1117009264277127252) (lf 14027432139) (lf 14027432139)) (node (lf 2023651) (lf 909811792090693658) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 1117009265149542484) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 954862085505450036) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 999876089398607884) (lf 14295916693) (lf 14295916693)) (node (lf 3244315) (lf 765703199876530214) (lf 3244315) (lf 3244315))) (node (node (lf 10330573028833030750228) (lf 810733703289798684) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 34638576148527) (lf 900822186498523194) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 7231817312605183361044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211601) (lf 891817184522125368) (lf 3211601) (lf 3211601))) (node (node (lf 11208532131) (lf 981886979388424232) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8486466154184659615816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 65428391780423) (lf 936836688792256534) (lf 65428391780423) (lf 65428391780423)) (lf 819740897712504843))) (node (node (node (lf 4630618117) (lf 954865381221548043) (lf 4630618117) (lf 4630618117)) (node (lf 96768634470564) (lf 954857685445673004) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731147) (lf 1053962166686449754) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 936836688792453152) (lf 7986798647) (lf 7986798647))) (node (node (lf 401425) (lf 1053962168901124186) (lf 401425) (lf 401425)) (node (lf 1499191) (lf 8634112153373526245428) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 6272631652368769122316) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260715) (lf 1071947978161717286) (lf 3260715) (lf 3260715))) (node (node (lf 8043618172539877081226) (lf 918820092333621276) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 7896107289032050409536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701855) (lf 7305649324896429572116) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440987) (lf 972891874627551288) (lf 3440987) (lf 3440987))) (node (node (lf 125906229436579) (lf 109957605818408) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 9150620998433449492552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 792726996127137814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1053928084040663068))) (node (node (node (lf 106507) (lf 1116998270033264704) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1053936879261270060) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1117019159478976608) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040505) (lf 7231871364596804927524) (lf 1040505) (lf 1040505))) (node (node (lf 14161240211) (lf 9329164384) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 8412616117599299239990) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 7969759128750899150860) (lf 8120901719) (lf 8120901719)) (node (lf 3408183) (lf 8781650069469870669862) (lf 3408183) (lf 3408183))) (node (node (lf 10805813389) (lf 1035913684658733084) (lf 10805813389) (lf 10805813389)) (node (lf 6644359235) (lf 981890278326222912) (lf 6644359235) (lf 6644359235)) (node (lf 6510338081) (lf 936830091722686484) (lf 6510338081) (lf 6510338081)) (node (lf 3424615) (lf 8191291225207982391364) (lf 3424615) (lf 3424615))) (node (node (lf 10847144912193109426215) (lf 116556688949288) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13490512069) (lf 981896877409255500) (lf 13490512069) (lf 13490512069)) (node (lf 1630361895557480490) (lf 999903577189629974) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 6442778635))) (node (node (node (lf 81000834017446539126980612) (lf 1053952273296474184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 900818887963639860) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 7010429357724455305228) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 999889283538419748) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957683957892) (lf 981870486713860124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 981884782781349942) (lf 8120705081) (lf 8120705081)) (node (lf 119311374647496) (lf 8191327223218675843084) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211591) (lf 882802288551723056) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 954862082686615592) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1116998269160849472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 8191264177221939052564) (lf 15504007331) (lf 15504007331)) (lf 3539315)) (node (node (lf 32438747504683) (lf 1117018059967332392) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 9150548947436481200212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 6272613645666841002010) (lf 16040943847) (lf 16040943847)) (lf 1026915282369413164)))) (node (node (node (node (lf 1335435) (lf 963870381587218443) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 837764097147093036) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 981902374967394390) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 7674728324857902694426) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 981902375839809622) (lf 1302663) (lf 1302663)) (node (lf 31339638579237) (lf 8412697181293080428596) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295802005) (lf 693631312187310092) (lf 14295802005) (lf 14295802005)) (node (lf 3473693) (lf 7231916401692590342182) (lf 3473693) (lf 3473693))) (node (node (lf 32437539397651) (lf 8486322014807327686684) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251527134608588390430) (lf 9150503897146556252218) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1794253) (lf 720657307998093332) (lf 1794253) (lf 1794253)) (node (lf 3375445) (lf 1071961172301299768) (lf 3375445) (lf 3375445))) (node (node (lf 11476983971) (lf 102263037575208) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 981894676372734024) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400238163494748198) (lf 765702099425329174) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 900805696709787676))) (node (node (node (lf 11074183301) (lf 981886982677020730) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 963864886713696300) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8634103167064992415834) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 125353386082400) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680279) (lf 1116991672091082804) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108004270019068102) (lf 7969732107153134878732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457325) (lf 8191210143922015158310) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 954848889352650780) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228145) (lf 8633977051981774651456) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099727) (lf 747678905762365460) (lf 122610245099727) (lf 122610245099727)) (node (lf 3318163) (lf 1071978764487606328) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 109959619084328) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 954875277631717452) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 972874282441244694) (lf 1892553) (lf 1892553)) (lf 94567328481320))) (node (node (node (lf 1155211) (lf 954873081225707592) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 819754094670823476) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 136347898544224) (lf 14027448525) (lf 14027448525)) (node (lf 991297) (lf 8781397866791225835556) (lf 991297) (lf 991297))) (node (node (lf 5704687637) (lf 126452293746699) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558569) (lf 918834385984782390) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426865737) (lf 855760899175546892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506491) (lf 909820588183715882) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1026926274868412480) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7231979442191768993812) (lf 1859683) (lf 1859683)) (node (lf 3441003) (lf 8781623065464292442182) (lf 3441003) (lf 3441003))) (node (node (lf 1035927981061849222) (lf 1117010363385823272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335817) (lf 1117004865827766348) (lf 14564335817) (lf 14564335817)) (node (lf 131407411765419) (lf 936856480001851414) (lf 131407411765419) (lf 131407411765419)) (lf 126452897726504))) (node (node (node (lf 95118293049477) (lf 954875280517398604) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 9150485879449511854132) (lf 12953460881) (lf 12953460881)) (node (lf 14430134467) (lf 7674512144379207122956) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 7674728330355460833316) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044239291965458) (lf 85770363011100) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1414162721943142426) (lf 1116992771199860790) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354006204616) (lf 81367618732052) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457353) (lf 999895880608186416) (lf 3457353) (lf 3457353))) (node (node (lf 106113677910173) (lf 1116991671687872552) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 918844281589432392) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 720660604922314774) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 90068884532267570048622602) (lf 128651317035048) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478159274122) (lf 9150566961834990714964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 7305631313796454940698) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 900818886352863243))))) (node (node (node (node (node (lf 548899) (lf 98965106982964) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 7822230229749414133804) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 1117009263874277460) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7453232287984164061210) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 112159515197516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 8633995059783214399540) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 738667307118805004) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 7969885242734605287460) (lf 3211535) (lf 3211535))) (node (node (lf 729111) (lf 774704906270769180) (lf 729111) (lf 729111)) (node (lf 104466155454634) (lf 1053942376819408950) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224275482) (lf 972858889278242836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375437) (lf 7969876242132420296752) (lf 3375437) (lf 3375437))) (node (node (lf 864779649745649808) (lf 100062001020968) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853765) (lf 954873078608461896) (lf 117111478853765) (lf 117111478853765)) (node (lf 195719848296484) (lf 999883785980035094) (lf 195719848296484) (lf 195719848296484)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 100064887046198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510458380) (lf 8633977040986658373676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 117656200675414) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 7231871362397781671968) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1117010364392734806) (lf 1695919) (lf 1695919)) (node (lf 1387139475112755220) (lf 1053941275965521972) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 103367511432038939215151174) (lf 8191048000041778364428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 855775192826708006) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 864776896805077020) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372719) (lf 8486484160886587736122) (lf 106115691372719) (lf 106115691372719)) (node (lf 119860996178076) (lf 7969714097152671875092) (lf 119860996178076) (lf 119860996178076)) (node (lf 3539285) (lf 999906875724562488) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 1053947873035026472) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 1035937872303882312) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040911047) (lf 91263223513110) (lf 16040911047) (lf 16040911047)) (lf 963856087935844363))) (node (node (node (lf 1630343) (lf 1116994971498381370) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 1035922479141093420) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1053962168028708954) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7674755349754201849888) (lf 2039929) (lf 2039929))) (node (node (lf 936845490254913676) (lf 128649974775819) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015642841255) (lf 864791190456238134) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603593) (lf 7231871351402665394188) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305586188) (lf 981870489130188828) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115624206496) (lf 918839885556187200) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610177917086) (lf 7969759133148945661972) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391845) (lf 7674755366246876266558) (lf 3391845) (lf 3391845))) (node (node (lf 8412526040113556504708) (lf 1053954470104891432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 963882476886474828) (lf 5973286983) (lf 5973286983)) (node (lf 2040009) (lf 111055640920086) (lf 2040009) (lf 2040009)) (lf 105562176487464))) (node (node (node (lf 24740957921293) (lf 981894678989979720) (lf 24740957921293) (lf 24740957921293)) (node (lf 91880723694654925561987088) (lf 8043645206227906461748) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027399313) (lf 1117019159881777254) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 792723698129174564) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 136347898544139) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542185) (lf 954863183003811894) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967257) (lf 972854491232010252) (lf 8120967257) (lf 8120967257)) (node (lf 3309887) (lf 7453376411968333201450) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 94564442800168) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486529200181396406336) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 7969876226739257507860) (lf 6913024035) (lf 6913024035)) (node (lf 3309935) (lf 8781650096957661364312) (lf 3309935) (lf 3309935))) (node (node (lf 3288670247) (lf 1117012562409111592) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 1026932873683042380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 936859778536783894) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 837764098019508268)))) (node (node (node (node (lf 1204357) (lf 98964502642699) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 810742499382820908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1026937271729553492) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7674611231267590848538) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 116557561462868) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 882782497342144524) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326223) (lf 8191327236412815376420) (lf 3326223) (lf 3326223))) (node (node (lf 466977) (lf 8412526031313100505116) (lf 466977) (lf 466977)) (node (lf 35738356244535) (lf 9150449853951027707962) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569931) (lf 6272586620770541846548) (lf 14698569931) (lf 14698569931)) (node (lf 3490125) (lf 7969930285327948841008) (lf 3490125) (lf 3490125))) (node (node (lf 2885984291) (lf 900822184887795752) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 8043744296414825070664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 882793492458504214) (lf 125909249589412) (lf 125909249589412)) (lf 774704907143184412))) (node (node (node (lf 565253) (lf 900822184887795723) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 918828888426643500) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1117010363788755030) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 882793492458700832) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 119853210615819) (lf 3288473613) (lf 3288473613)) (node (lf 99517749035156) (lf 8634103146174271488052) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748167) (lf 7231844329804901122060) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162411) (lf 936839987327336486) (lf 3162411) (lf 3162411))) (node (node (lf 8043492070650799079562) (lf 7822320292945868685340) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 1053944575842664506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701915) (lf 6493992585651732906004) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490135) (lf 936859778536783928) (lf 3490135) (lf 3490135))) (node (node (lf 55528894341157) (lf 954873077803057192) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 8634103157169387765832) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 972868784883023894) (lf 131407143526599) (lf 131407143526599)) (lf 85768349646859))) (node (node (node (lf 598057) (lf 963875882433953856) (lf 598057) (lf 598057)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1117018059967332448) (lf 16040845519) (lf 16040845519)) (node (lf 8523735135) (lf 6494001601647080685604) (lf 8523735135) (lf 8523735135))) (node (node (lf 12013707411) (lf 136348770959456) (lf 12013707411) (lf 12013707411)) (node (lf 135252212596902) (lf 7527172402059630149686) (lf 135252212596902) (lf 135252212596902)) (node (lf 6510288983) (lf 765688906225369100) (lf 6510288983) (lf 6510288983)) (node (lf 3506485) (lf 7969930279830390702118) (lf 3506485) (lf 3506485))) (node (node (lf 10537361549) (lf 1116978477548699676) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 963875879816708160) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 882786895388934164) (lf 6510338137) (lf 6510338137)) (node (lf 3539301) (lf 7969885260326791331908) (lf 3539301) (lf 3539301))) (node (node (lf 56628540153895) (lf 116554675683368) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095364) (lf 8486484170782192386124) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098570) (lf 130849266139158) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116557561364520))) (node (node (node (lf 42334217805837) (lf 109960491696200) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132547092496) (lf 7527172400960118521908) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6107603027) (lf 6272559594774731063308) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 909817289648832548) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 819740897712603164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639541) (lf 963870384271835190) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043081) (lf 7969885229540465754124) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227973) (lf 8781559999676346351658) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 864790088797028392) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 8634112159970596012096) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 7969885233938512265236) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 3825606697) (lf 128649974775848) (lf 3825606697) (lf 3825606697)) (node (lf 129206509461699) (lf 1117004866230616140) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 999917870841004054) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 963864887586111532)))) (node (node (node (node (lf 1335431) (lf 900819985864507403) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 9150404810258172526636) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 981902372954128470) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 936833390257569818) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 116556688949259) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 963869282746941492) (lf 12550824099) (lf 12550824099)) (node (lf 14564368581) (lf 6051225687487578062860) (lf 14564368581) (lf 14564368581)) (node (lf 3277083) (lf 7453250308979743342630) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7379517370382741323804) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 9150485882748046737466) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 7305604288900155785236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244369) (lf 909831583300042808) (lf 3244369) (lf 3244369))) (node (node (lf 11476967587) (lf 102261024309288) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8634040106774604464200) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808136231) (lf 972865486348091414) (lf 61029808136231) (lf 61029808136231)) (lf 837755296490422283))) (node (node (node (lf 10000375941) (lf 954865384912748602) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470540) (lf 8486457131592242069548) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 1117012562409160794) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 972865486348288032) (lf 7986667575) (lf 7986667575))) (node (node (lf 663569) (lf 1117012563684425818) (lf 663569) (lf 663569)) (node (lf 34638441930791) (lf 1035926878798266420) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 738667308461096972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309867) (lf 7231979452087373643814) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 8043681241621995257920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909938767) (lf 7674584206371291693076) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473755) (lf 999913472794427448) (lf 3473755) (lf 3473755))) (node (node (lf 99517413499013) (lf 1026930672914726952) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1035937873914544200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 909820588183601174) (lf 1892581) (lf 1892581)) (lf 1116978478823964700))) (node (node (node (lf 221195) (lf 105562176995392) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1116987274044571692) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 126452293746784) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040481) (lf 7453232293481722200100) (lf 1040481) (lf 1040481))) (node (node (lf 1220629) (lf 1117018061242564708) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 9150485880549023481910) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 7453277316283856453644) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359035) (lf 792726996664057898) (lf 3359035) (lf 3359035))) (node (node (lf 10537312397) (lf 1053928083168247836) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 972858889278521364) (lf 6510288977) (lf 6510288977)) (node (lf 3457383) (lf 7969930297422576746566) (lf 3457383) (lf 3457383))) (node (node (lf 10847144912193109418018) (lf 981902372551442472) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14027399367) (lf 1026932871938179148) (lf 14027399367) (lf 14027399367)) (node (lf 13355938164155175485482) (lf 1071961172301299734) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9328918568))) (node (node (node (lf 95117487743109) (lf 1117002668079775816) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 8412616116499787612212) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 1071946878650089508) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248516) (lf 85768349745180) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639529) (lf 1026920777310273590) (lf 8120639529) (lf 8120639529)) (node (lf 136354006221012) (lf 693635708220522516) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227975) (lf 909823886718599216) (lf 3227975) (lf 3227975))) (node (node (lf 4362346525) (lf 963869282075574312) (lf 4362346525) (lf 4362346525)) (node (lf 97926681079912863791333380) (lf 7822338331533634011208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 7969930269934786052116) (lf 15772442819) (lf 15772442819)) (lf 3252619)) (node (node (lf 32438613270563) (lf 125352782102568) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634004080183119200394) (lf 963886876946251860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 720660606532976666) (lf 16040943823) (lf 16040943823)) (lf 1035922481624170540)))) (node (node (node (node (lf 1597579) (lf 981884780365135883) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 864785692898099244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 1026938369496318038) (lf 14027432133) (lf 14027432133)) (node (lf 1728691) (lf 6125057710773940551712) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 117656804655190) (lf 1433735) (lf 1433735)) (node (lf 1387139475112869924) (lf 8486484157588052852788) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 972894631594852500) (lf 7010456379322219577356) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3490077) (lf 7453277330577507614758) (lf 3490077) (lf 3490077))) (node (node (lf 50031738724379) (lf 819740902544556060) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 918836587021303866) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1794205) (lf 7010483405318030360596) (lf 1794205) (lf 1794205)) (node (lf 3391829) (lf 891820483057057848) (lf 3391829) (lf 3391829))) (node (node (lf 12013854883) (lf 900825483422728232) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 8634058121173113978952) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 792723697592205334) (lf 16040911075) (lf 16040911075)) (lf 918820090991050763))) (node (node (node (lf 13221666949) (lf 102263910301754) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 981879283209945132) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1026940570264436826) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 8191237162221244547104) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 125351037239307) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101254) (lf 8191093036038052151308) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3522861) (lf 7305793449980110340134) (lf 3522861) (lf 3522861))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 9150485886046581620800) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099679) (lf 7453232284685629177876) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408225) (lf 7305793463174249873470) (lf 3408225) (lf 3408225))) (node (node (lf 810742502000967812) (lf 954875276826345512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8486457149184428113996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999689) (lf 999895880608120854) (lf 16711999689) (lf 16711999689)) (lf 98965106622504))) (node (node (node (lf 1269899) (lf 954873077803057163) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8412535051706494795828) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 1035953267077333092) (lf 14027448521) (lf 14027448521)) (node (lf 794689) (lf 765702100364902436) (lf 794689) (lf 794689))) (node (node (lf 46732801187861) (lf 1117021359777448042) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 8412634131997808754742) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 882782497342423052) (lf 5973385289) (lf 5973385289)) (node (lf 3522875) (lf 972870983906426922) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 900814488306286632) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1035933474257371200) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 7453340371076686266388) (lf 6913040483) (lf 6913040483)) (node (lf 3457387) (lf 8781650087062056714310) (lf 3457387) (lf 3457387))) (node (node (lf 1035927981531652230) (lf 117656200593448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819716) (lf 112158642536524) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857656139978) (lf 972885277557686294) (lf 130857656139978) (lf 130857656139978)) (lf 136348770959400))) (node (node (node (lf 112711552966797) (lf 981896874993221643) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 900818889976905780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 8191020978444014092300) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 7969876235535350530084) (lf 3260685) (lf 3260685))) (node (node (lf 2214780949) (lf 6641602571436743295004) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276715) (lf 100064014630966) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 882786895388655636) (lf 1794139) (lf 1794139)) (node (lf 3490121) (lf 1071953475719856176) (lf 3490121) (lf 3490121))) (node (node (lf 106113677893777) (lf 98964502642728) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 8633995070778330677320) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542276) (lf 738675003700232214) (lf 195719848542276) (lf 195719848542276)) (lf 3449251)) (node (node (lf 90068884532267569981440010) (lf 136347898544168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 981901275455766612) (lf 1679437) (lf 1679437)) (node (lf 1958097) (lf 7453205266386399789082) (lf 1958097) (lf 1958097)) (lf 918833285130780683))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 1026919677798285323) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 129205167038635) (lf 810742497369554988) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104516) (lf 116556689047636) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 8191102050933888303130) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 963886874261880843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 9150503893848021368884) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522516036) (lf 765688905285681164) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 270357) (lf 7379508363183486566428) (lf 270357) (lf 270357)) (node (lf 104466155454618) (lf 1116992771602710582) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558297154224209946) (lf 999880487445118996) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391821) (lf 8191237171017337569328) (lf 3391821) (lf 3391821))) (node (node (lf 105563922088080) (lf 1026920777309929512) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377247941) (lf 8486457146985404858440) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 738678302235164694) (lf 15369789637) (lf 15369789637)) (lf 3416479))) (node (node (node (lf 106501) (lf 100064618856502) (lf 106501) (lf 106501)) (node (lf 1351104630041640972) (lf 9150485875051465343020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695823) (lf 1026938371241181270) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7453232291282698944544) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 117656804900950) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517816152213) (lf 1116991671688233012) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 6272613637970259607564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309863) (lf 882796790993584166) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 8412580074508629049372) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691372703) (lf 1116994970223116346) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 8191075026037589147668) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 936857579513495608) (lf 3359063) (lf 3359063))) (node (node (lf 29140078370853) (lf 1116998268757737512) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 1053952271081799752) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 882796790993436694) (lf 16040911015) (lf 16040911015)) (lf 963856091493089308))) (node (node (node (lf 335877) (lf 102263037575179) (lf 335877) (lf 335877)) (node (lf 4228243495) (lf 1053936877919010860) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1117012562812010586) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264353848) (lf 7969930276531855818784) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1204243) (lf 128652189450336) (lf 1204243) (lf 1204243)) (node (lf 104465887019174) (lf 8412580088802280210486) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526426882133) (lf 7453232280287582666764) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 7969885243834116915238) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 1026906483659112476) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 954868680561950784) (lf 106115624206496) (lf 106115624206496)) (node (lf 122609909481630) (lf 792714902036152340) (lf 122609909481630) (lf 122609909481630)) (node (lf 3424613) (lf 8191264200311683235902) (lf 3424613) (lf 3424613))) (node (node (lf 1026919682631049348) (lf 1117004865827602472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436416069) (lf 963882478899740748) (lf 5436416069) (lf 5436416069)) (node (lf 136354878750920) (lf 114354578456598) (lf 136354878750920) (lf 136354878750920)) (lf 109960223064104))) (node (node (node (lf 42334217707533) (lf 981894675969933323) (lf 42334217707533) (lf 42334217707533)) (node (lf 11215841098488869093392) (lf 864790090944610356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 941365585509941392) (lf 1117021358905032810) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 136348771008632) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 954863185017077814) (lf 4362543157) (lf 4362543157)) (node (lf 8120901705) (lf 999876089398886412) (lf 8120901705) (lf 8120901705)) (node (lf 3350935) (lf 7674755355251759988778) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 1116987273641295912) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 8634103152771341254720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 8191237155624174780436) (lf 15504023779) (lf 15504023779)) (lf 3482023)) (node (node (lf 3825541159) (lf 119855223881768) (lf 3825541159) (lf 3825541159)) (node (lf 129206509478091) (lf 9150621000632472748108) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 999910174259494934) (lf 1957999) (lf 1957999)) (lf 900814492802809900)))) (node (node (node (node (lf 1335429) (lf 837769595577647158) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 7379517379178834346028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920055308) (lf 1035944470984310868) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 679987) (lf 7453277323980437848090) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1026937269984591883) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 8486457135990288580660) (lf 12550856883) (lf 12550856883)) (node (lf 14564368595) (lf 909804095509020684) (lf 14564368595) (lf 14564368595)) (node (lf 3227927) (lf 8781623046772594769956) (lf 3227927) (lf 3227927))) (node (node (lf 729121) (lf 8486313007608072929308) (lf 729121) (lf 729121)) (node (lf 69823350956091) (lf 7527172404258653405242) (lf 69823350956091) (lf 69823350956091)) (node (lf 14698504347) (lf 693635710233821204) (lf 14698504347) (lf 14698504347)) (node (lf 3539277) (lf 8191327243009885143088) (lf 3539277) (lf 3539277))) (node (node (lf 2886000675) (lf 918836583665713192) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 963880277863219272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 891800691847462934) (lf 1892455) (lf 1892455)) (lf 810733698323546123))) (node (node (node (lf 1409392645) (lf 900822189384204346) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1026940568519573594) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 891800691847659552) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 119856096346202) (lf 5435957261) (lf 5435957261)) (node (lf 99517749035156) (lf 9150611980239078457396) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881991) (lf 7305631306099873546252) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195179) (lf 972868784883171366) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539944263818) (lf 9150485866255372320796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 1116994970625966138) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001999) (lf 738671706507608084) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359067) (lf 972888576092618808) (lf 3359067) (lf 3359067))) (node (node (lf 99517413499043) (lf 963880277192015912) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 9150611991234194735176) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 999890383049900054) (lf 127008828350631) (lf 127008828350631)) (lf 85771235885084))) (node (node (node (lf 1188989886728896516) (lf 105559559241739) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11879702695) (lf 1026915281496997932) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 125352782102624) (lf 1712209) (lf 1712209)) (node (lf 8523604031) (lf 747687701855387684) (lf 8523604031) (lf 8523604031))) (node (node (lf 14161191059) (lf 9060728928) (lf 14161191059) (lf 14161191059)) (node (lf 135252682399910) (lf 7896107283534492270646) (lf 135252682399910) (lf 135252682399910)) (node (lf 66526426882121) (lf 7231889365801174908940) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522869) (lf 8191291208715307974694) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 85770363469852) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8634040102376557953088) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 891794094777892884) (lf 6510338129) (lf 6510338129)) (node (lf 3359079) (lf 8191246189211708604484) (lf 3359079) (lf 3359079))) (node (node (lf 10846928735012546469922) (lf 1026937269984591912) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 114912455614661) (lf 8634058123372137234508) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098538) (lf 909831583300042774) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 117656804573224))) (node (node (node (lf 80999653353768227677749252) (lf 1026930675532202056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 7822320306140008218676) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 936838887815708708) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248530) (lf 900805692213231644) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543145) (lf 981884780768084022) (lf 4362543145) (lf 4362543145)) (node (lf 136903762026697) (lf 8191264172823892541452) (lf 136903762026697) (lf 136903762026697)) (node (lf 3342661) (lf 8191327239711350259754) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 900818886352863272) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9150639008433912496192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 8191246162823429537812) (lf 15772475619) (lf 15772475619)) (lf 3473779)) (node (node (lf 10920724719606218145828) (lf 136347495694376) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314800843) (lf 8043744303011894837332) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538449985582) (lf 6051252716781923729434) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 981879286095626284)))) (node (node (node (node (lf 1597575) (lf 954863182198259723) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 819749698637578284) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 8412697199984778100822) (lf 13758980293) (lf 13758980293)) (node (lf 2023603) (lf 999883785980280858) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 981902375571374166) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 963869284760207412) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 6125012663782550487052) (lf 14564368533) (lf 14564368533)) (node (lf 3293467) (lf 8191120071929467584550) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 7527091322972686172188) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 900822188511789114) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999919527894007962) (lf 7453178241490100633620) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293521) (lf 972881979022753848) (lf 3293521) (lf 3293521))) (node (node (lf 12013838499) (lf 1035930175722176552) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 999887084514967574) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 837755301926486044))) (node (node (node (lf 11074117765) (lf 963872584167505978) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 954857687458938924) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 119855223930970) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 999887084515164192) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 119855828156506) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 9150639001836842729524) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917878962176198) (lf 7231862344203410636812) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3391789) (lf 7453340380972290916390) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 918820094346887196) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 900825485033406528) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451415) (lf 8191093040436098662420) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490139) (lf 1071971067906097208) (lf 3490139) (lf 3490139))) (node (node (lf 125906229502117) (lf 1053952271081603112) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 1053952272424058952) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711999717) (lf 999892582073188374) (lf 16711999717) (lf 16711999717)) (lf 85770362912779))) (node (node (node (lf 352267) (lf 105561572507659) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 7084369478396991160372) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 1117021358502264928) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040449) (lf 7969741127546529169444) (lf 1040449) (lf 1040449))) (node (node (lf 3557007381) (lf 125352782102539) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 900819989488533558) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 7969786150348663422988) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391803) (lf 7453277332776530870314) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 1116978477951549468) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 8634058116775067467840) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 999880487445397524) (lf 6510223393) (lf 6510223393)) (node (lf 3359083) (lf 8191291226307494019142) (lf 3359083) (lf 3359083))) (node (node (lf 819750800901554310) (lf 117654187327528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270279) (lf 1035940071327137868) (lf 14564270279) (lf 14564270279)) (node (lf 131407411962059) (lf 891820483057057814) (lf 131407411962059) (lf 131407411962059)) (lf 125353386082344))) (node (node (node (lf 95118293082253) (lf 109960223506504) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 8486403092794760036404) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 5838725143) (lf 1026906483658653724) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 1035927976699232310) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530504) (lf 720657306387398676) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293511) (lf 936845484885475376) (lf 3293511) (lf 3293511))) (node (node (lf 6509830173) (lf 981883680853491752) (lf 6509830173) (lf 6509830173)) (node (lf 97926681115943859833552900) (lf 7896125307828606435400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772442787) (lf 8191291198819703324692) (lf 15772442787) (lf 15772442787)) (lf 3375481)) (node (node (lf 58827831877675) (lf 1117019159478976552) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456714) (lf 981901273442500692) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 7010483408616565243930) (lf 16040943791) (lf 16040943791)) (lf 1116987274916986924)))) (node (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 864785694911365164) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1035945568885276758) (lf 114912724033677) (lf 114912724033677)) (node (lf 135255098540210) (lf 738678303577374752) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695879) (lf 117654187327499) (lf 1695879) (lf 1695879)) (node (lf 1387139475112869908) (lf 981883683269722164) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1761367) (lf 7231817308207136849932) (lf 1761367) (lf 1761367)) (node (lf 3522845) (lf 7969786164642314584102) (lf 3522845) (lf 3522845))) (node (node (lf 85231410240267290920763402) (lf 9150422815860589019164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405495) (lf 954865382027067450) (lf 106115691405495) (lf 106115691405495)) (node (lf 1745101) (lf 7231844334202947633172) (lf 1745101) (lf 1745101)) (node (lf 3424597) (lf 909834881834975288) (lf 3424597) (lf 3424597))) (node (node (lf 15235080355) (lf 981890277923356712) (lf 15235080355) (lf 15235080355)) (node (lf 56630151012419) (lf 9150566955237920948296) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007367) (lf 90163711868950) (lf 15504007367) (lf 15504007367)) (lf 918820095219302428))) (node (node (node (lf 13221798021) (lf 1026922978950807610) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 8634112174264247173210) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 8781532972581023940640) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 125353654517856) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 8412553067204515938358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 8781388846397831544844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178801) (lf 7674728331454972461094) (lf 3178801) (lf 3178801))) (node (node (lf 10477894764999764770828) (lf 9150539909450900865052) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691323553) (lf 900825487046672448) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610177982670) (lf 7969741118750436147220) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440993) (lf 7674728344649111994430) (lf 3440993) (lf 3440993))) (node (node (lf 1026919682631049378) (lf 981896874993221672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 8634031101774372962380) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040037) (lf 104457765847062) (lf 2040037) (lf 2040037)) (lf 98965375057960))) (node (node (node (lf 1400971) (lf 954873081494143048) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 819754096684089396) (lf 16040583343) (lf 16040583343)) (node (lf 14027432137) (lf 1053967665586847844) (lf 14027432137) (lf 14027432137)) (node (lf 3162371) (lf 7010528450110397169700) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626131) (lf 128651317035019) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655849) (lf 9150503894947532996662) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 891789696731381772) (lf 8120901717) (lf 8120901717)) (node (lf 3211583) (lf 999892582073303082) (lf 3211583) (lf 3211583))) (node (node (lf 6375596059) (lf 918828887084204072) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1053947873035288640) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7305793440084505690132) (lf 7181475939) (lf 7181475939)) (node (lf 3506539) (lf 8191327257303536304202) (lf 3506539) (lf 3506539))) (node (node (lf 8486322024707295297670) (lf 119853210615848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 936857579513495574) (lf 130857656139946) (lf 130857656139946)) (lf 9060728872))) (node (node (node (lf 6346382602072256233604) (lf 112159514951756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 8191237164420267802660) (lf 3293453) (lf 3293453))) (node (node (lf 188437) (lf 6715389547731715719196) (lf 188437) (lf 188437)) (node (lf 105015911276699) (lf 9150611981338590085174) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 891794094777614356) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162443) (lf 7453340386469849055280) (lf 3162443) (lf 3162443))) (node (node (lf 864779649745649808) (lf 864791188308672552) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 9150503904843137646664) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 765696601867108374) (lf 195719848542244) (lf 195719848542244)) (lf 3473785)) (node (node (lf 102816082665643) (lf 6715425585324827770924) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1026937269984690260) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958065) (lf 6125057707475405668378) (lf 1958065) (lf 1958065)) (lf 954862082686615563))))))
set_option maxRecDepth 524288 in
private def p26488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cc013821b03f61abc35a87850e761b7c33f904500de040419c81350306389a0c4c15d00aa091c0c48ed71b72335417b818f019202ac01381fd0d621abc3ba87850cca1a3c3528685000e03ec0ea808906960e7c24f858f084e3c2418dc04507710626123805503120bdc0c781fd0d621dd435281e51fe10626123815d00aa13f46da810103ca02cc714810501fe3ba46a1831b0a5605ac3338187031215040608ee5093e3b9c21590528a573bac059852a86370ce418d90711dd50c6e064824702ba0154674831b0dc21b943ba873b0d1e1a2c07d8535011133a612385390a6e414a295c24719d2414c29c852b15f933a629b852915f9328e75b8eff1c323b84674823d00aa063c0f280b3043640140fc46a39c0a383c6518e0b048e0794029821b0d453bb6091902f03f9199e2138449089a199c77285951dd941c60b5824702a2150c7ca80c10a8e3b9c24f84af20a610ac772502fa05e1a52837c055048e0af46dc8db5191e079405982f7031e086c80281fc8d2f384c83690650d2e41ae6d581031d551a5e34b81e706761a9e0818db886770cec3539067820636d2353c24702ba41148358ff08d2f091c0ae80551db6371483382f701923fc409186970d4d41b66e781031e2941ae35287750dc141a60f3906783ca3bd2832d0651b560adc7555065857a0ad46e24e139c26040c6c145a78326097402185a6a0c730dc32b8b52a0c3064c0e05011a02207f27bac05f1ee9417e12c85fa8d131a2404440c3818610f405346618cc201ca82ec3c308a9169e2d381d89feb1bc4336468381123fd4341505b8ed61d42333c6670111416637987018f0a1c021fbc06107ed415e13c80a6a0ab02fc0c043fb80c20fea829c15d00aa032415e8ffea0a3009c03945f181121a2c39d87650be13e6e0f28f9b1fe11a1e3438088a09f02f411c46878d0e4136338804e8d1b1a34044504b893213ea824c68301113fce7f980889f373e6c135476b8f0e1dac308504784ee0d12822c2f7062d199e33381d29fe71a24371c7630dc5198e00380891fe6198a821c73b0d693fde02f8ff68ddb1dd43765041838640fe0ca82348df31b9c37c46978e761a5a81ec65312613f6e7ed901e8cc31984044503b832a06f281cc685011140de338867aa06b19645d5503388de14a428250318a52313a7f2c0431fc91b5e3c386d6a05f1d8c359502d8b6a070a815c7190dce1a02814c05b017608c437b5027849e075a355c7670d55406e80d8c669fcb093c7f250258caa2a92398c7870e61408e32e8c588ef71df43bd50218d16022238ec7870e393e66141829e8d5b1ab47cc82648d47063c3518ff0a03f0a0c14e501d82da0cda80dc65918b1406632d8c66a02f0d2480ac0b91fdd404e2268544a02302247f986aea01f1dd435246718eea19c27ffc0891ffe03ea806c0c1030d402e051833696df2dbc3298b70a00b1abc80282668cf31e1433c4ffd8d7e099a3acc6110eb21d0a37bc03700fd1a8e0fc86a30d431e1435746679ffa1a92330c6830f0619da001c6a10d4e1984333866d0dee000a804c6870111000e001804e8deb1dd437a50078d4e1cec37b4549888a1522802c7850d81400e030843b014d40063ba868e9fff1a3c7fec7750d0d3fee044868b04d21b0e33386c29ef73dec301400380060e8a7f7c05b029e3fba7fcc7630d293fde0ca82149feb198438884548de31e0c3784ff38f0a1a12097c05d025d1d663c48768838f1e1c3ac41bf837e003c0e34ff1831e073a35fc0890d7e1e0c3414fef806a01fa7f6c9670ca625a27f5c08f1fd3024419b4fe78086096c7f2c19303ad3f8e021825b032607627e8c65314510cc60088023037904ce02e8132865f0cc4050832e8dab3f4436a4fe189d6192a0cfc19d033e187a7efc0f9039a36b27eec11d02813f6e3bc86c78f0e1b1a252c631073a12927ecc28705553f5e31d864a9fab3e140124fd3806e0702368c7890da13f463c486c4858303e4160476d8eda18427e7c4630c051cbe34c871f8efa1c7a335c66b0e5e140a7e6c03b03813f2e28282f985f21cdc3a086da9f931c6c7e3c7890e5d19a639585030cd21cca7e2c71b0e4f1e243934fc381ae0a7a7e0c30706120a541074fbf853e3ef634c86c98efa1b227ddc3451f7309ec13980a69f6f17fc1a24fb5803e00842bc4fb38c6a13347d8c0f9094d3ebe12b820c9f5b09541074fab801a00841c64fa9832e06541854fa7860e0c2c02f819504ae083a0c4c44903113e960c1818102d20d027d1c2a7019a03aa25ec35d0979062625781889f430184221835d07f53e7e075801f03853e761338f9b8d423e663c186be9f2f023c04985449f2b024c05181809f2701141d9863d07613e4602284431f1f0ecc7c6c59f0b52187a7c5c28905513e260b585449f0f026404f80249f0b065c0cc861e9f07011422183b09f0318e429f4f7f889a029a7bec6130c3212e20c4c16b0a81060e0c4808f030512f6030844307e512de25e8615096d150e0b58180882301841ab8410879f10f402283cf06aa0eca29fc543014614fa7bdc16b087e1512208c41108760fca7bcc47b08fa18741548f77837606cc0124f7584b208427b9c19b04193dc63bc87458f0e1d127b7c3e10a11034e069812c9edb11d423b80249ed7066c12a81de9ed314a423785029ecf132c228839d0799) (q (ReplayFast.packedGroup 6 0x15fa78ac46b09861222784c6a50e8503d63a2857e81df03d400680ee91b70d741d948c191b6195446043958e161d6a1c5c38b00220e5277fc6cf05393bb630d858c9dd71aec2064ee985120c2a305c71d0e8a15f430584869dcf0a241574ee58c8212fa770c64105953b6e238849c870f0e1c2c64ed78daa3e6275bc20706153a562b485dc8a0f14b42834e5580aa01643b88e2988da1ccc38f84889c27095c1994e058ada15ac0124de784e2415a6e7c2070bbd36e610383049aa31aec39a4d1784ee180a17dc28305f534060ca820e998f016402b8772862f1dec3ad4265862e41941328eb68ee7157c2e9477188da1422371c2570602407234dc40b0d761a6a359c05b0172029a358c00d03791a861aa83d1076117ae82d85988b6300e404045ad8cf21bca213c3a31fea013a18ec56f0bb90c5e8328dce84cb0af415c8f148487162c28c839283ab032c0b38147025503ee0df81c105160aaa058c0af0066101403940899a2e022407d80b1016a02ac7028d0104621dca07dc0fb03a907f62bb826483ab331c3b8418f80420334067831b0b5a16c430f40fb9c260224300808920d634046dc80fa823f15e430f40fb862e02fc121818f00ae3544050815902d603ec7a286a11e8d03ee121818f00ae0bdc71481fd0d621acc800900f0dc6379c06482bd01f6047c0ea831d084e17ac2ff8f609aa302fc36f43178486063c18b906c846302fc80a814f006a08c4040851f1a8534066a88dc5021234026a8c10301fe35426f3cde5085a379a36fc15102fd0c5e17b86df062d1a8621686a09c8b0d841af861e9c73015c1228e290d1a001437c83a09c53015c12282f72021389e21e83b29c33094405f833f04f91da605d87689c1f0a1c1544e0b87a60eca702c6011c8937f600f80ea8ed340a411880370ed11a8635090389b73094419f81691b6b360c19946a184fa1a8410b81f89b57029423343178672419418b4785806a1e126c1c335051e0c2a6aec323014d33a60b88ce89a8703b407a80cd055134f61a683a08d4f17d4053408981121a9c77a40898112345e8338eda99d3097c7bf4cd58ad2178a044c089198f04340808dc49947101403847898046070a3c3c43d08cd1e1605e8155084202023c1c7351ed11df62c481c08eeb3e140e045ef9f5206f2091c6950bdd022683581e5011241ac059818f02461dce6708103191d022604487719c62040c6c8476f811e0cda3b6c44b06aa0eca091c21b0476048a3b4c52301051d9e1aa83d307211d962c583908df71bec347433b80ae08640c6833a84cf099c339435b81820602091d00503f10226091808886b30d6c1ac861e824705a4091476382be1bfa3aec52101e11d5e060846684cf1b0c133475581e21d4e29080ea81130b1c04446df83fa1a8436f42cf8106148c03f42c7858e185c16741d383a6401c1d1442782ca109a19dc23b0675198602986608e9f01147c74749816e41723a3c23d1f351d061ae8f908e77148c7d247378a423e92396c03b1f3d030e02280c28e57014c828407380a601ca0fcc05703f1048602a812080df014c03743e580b20f921f1c05907c501c6029807083fb015c0fe47238efa1db238cc77d0ea51c363be872a8e171df43a347078f0e1c1a35bc7870d6d1bfe3c19048800f1e0c00346e98f061bfa36ec6e90db91b3e37486ce8d7b1ba435e469f8dd21a7a37ec7410e6d1bee3a0872c8def1d0439146ef8e821c32373c7410df91a763a0869c8dcb1d9c3ae46e18ece1d5235dc7670e151ad63b386fa8d5f1d9c3a4465f8f12197a356c7890ead1a963c4874e8d471b9c38c46978dce1bba34ac73b0ec918463b986108d1f1dc4308468b8ede184232fc7690c21001e32f8006862f0bdc0ae8245062d1a1602190268ccf18e47f0466580be3eb229cc05f1f5d14d601d8fa287e701841f9408780b6021a041c05b0105075e02181d687eb01841fa43f980c20fe20efc04303bd076e02181da83b3010c0ec41dd8086077210ac05f0429083602f820c841f017c107421180be0842295c05f1ee5084e02f8212876701141d9408180b6020203fc05b00fd021602d808481a70174069412d80ba04b2095c05d025504c602e8130876b01141da43b7808a0eda1d8c04507610ee61ae8f82873f010c7b5433b8d5a07e2132c575004907ee36581898ece1aea091c15301720602044c18901123adc77f8e191dc2373c11e81e500aa063c059810101fe38e46ae80b9029e3fbc10b81f90d5e1e1436083b904c9047e02a8eec8113062419d8e9d1d2a38146d5805705ee0574064839f0246047c295813500ae08fc05c81fb0112150c76540898d5e1e1436f8685011107ee02b805b03fa07ec0c682170dee39521cfc2f700ae08fc1cf452b8202389a213c5370a6a3fcc18e439f8d2a1d8c35981fb020203fc10b8e27202a34f219dc18920ca091c19d8e0f1c16360c0f28057031e04047f88dfd0d4a03fc3ba8d170d62405410b81f88677091c02a833b05ee063c0fe86b10eea1a948348ff086773b5c0f2833b1db506266518189073e3a7474a8e05198e08fc02b82f70166009c10d81fb0d5e1ad43c2873b0d8219fc03781350272389c1dc8319847e09a2044c0b3047e022429c831907730ce40c1439f857a41bc6c1418999461a8c651869700aa05740c48e9d1d2a36ac663823f05ee) (ReplayFast.packedGroup 6 0xd0a07ec1a90b09014602888a10caa22aa044c06900a20be441280fd0a32199c04487a681fb014404a808b01fa1ebc3d38065030207d41ccc601069107d60fa879b0f461e3400e800b003616fc3d8839103821e2c1b78265835239ea0fac79b00c2016c00e800b08a21e7c2df8391084903f617c8825012e025404580190016060407683371955022604c809500ba226c2a0855a80d7323466e82b9198901a68408051104a02540458061003a0064005805f00d201ac04488af0f56226c459866700ca3354445818101da21a41c888b102ee03641b78d1e81130be4030805d00be022404a808b0032002c28081f5030203b4132878d0f6603f466a80fb0561099602e805b20f2342c68782b9101233d20fac0950116017433388a10f4e06040bb87c91bea0ae46f8406b812a022c02f805d0b9201ac0fa86670fda22843d3818103ee04740bb8df283eb0be404a808b0032002c02e81f50f1a04740c080ed1c021f2415c8d0a83eb07dc04a808b0032002c0c080ed194e1ebc29687b880d70254045801900161fbc44d8667030203b468c406980d2148c17c806b104907ce0e685ea80d7025c04a8061066e0994035907707c221fc296888480d7231c459852d11c101a604b809500c2017c2f085ff066e0d02032c4ed20a5014602880650a3a0e6a033c06719220ffc64640678802100c6ed4065904a127c17c8099012e025419b854700be01741cc806505ee03e46db4051893e209404c8097012a006c02e80670a82014431b81df066e0e6c1cc8065062a207c08e87b880cb3c646e982b91d75014624f8099012a019c2a088250116007402e864b00d613bc1d881810bca03e43e480510f5e14a43d5405182be018402d805100be047408d87ef115e14bc0bb8d89190636446c781f303ea019403483510cc51f266c0810d1af5179607c8dcb021a365a035c2f9093e026404a80670a82209402e806b0f46223444585290ab704741ccce171b0a0ae4703406b904a019c03582f90c96130424f8099012a15041cc839b873622bc29b88d2873714a429888b8873318d41428097012a016c1cc855b07363ac415b83371d75156e235806100be01742538d851b6e1ca40fb821b0ed634446de855b0bfe17921cdc097012a0ae415e83371e310e666738c930572332217cc0970036075a035c49f013202542a0828500ba1fc43c687eb0fde047423685291c2e14146c282b705f1019e24f90830c96130428c88250c6a0a1402d801d0016017c28d85c5071a019c43687f10f5e223443f836b00da11ac45f8ccf03ee231a033c51b0a32007400585c5071a02640458467104a016c32a87e900ce1e8c43d885f00da16fc228889106da33aa033c885093e0264045805b00a20074005805f003601741d88467071a019c3cd806d0b7e21bc0e087c906e206a465b406786d6114470d8ddb1dc63d2c675815b019207cc0fa8399073601ac03386628fd3127c04c8097003a002c00d87eb0fd216fc2dc85c50fe60e4c0eb87bb0fea0c6c3f38371039a0e7475e508381320254030805d0c2a151c28b5081812e0254045851d066e41fe0c083429cc307041b781a91cc141f6228836b1ea541ee2e284f2a0cb196483250799936320415c8c96a0cb194c46948bf80c2017c66a85e3117e156c1b8868f8d1e414637b84869f871bdc3474e018f1a0254045805d0fe206040bb8df49957329c65582f720a137be2bf8d0d8d5e1b2a684c2811f851e46140829e81fb018402f805d0f2233543d981f71afe343407e8df28f231e4410b800b003601740e287b1035a34246f780fd1af937fe832821d1bfe3802832cc81192e0af464e505180b601748328caa901304f46bd47d9866e0d123dfc7bf034e06b43ec47bf8f7e06a44044e5f835237da68cc7ab116607dc653c05f20a2329c09c813b1a31329e828805b00be31b409b8ca69a2334443d94e4b9cbe366c15e8e4aa0ef22bc32a88b890570f842814825904a1954415507599ea31a409c8cf6858318d4160507388d6132424450718c6a03e426480d9094e3f14244506f88da136406d906d891241ae14f90698d9e1c923aec05b0032002c02e875d02ad419e02d805f046d37fe6ff82bd1af9419668582bd19ea35ec09e8c80a0bb167430f4d0b80b601746f88d0b027a325a82dc1a91e89414602d805f00ba32646f9813d1a19207e45c8315103d37de2af857e9a3b016c02f82770469344608e88b29957016c02e8d1120a2347409d8caa9a2334446fb4d0f80b601746fa8c9b027a343a82bc52d0a09414e31c864a9a23344409e8c9ca0a304dc09c8c72a09309540cd81d8939f093c82249bd8072020a4d6c9cf137a0db44d641a18342068c30f504583260762705c3551c1540e61fa851b07f540be05f902782d2029a80ec0bf02d6029a808cf23078e3cca807cd53078e3532803c44b076d401612685dd041d4006126822b1feb06541064ff38abe160a7f8cfad014e01741854c7588020ffc63a4fef808a12da7f0c3cb078e37727d7c03b01e13eb602f8257014d3e962ef8fa09f4715c47cfc63f0c3d07e613a80790469063611d818d043207e27cdc4af1f2311241db48db8886236a683cd051a0e12bc67f4f8f8176020a7c1c15106853dfe0a982349ee70c7c14783049ed7094419b4f61839a0b6c7524f479d5e0adc6d64f458aba))) (q (q (ReplayFast.packedGroup 6 0x1141e183c71e3a1bcc08180451bae0f0c45046f3802e002437946f190ea1f2c02180170026002444e849f09da1bc44518109020633e46d3884101d9228e021801700123a9c379c5bf07211bc605a809b011a011402183c7005a204c3788da51d52040407f842b069a388c69d83a10302053c3798135198619e465146f1805a0f1c05a80450086040c16f8da9009e10ac1a6866d8cda1bc41d048a190260b7c3e3489da0f621d244dc0451e56040c6f1489381b61232448c045078637840808e428faf18ec3eb488d8a3e0e3a3e7c6390f9d222e1b78e52910b0a7c441cd0d0af921160fa8f44901f0a040d5855d1e8a18cc3ac47db8fb6227427188608fb71334268886a8f9f011423884ba8f971f2c32587cb101e220c02284b70c6e18ec2e288850f9e1f1c3e087db073a2112442c04303ce07b476786011d41220e02284b700863ce47958dcb1d62128432586370c76228c40c81cd0f9d203e04f809b101d21d604f809b10ea220c082880f1b95220e43a809f0136203c79c4875813e026c08181111bda203e82985468f9721d440787ca90df21bc0868101020e33ea437c86f1a36040c67b486f81fe04246c5480f813e026c2a2886f013e0234407851b08cd21be04f809b0a8a023441bc51d03011f2e3e58875013e023441b886e9103040471b47cb90ea1f2c437887b811a027c23386010e751f2e43a84f30c72011425f80430c3221ec40785fd0c0216cc2df83490f96079c0f28efa90eb027c04d84ed0a8e21d243fcdcb01fe355a43dc0431b5e040c758487587b621be79a81031bd521b60d58e7e90bf229c32a889c909321dc32a886a908b01140218f2b1bc60ae476448418a460e3241fc22b04f920f606d8f990d9a1bdc839483ba0d23e6241bc51f08cd20d60228dc3020238ba412c1e503c6399240fceed05511fe607682b08f7b1fe416b82df0f791fe63e082e90ff11f5e021828705991f2e00b80090722011402187d10f8e1f2c3eb87db0f8a0dbc0bc8e3f1c4a165471d480f901e371c0808e32901f04340818d928df718c437d84a4901316fc0e147f788d61fdc7e28fb28fef036c78a41d18a1e0fca001c00303a11fd610a87f3851e0c1a3f8c453209a1c523f7c011002e00740118f6d09391fb622583b28fd716ac82247e9812602442fd441988321f961ab83f28fbb090405690088f9b067c0eb47c982c640823e1c47b06ca187a3dfc0cd001e0a2c07547bb85de0b9c4bd47b9871200ec2c647818d9e1e0432347b588e21ece320861e8b070dbc24687210e4a1abc36785830c1a0a823d8c36f0f5f157c2be47ab8c0e182483647a791b612fa3d1c36d0af91e7e0b48fac8f2f0dbc305478d8aba15f4203878b8dde1d2a2f2c28d01c20aba2adc52d0a0514be03e8234873700e404342f99d263aac2e58eb2856f157c132c57f03eb3bfc3a6409980b6017c0db823680d73474028c05100d621143f2880f012e002c00d81d70f860b8404c81cd108216d441f81c10352367c4078097012a0af419b8e6881331f94030805b0016017c00d8e9319863aac10d821d1d32393c30081c10b1610947568ea707fe20c2035c097012a0cdc03540898b963a8a035c051101e0be403585b910821f94005801b0b7e20fc0e087c30352073472782b71ca101ae17c8051101e026404b809503ea192c31b806b10820cdc42488430bf617a404441f580a220f417c880f0132022c00e800b04ca20dc3338065106a07d4417852310620e34233839a84cb1304028883d101e18d4132855b0a5e148441a455b8a52147441d452f88d614bc0b9805b094e1ca4386871d0e621cfc28e84870ab220ec1b4844f1ed2019c29188308a5f016c02e815701aa148428e8835107611ac78a85290e361c9c2534265893e014441e880f0132025404582650a3220ec2a081810a521792132c05103eb20d43cb80950116016c00c800b00ba060407680d920e902266ea8dcd056a36c2035c06100be184c2f1406981b241ca028d06500a22094034851f0a3222d43fb806b0a421ed2035c883012e025402d805d00da04746408c9b056e0cdc64e4069a0ca01444498069011223343fb8825012e0254030805b0016017c00d805d00d6146c29188b50f6a04740fa88dd19aa23540e0833703ae1f740d48dff1c9507d6142805f00ba07dc7068e091afe153c15b8fca80d7117c035408988da146c45a406b8fee025c030805f003618042fe85e111ba07dc0eb805f0fba01ac2da88d9039a3a4c0f68e9080d71f7443a88930fee0074005805f003623541c88e6080d34194412805100d20be42e087dd1106224c3fb801d0016006c46a839303820dc40d4852e80d3220c44988cd0132025c045801d0016006c43a838d08ce075c1cd4051904a0264045805b003a002c17c806901121484028905321020194260852308ce0e340fa888d10da22bc43f846d06d6121c035871b1f8e140c200806704ca3afa1cdc45106d63afc6ed826585723c820fac05100ca0224290801d0016148c1c680990116119c00d81f50fd6217c43d84510b7e22440e087cd06da09920fac05100ca209417c80890a4200740058523071a07d41cd878b10b216fc2ad837110dd1e2e2df855b06d60dbc440455b8016006c2df81c10a5e1efc0a882b08a5f39ac6d082b91ca50e6e3f3804d0f7507d604b8095066e) (ReplayFast.packedGroup 6 0x34a283cc63909da12d283bc61f060e18ec19a4f5d873a3d7283ac6370b66187c1478684a0e727ec0d58c5ea0e327c40268baaa0cb0d8c31c84be8ab711b42ad504d88fa187a1cac55f072a1ec2817c46d0ee23f2424350238abe0e542be5009988e31945dc8c2d073a14a47ac4fef8ca624aa0f9c62b0bd207ca341c0b70d053f2e13b8fc507f6004420d8239082609dc1018e1b03853f1622d8f3b888e180a78cc6550cb22cba77fc27504713bee549865515153b8e77186570cba313a771cb6b0caa2d6a36ac2fb0daa407a1cac3950ba5379e00a81951bce08e276fce650ba92d465a886570cba301a5a8cb470caa2d2a2eac5610bd217525a6cb510caa2d3275dc1950b1929ae5358aa90cae299a5b8cb710cae408a5b8cb7116bd0b4e169879096e319545b84ea385b21e42750c1b90b193996391875a9cc3059c0534e51989e194c6264e4b9652194c5934e3f87aa0f6c25b4e3b872a15fa71bc89109192d263298b4894d7197432a8a6a9c4b032c07944c389aa135c2618b969c37180c12c85b50bf538366028653180d35e6329894e9aeb194c5544d259a4a35d42a88d789c0f096430147f1816a1fc2121c03f04851f7602987dc8f1b0db43c64d05816e09aa0c7c44b031d1d2621787488e8f02cc3a348c782ce3412018c031118d20960f388248f770bcc3dd4ca3815e328a700c251205d37fe23590709bf705ac2a34c818852320247ec16f11f933d60b78cf48e5702ac3954df585120c12459c5a111651f3e27587ce8a5709542954df39bba020c6f8c00f002237ae10780a507e900062ca80009bc7015402b82fa9bbb0244049820f00460fd26eac259014d374e22484af0d413736113840d0e1f1af43874dc3835a089a6e0c0db20e536f6385857e9b6f093c0ee4db18e8a1aa26d4c01f001a070a6d3c19303b5367e05980009b2718741664d9185120c1a001c0bd0109000600080029b1311346c2c1710a89360601d80f29aff0dc47f94d7b8c62189c3168c649adb190431f83b49a370c2c1158fa69a330dc41b789aa839f2ed41b68be88317062c12381ce9a23162c687c1950381342e02689fc9a0f15cc0124c81869e0ffc1f1490d86160cda481c5a50fd919960cd866491fb111464048f78aea0fa42ee48e991d223dc47e81ab120523de0d381a9121923a647488f7035a23aa682c1490301236605f81869173081c11948b38c2618640cf824f03b122be0818d0490f7132426684d318090b3e0468009059d05ce04f808d077622bc0b9887b078a0f041e18ddd11b237a243dc173115e22e41dd809f011a005c00488b307760f041e1809b011a148c43d81811b2521ee43d841d1b1922ce23388b307820f0c6ed4cf788da121a67ac513025933ae0de858c82e703fc0b94c839e763cc42e58ede915f05cc02288ae9173041c0b948b18a46119a41ac64105a11f6e3bf864682e71f6c0b988b90776011443d8e2e82e722e40b988348fb71f6c1e388b9008a35ac0228ddf020222c472048c7843e01ca3edc0450fb63c7445cc3c307821f6c1dd80451172370443d88c6916712541c648a18b160aba448c7250d9e0a923edc3bb0fb6011424a88911906353a448c3bb002e00243ed8495071a146c45084170a4610744488527008a004c1e18d531b8e3cb470a80f30946140445982a9112e333e30e8617097d32761e283c91e391f6e66788910a4e3fbc1dd809f011a119c20e8c9d0fb601146b683c11ac932761dd8c9d199f0114662ccc5078a0f0c7994cc59e520f2c7934cb7835a32be1528cab9a1a1612641c0170012320c1c6489191221bc44648ca78ca6233a3bbc6470cbe1dda64ec09f011a3272650c6190c2612ea64ec4670a3e320e00980090a4603b2640c5130a89238624b84fa91bb23740f181e91d9a180474f48dd9cae3a2c0f286011ccd236620e846691ab195447148bf8d8e0a92448c8910776027c0468045117e354c6a78467078210746a648bf917e22441dd84e311aa21ec79948d587761bc402284fb093221ec45c48bf87761bc42718835078222fc27d8499119b3704463c1011c5922fe6e481011c6922e679388b587823c82459c01700121d92457c0ff1b8522ae4558dfb027632ba455c13d026e3282448c8ab11220f2c1e183bb0de2011427c8de101fe35b2455c09b011a22bc44883cb07860eec378804509f2155c7214891878e0f2c1e183bb0de2011445588b11122412c6eb81011c7522c604d808d115f05440c048ab87960f0c1dd86f1008a22c445788b301fe22ac6f048b387860f2c45888af07761bc40228d6d115722ac27d48b1820e040468348af808a363c07f8d209157026c04685210301228e1a883e29143026c009889d8a4604b23e0c1ad0b09109e2ae86fa800b0bbc3e04001800a000421348758aba15f2420c27706911bce1e183c71e391bc643a809f0136023402280430026002432486f10fae0b3430e86f301e2210425f8545106f20dc437489b87860f1c6af48418de622723e5c2e91aad1bce43a87cb013e026c27584ef0a8e21241e1889a8de321d43e580450de21bcc1e183c7108204240818cff0932375a420c0451b863c7407f84991a9d1bce43a86f109de13ac04f809b1026218407c88a11b9614642a046f190ea41ec3e586f10b7e21d400b800909da0e4437988130f8e07342dc88708de7)) (q (ReplayFast.packedGroup 6 0x285c1b88f87053e1b2c36686bb0dee42727c3c2d512d128b651886551459220e06e86590cb6194c4418f8700da313c827c1ad06e2413a7c3cb4517ca3dcc2af81ad1bde31f2441c6530cb6037450f8a4f14623dcc2af8371142e220c75147618ec235a42df909899d7008c0088cea9bd7029404990a69bbb15842f485cc8ec31f0c1ef90af2162157c1b890b300da1d826bac06d081935a632c8d748ec310346b487088aa7154c3b0851d1277250432a893a8ec3154c3e18deb1f0e37743b08df198221954601476183e20f7c6f887730ec21af46f981ad044e01b45e18655177537ce51b8655146537c6606865517fd37762a98efa9af3194c54945538f8637ac7c381f107be154c28e8d791b9b25544a5c655129535e628e89470ee61d6c385893311d235fa499c9370caa24ca4a3c9510caa251a485c9130caa242a2aac6591af1154e85487c31bd63e1c6f88df31bba07c41ef813501e642d406e85550a1e154c85690bd06e23bac32a8a47035a01b46e64eeb94a631cc0368eeb0d9542f65ec865517d531ce5298c731609155606e81f107be143c85685530ee61d6c3af86c90e161c7c3778c7f06e235fc203848d035606b42aa896498ff31f432a8adb18e628b263eca3115c231ce0d688bb85020a8a34dcbdb0caa2fb22a9c06107be42e42a986551176290c0368c7d0c9e19346398c7f06420c8c22380a68aa7313c527806d18fa154c2a7869b028942ee6308655189942e65ea90b78caa2f9285ad0b5204b409455c50b587be42bc3b9875f0dde42c41b8840d00da42ce5068655140d42c65448655150142be5588655154142b6147831f060d42a63e18b4d1bba42a41fa8023041e093412c86030b8a119a854c0a5214f09f479d4deb803e00846f54f879be23e1c0118ceb86ca0d5c6754f8787ea3e1c0d18195205b16342e0838c901300dc04047c38a3614743e190a90a1e0c241858295051e2024853902d0669202604780a307ea00440408809046d42a628d87c30a3a42a2855cd0d054542a68168b4c9fdf196c7f750a58e961d3436786f7214a0a8a853c091014a09c41fa823500220202816c2771e7608cc11a83f5006e008c0408091017a345c81685faa14b183c24550a3817a0202850c6f70919413e6bf8e1b8f1610323e1c51b0f86383470d8b509c1b3834492c6550cb2304a3e1c51b0a3a1f0c286850f0b7e386c4928b709c37080c2df82771e7616e41fa905f0022345c2e281c3209e119a492c1f107be29ac77187730eb61d7c38f86ef1c3642844a78657124942862dc80dd07be07c477187730eb61b2410190a10656428c562879105aa2682851c65705a62bf2195c20303fe0a3c3fa832b20ed42861b285789c37197432a892b168a03741b8909c8f871f0c28d8b4d04ee3cec70d85c108ce03041a4509f85aa269a84ec48d0aaa101a3e1c7c32137420463390978caa315a840c6590ca631625a1cb430cae2fb2811c6530cb62d148118b6a9ad31c2c2be47c3840607fc28d851d169a09dc79d83f500420044079909721321f0c06e8d5b92ae19544a647c387ea0d5c5a681f107be426c6268bdb18b6157c3b983710eb6359c327864d1ab635a417e905f0602420457d82810c5e1c8c2358c230c7a1f0a84dc65518c22fb43b983710eb6359c38f854d0919426655d8655154d425e10181ff03e20f7c32c86531552253c62780dd0ee61d6c364850f1d46420457e4f3b88763cea844c1ab1e891e36228878ca10f1144203502386e2408a7e5c35d08860fd27aec5d11eba3f2c80cc5bf16993f2e2e8851b1eba3f2c20d8235046e09c46d490189f973d7420d8b4d046e16fc7e550199b06028c0b683fb1f52424a6c1c12d1b053f2e1828309052a348c0e14fc5851e0cac1824f5d84ee106c11a45d18a36174242bc65d0caa215a19ec33d0ca2215a6f3c63d0b65349e2f48f5c982f14c460b4d23801a004409680a307f52d2e3ad870b0f5d174629185d121122d2c5a88b4b169a07c41ef85c5169626767718a6b16e2157c3b983950eb61c2c2bf81ab136619744ce4b4ba10e422c03082771a2e3f1420a83fb1bce424c11c45d18ba23f2c5a84b499696195c5a44b4b9696196c6094b6f9f4212da2e8c1f11f9617445354b5d96de195c80c45d19f422dc42e88b4d969a2d6632c865b0ca62d8a5a6cb4d0cae197462d4b4d96e619545b045d187be104c20b85d1169a195c32e8c37184a253c23680dd0b7231542b085d30eb61c7c24484c50b8a2eaa5a6cb4d08d62d645b18b530a6e140c39a86e50b7217545ae4b598caa24ac5ac80dd1f9117460778183096e130427685d10cae197406d8bab129e05d468f8d21077a348a2e8c1831a4e2d8c5a980db08da1224390871b0dca3f1c2e890958c9a140a693c6551256036c0bb8d270a9e348a843c0a10146421a849c0110385118623080a6a12311ec012508f8c7212d276fc5610c563b7a846c6f70e95422e2238259210d422684480a5049a104c70d5089842a068c0ca84170b19421e10a802307f5421630c8613096941ce23685610c5617543ad875f0e461bf413f90730ee1420e3bc86c70e3a0a7c30784889f933da47e48f14a1030c7c3fa5073822a0c1a448c891091138a626a8e290ab50efe3ad871f0e32122c24483bf0b2d3d7629b8f5c93f7255460889fb18c641cc58280dd039a) (ReplayFast.packedGroup 6 0x170451682e50caa314c61a8ba90ac217a43158ddd08da0efa172cc4718b627f45dc846d034e135424487210e361c940c48fc70d9e088c3b882a303e2429a0f9c22905a60b943e186fd072a195406e83df11163a8c34586b90abe06b483c836f0e4611b42e285b915a226cc5d2828103e51c8e2e28b9a8d7327a40d385b90d711a2e32a8a3d1422290c23682810c5e157c34587230dca1ccc84a85cc9117195451690bb035a41e41b78ba90abe16ec6298b490afd0e5611482d305ca1f0c37e80dd07be222c75188911246157c0d6907906de17145d583951741248e1ef8c4f187a2c047e4846d0502309c5b784c1213a41b2448c3df1482292c5278a1708da3f242af828114762dbc2608f8709121eac7e1488b81ba0f7c6238a2d2176316c0d6855f072b15fc23687430e963f1c37b85030a9a1222172c2d304520b946758deb07f50b9616986fd01ba0b9432b86551dc62d3450e855f035a24cc151893b050218ec56242e5a17a0b4c37e8229082604d46f583fb0046008400881c501e603747718395035a34dc69a854f05ca2d8a1caca1f0cba292a13ec093014a09f2169c7c30dfa04d41148fa107be3d741fb83f9014a028c21d84471e76008c010801106c60d941ab8d17025a03cc6c181f1045616341698657111641dc83290750b8a09fc17e8891072a2ccc59c846b1dbd22465aa907316c9222e5a189a711162da2169c13507ee02941fc80210146360c0f8812d06ae0d941b18023088e03747d083df1122419419590750b8a248c3b983950eb62b5c1698b3e92472f946138c5d17620e741b58d5e91232d0c4fe8c6111170dc40d590788f871bf406e82290c8a194c32c87c3169a292c61b846d111617044f88bab034e0bac26d8890911719643298a4b07be313c2af81ad124e313c52581ad20f20dbc5d580dd026a3e8449185bb1ee642b48248c551a4638940df8d291a72165469947c3826a08a41ef8f5d07ee0fe405280a30876111c79d802106ca0d5c68b8d8303e208ac2c690228ebf02e403f46fd826a08a46b490bd1eba29ac37e84130f851bf653583df0bce111c1fd836306ca33ac857855f0b9a1d6c3af871f0dfa4264751888b0caa296c54c862f08da140c391853704fe2a5431c861e91172a7c554846d0a06153406c84888f87180c85f857b037e426475185c50b72105c6db90b3111619544bc8aa30f86296c0d481cd1cb5222e4be8ab514be29f40d481cd111542fe84c85bf215d42f609a82290a4942d632c8aa8a14f045413f830a9b0704b46c1455b9bba2a742ad8aa29b07360c18450a583e21dca850c4dd0b0541ae835848c8d732bd462482810d72377283cc0dd214a3fca827c0db1fdf42843a54eeb835625a2751c28f1ee60c7c31d8665059138ee31d82c89c370dc42be47198eb61c642cb42298a3608a242dc17310b530062af85b90afe2d246004dcd85020a726adcd0d0549332e31f82cc98fb157c2dc857f12922d263a186ad1bb924ee151860f0c961304244908d0afd24ce2af8dee85cb06b44f882e5054a1b2c3578ff320b60dbc62a85bb175524ae8358dc0924f179c71d85cc9247157c06e8def1d460a94175898a921708743b947c3955217a455142d38d920b4a3c5c6af0f5d1ae63ad86c90545154e206850d8f161eba114c51d0a1a24ec2868df10a1a08a42df8e0c845314343e183df1df6154c32a8bff0abe37cc0d68bbb00da36f435c87090eb608a420585cd04c2113c482c5e70c0522ee01b80868aa714341ef87c30aa622ec77d8bc3182628dc606806d035a17145c5836d1c363fca45dc6451692194c7b98a93146e3034573855f035a0a04132c2d904c9143628e850d1b9a147428688bb0b7e24062aa8d5a91771f0c2a9851d0a1a242c1ef88bb1202241449989230caa251c2af81ad06e235fc3a186ad0b9a19340df8e7f071617144a649239ee6254448e81ad050235fc3a686cf01b60a8a482c3df120a248c32b89270abe06b41b88deb1afe0fd43a1802300220d5c35681c51cfe19342e64923925619744a74905926e195c4914901920a195448048bb8a3a3fbc3298f73120a24dc4a8891d035a0a0416c876183ea35fa286c50d0ec2220e2df909a8ec31f0c2a9850d204a03741ef90bd0ec201b4441865516e23dcc62581ad06e210343848af90d9222ea441c0dd18be0dc47758f7316e11d865298655148d143609a85530f861d8406e850d19d60fd40498447010a16d42df8deb1e763dcc2e08db711061a6c516806d18fa195457d8c5313de17a40e68cca98fb2ee458389fd18b613541b581a705aa38da516ca550caa2922441c6590ca62bf44f88a4b17ba315416c8557839a01b4661450d8ec203742a98fcb0f860f7c4418a2d0aae1954286850f061609fc1478c7d00da413c6268af518fe0a7c36586e51bba16e46244c7f85aa27a263ec65517b642e456d8c7f0abe06b431786cb0d8a197c357846b1fe62f141b7907916f5155e51683df0f86154c3b0888301ba3f2c286850f061609fc1478c7d00da413c6278b01213a0a7c36586cd0d761a7420585570289427616a89f498fb2fb45f28bdd18fa06b436586cd0d5e1bdc7f98f1506de2f1c83c8b80945b0f7c3e185530ec20374516850f061609fc147909d0caa290c50890a7053e1b2c3578d7f215306ac4b250a785aa259284eca4f1496)))) (q (q (ReplayFast.packedGroup 6 0x26dc50b83f906c600440118fa1039e077c1ef8ceb038a0d941ca909b0b72171432a8882872b30cc62b8a471896316451d85b90b8a06b46108c51174e14dc1ce8e8686cb073c840426582ee05020e7c26503be0f7c4db8fa10a3e0fdc1fc843b088e008c008836306ca0d5c2df85b91476256c2e281c314fe073c32a8a750e320e546188c1f174a27ac29b836d10d90e562af8ddd0eb61c2c7a2857d03560db44d941cf8b7e171453f855f0f5e182c541865d072a073c614878b0f050e565428d170eb206b46de8a8d0e661e341ca4a8397ba31546128bab13e20e741b681ab1ced29fe5418c271762182c62784cb14fd2a3656b8b990a5203e46d14a85967e1e345a24a838caa2e8c60e8c491a4e30ba53fcc3d184e31745d88b01189e14a4237856105021bea53cc52d182d1c665398aa30e322a5253acbc517ae1c645bd4a3f835a42a251dc4eb211d09962e889b7142e0fdc223843b04ca345c5a6426583be1484132454f986a19546234265936e285c1fc801119d6008c0e283f70126020c223843b04ca42ec34d8901145a01b40d68cbd197e153c65c4a398042004407545738c7e15cc30f4a35806a02ec03f4a258a6e14b4611426584ca1742213c30b060e095c1074265936e077c5a685210a3e251c1fb843b088e345c1fc8023014a083c01080a3025a42b4185827f0ca619642138a4b15fa157c0d6826492c706b44b14a1f814604b250bc51f03bd284629b8c1c93f7186c18249b78a32077a4cec5bb18a5252e14080d705ae3efc0a147198c5a157c2f48ddd073a1c6249dc6531225227652581a713e11bf631e861e8c9b356c7f942299bde0a920f9cc5b1bba314a0efc1f31be224ec2df86fd03be24ec0f982290c9a26742dc84131d460f7c4a584470bf60fec010889c9297180c1308df3129619545ff81ad1801252e6068ae7181e274c0d68f4505aa07346d881ee8dfb1bf40ef464d83e63bea0efc93b03e608a41ef83f707f2029421d8447004600441b1836506ae16e44ad81df0b7e26742e28d17038a252c223843b1a2e16fc1ef89fb0caa26dc6048a35170e2ef40d6836d0c9926de6ee875b0e1626da4fdcc0d178628dc5738b8b181e274c1b681ad039a394a4dbcbff1466416c4e6499d83e62d424adc28f0c76187a4a5ca93151a29fc5478a6f1bba0db45a5455b8ab6083a4a3c3f707f210ec2238d1719d52276050832104b22274184493b83e63832499c5e704c2180a3d8c36f0f6241443a5492786d640ba491c1ad0356256a485c6590cb62d6a474c371205d224635d86e51afe242c206488b8b8a2242326ce810c9a39fa213cc6105a7196462741f3884e16fc11482d3084e07cc47489231296148c1fb843b1f420f7c1fc802300220d5c0e285b90b8a222a491c3df12aa148c2dc85c5110523a611482d3084e3e841ef86fd07ee0fe421d802300220d5c0e185b90b8a220c445c88b112223a449189270a6e14b48328c20924f39fc7a98f4f03560f0c4db492386e20dbc5be48e998962f845d6852d20f922465568aa5150a2acc3c68a78911730ec6198bcf187e1e345ce488398be31645f58c630f1a2eda3e1c0db0911156e2b68eba884f426c169c2d303e608a41ef84270a463d742df855a8e470b5414e455b928e157c2e288e90afe1d2c37b855b0caa31f22adc94f128a24c423684d506de121a213c2d304520f7c1fb83f9014a028c21d84471e76008c00883570b7e16e42e2855b03b2070c2138deb1d461494391855f0f86195434581ad0afe1d0c35685cd1bba19345eb83711cfd1f0e1fc801107ee024c0418023014a083c03083df0eb206b42bf87430e9a3f1c36787af0ee204547e0830b067e09fc0ab80d505451ebe61b8bd317421e346214723a1721c8c32a868b13d231245d181a70bd20dac74044279a2e14944ce81f1046e05342134759949628a4528878d14611c8e6278bb117ca27d462e8b0106d611440e68ebe8dfb148c7ae455b8c161bf42ad87430f5e1ec41b88a6c8ab73f1c356855a8dfb2a845418a9b14ea2aac29684510bd23d8a305caa915622a2455a878d14f90b4e0f982290c160b4c67583f90a462402305c1f304520b4c48085230c151ae65dc86551751182e2e88b4d07ee0fe4052843b088e008c0088357038a083c7b9860b145a1a6c85d8371035a39ec7408e7f0a9f153c3268c5a8c17194c32c8c4f186e27c457e8a4b17ba157c1b8846d01fa0a0431487588ba335a484c42d385a6153613b8b4c85a708a479d82d307ed14be01f8390884f36d418443bf8e12101a1cacf69178d0cae1b8860a85cb0dc43c58721090d0b4e7ae85d10a5d07ce0f9888305a607cc11482e5072a3a8c1df8655084e2a9406e832b15f206b414089ed05461b2c357905b0b723142213c65518950efe1ef8c4518be2ae423680dd18e61b143668fc70dee140c244854d18b10e560f983950ca6425a1cac1f320350cae1ef8a3f148e3f247148a39144a13b45b742e583e62dc2169c1f3026a08a47ae83f70876111c68b82d30b7e2d72169c229026a3d741fc802107ee0294051843b088e345c6c1801101e604b41b2836303e63e845ae8f3b20ee419419585b90b8a08ac13f86170f9a0b4c32b8b5716ce2cec5a78b6d08da131429b842685a727ec55c41f384520f7c37e80dd0f860b4c0f98ceb07f63cec2da85bf04c2) (q (ReplayFast.packedGroup 6 0x3ee41a4489185d227ba3ddc63d0c3e15c62b88d068eb7137c706462f8c5e194c3ad47af8ae600923c1c2e313091d6e290862f0a0a301c291851d09be2ae2385c023038118be29084ce8c231ebc3dd8a688a0b148432c84cf83ea07cc85d81f50eb629242678aa7035a315c2af8c5b0e16141428e8a830c222bec85681150f051846140862f0c221b3c14e82d513dd1d6e0fa8a2d0a0a1c2c26781f50ba2426c32a81ad0a3a153c4488b07215a0454291869b0eb62a52448c1f50a3a153c26785d117ca1c2a282c1f51699133e0fa870b213628b42af88910a462f6c1b8851d173a0f8426781150a0a2ada448c28903ea426c38586550a3a311c2918c0917d91e0e2918bdb156e1d6e5de8d7e8e1707d4706468ba056114a282c7330e6a1c2c44844cf85122a0c62b830b1f4e07c415785d301aa1d6c38f84ce877f02dc1208ffc85cb308c57d89ef18a60b947ef41cf8c6a073a172c4df0992308a0fac52105ca07cc55681f51d4642bc1df8af517fe0a0463f85230b8a14745d18a9908da14121dfc1f305ca2ab40fa90af1d4619545808c0d0a3a2f9461e41f58a420efc1728ea3155a148c28e81f5148e300c5ec8aa515f21e0c61981ad08da0dc414080db053a140e834848a83eb07cc1728aad0a4614741df8ea30b8a0e2c54c8a8103ea11b42818a8b15b5140e1f08503035a1a2c5254a8b85022dec16b850483eb2eec5198ae5035a0b5c14081f515152a6654c8bf68d8b2a8c36241cf81f2073a55ccc2118b10efe29083be948306b460b47b189de2e821dfc65505ca3a8c556851d0a4617143d88a41077e2f945708b6d16090efe32a8df318222f0c5c581ad0abe0f84228836d1b7a0efa520caf314822ff459d8ba08f6319545498ab9153d1e2e14082d70f150b960f982e51dc5141606d84dd20d90b960f982e50a46141428e906314d6171451f852117062dc45a8838b0a0711b41b883e11fe61d0c7e385030a4e07143d84a8b9afe30ea3d8c37107c206fc73c45058a460b9414487b10cae14742908c5916a230842e284dd1755073e0e78504934b2e1402689cc8f630a2429182e516be2d0428e852116a62d1c5e784dd0b8a2cda172c52105c9129e6a8840685cb14745a885230cba0b942e289a485cb19742e284d9166a11b432e87b105ca2cc21b2c29f06ca129a540c55f15022a2c5548a5b14e60dc4236862f09ba1a3c13f8bce98773fcc1b68b849863036c8504c21986e2f745e78c06983b0a0416b80db053d258e0d58962974f1b9c3a54aad85122e9c5564c179dd628325f0c1a5055d2cd65f08b34981313645e74c0181fe36ea2e7c55f0b9d1a46363869088c307342cc41cf839e129a22cc45908c12f9614082d720dd2f160d68dcc967713541b780db05ae2f124d2cb3b009a26925f0c04d133d2f3e1f0837119ee40bc39081150dca429418547b189aa1ec25e2c1ad1c6d077e237852903be40ca5decfc70e852eb61b88cf70ab742342c241f38a42148c2df81f30512156c5d3c14b05552e7661b86530a9d2a6654c8bc8970f12e425d84490a892ab61448aac97072d0432b8bdc96df196c5a04a9995de2a645cd82d709ba2bbc54c8b9b0502036c1b5906a96db2ce456b4ab98caa42c455c8b3914f92d9e27184cd17052d9626e84c9171d2d762718b8896b7028c233455b8b82156a5abc1cf1ed12d3e0e68dae969711141fb4b4988f6187a5a2c43b07ed2ab67d382a895473f1c28247238502069c391492b88de14a47d9478b81b624aa0f9c51d03e51c6622283f48ab70c2c18382570ab507ce2e081f28dd706543c54007800e1bac1ba41f38ba2148c55181f30cb2153c3ac846d0caa196484d8bb909aa0dac38c8ab3090d1d6632c869a83e72a8c2918aad0a422d1457d8a83186a315c1408bdb07c2316c31785b518a61d640f94b45968a2e6c5778a3d09b60a0431482d90c8e1de4363829d034e277a5a2c46d0ca6426c57e8bab14ae0a0431484db19ee1c6c32f8561168716d462a4b3988da0f8426a836b08a2121c2038ab38d761c82556c5d10a462ab42908ab3169a426c2a7869b215a11b408a8f6f151a1ccc3e1c71f0f852ade5ed8a83186a3dbc62b4a95952a1dc45f683e118cd2ace4928c04955b148c5a690ad022a2a8c329909b0cb230dc52b8bdd09be0f84817455b8ab6083c555c00f00460e32551c5211c192a6e2b38f9e952b11b482b4a5797ba0dac5d542f185c625ac1788a56951b136426e8ba889c3301c2708b8a950b13946034a83986a11b460244cf89163012262cba918b6315c6118c53073a17a47ad44c3898a130c272887b17e513162678a8309891fde29887f6899f2fc460284cf17092a0e26384db171d1ebe17682e70f5d13165d484c5184529fe6e480ff1aa929d631186290c4a2c0a51dc3070612017c4414a1780ba017c18449b7817626f2445c4d309ce2e3a2a0c0930a81220e14a8297004921b67d084be8f5f427c564478b849a083a3c1c2d715f11d662b08e648e332fb45dc83e1210d182e7988f250806339a2bec1a705390d96363872883bf1ccc3868fb2839f1c3439941c5839e0f7c50b81c506ca077c0e781c5136e285c1fc83df19d60d961b28ab70b72222a0e2c9b7142e0fdc223843b039e071468b8b7083bf26dc50b81cf03bd0e567a983c11ead077e1fb843b088e16fc68b8b5c838b) (ReplayFast.packedGroup 6 0x334e11b823904e208524bfc2f505c625fa65ec2871f452dc62fb8b710c05088e0fb8222997700ec0de4ca38be6177a639c63d209930fe02e805f0615131603084c4982f305c76c8cd7043a399a60bcc170432087c6694c179976086c7314bbd9d1a33cc10f8f0e8f6711e43d94b71849a094c2ef4b5b849a0832598c08f16b5005e5a68521002d29fe0198ca2936f06541094017802e054454684fb115d22464488aa6915f053453f42e58ca626920a6c109115d005e54680170a461474172814d069226dc5988d070caa2ea402689ee966313ec329858b0c022cc459ac65905ea27c2598cce51e663c8c80884051701295e04880a5137b119c30149b7a00223f62b485ff0bbd04ce0b681328d63007c358401790822a340f982e511fa005c74a85ff0691005e291851d124e037c1a1834906420c8c13d89b7002e027c1f949b780c20a247bb83ed1fe1249e14482aa91fb07cc2b485230a3a0b940a68b312076065401f803b02ae045418083450c0217fc80283df11fa26dc4de8659124d26f66038c3714ae40ba4dbc4fb0ca626f46028c35136e40ba262c35700490b96262815105620b9244ec3571e760fca172c5230a3a0534172889c934b0bb417a897c913b0b3c60b8d290b6a2272172c14d059e147429184c502fa05440a4817b0b6a07cc8568b3100be412410489a51d2a12f467583f3088a31cc27d8e95097a33ac1f98445096e16d41728b70934b17d42ff80a70f7a30fa172c5b51662412427d8e95097a33ac1f98445096e195453f89a505ca1e0e17a8782898b148c28e814d059e16d45de8f8b166a207c1548e0f05620d0c1a485870c3a185c071827309f617fc816833706aa05c425f8c73098a34e46834c5787f215ac1ab858c966b148c28e85691a5216341ab8fab205a0fcc0718b34977b148c28e814d059e16d41a183491a8a305c694889d98ae341c32c8aa913e222745de82eb1cd9315e32a865318ae2c9c5248cbd154d34a66948e949a8b148c28e81f30ad22cc42c6820b060217fc802815719d600f48164cbd95062f6c6298c3503ee0a0c65e4d079826341c62d4b3581462cd2694c5691812349600780232059305e4a38ceb0ad22cc481683f3001e02941064b318ad2177c2f185f519d60fca167c277047105360a68b4d1662054c0db803700b6148c1678083011e024c5234b719a722dc2598c14d02aa0ac24decd251662305a4dbcc0517b60dac5d4414d969a26f4291815310820d244db814c9a0f319c5dc8bed1672311a65ec3e11dbd131632986550989305e0838e48937b14844de4a9992fa194c4bd49bd969a34a428e852302aa054c4208349017626f4041858d001e00442b485ff04260fe427d8a8d1a8a2a6432a8c1719792a6662b8d07153135163298d398cb241c2694cb4d006e148c0a988411f1e0d22693c27704660d14691c25704292a3626a86531519341e52489ef034e2a9a1b1c36307e5249e5dc8c1317da249c6234ce99df20794757414d83e615a42c68037037a05347d44541811e150265fc25b03b132f66a281071c5532e612f85fa98ff11241d94c17982e295263ecb2f061a2c1a639c4c1096e130a625c2870f651d1e7778f0f0e8e3b425b8c53f16e130fe0b988250f8d30ee32a89b2986716544fb4b478c7e2fdc30f4ac9968e2b22610c35517f92d2e1098c091d2920965a588251c9d222e272888a9833069c80f4c1798ce07dc5974c118c824132604c5e30bee08325ffc0df00492ff6145828d00492fde1488bf68c23010c04e861097f71fa43014b4b83d22d2a220c44108cd2fde149802497cb10fc233425d84ba0762303c607090d22064408dca961b07347524ac9961a0c545644b5d8a623062546ca8d16ba30125e7c5e5055e0a2c0124bbd98b22e0e5ee83e1186d233e07382b0916f233c45b8529114d2d9e320847d0526187a26ac4d509c32d9c27048359b1220d429f4b71a012316a5b6c61d059113565dc8c1309aa316a5b3c4db09ae2eaa5afc4d916cd2756298852d13a92d2e4128e98934f269c16e82ef1311269e56482df134d2d1e188830f15812d0606680cf0c3d2cee14982c8966b04cc0ab4b318a5a2fec5cf8bd108a22cd257cc9ef039a314a308c09b06660b1a278c62518510bc61788610865314742918af90ad2081c2ef85e3088e018425e83f31662005c1ab83630b1a06dc19485bf0b8217fc30882350a4201dc0a6815302aa0c2c184861719d212fc27884c31c6a041c6aa4b3586d613547a84329802e081c1478fc5060a0ca47f885ff00ee08d2598c64515f22d32178c2ed05e12be628e8523040e15a42f185df088e01841f98017040e2ae45728309024a029c137814d04692b961908d5c957301dc13a8234956f32ac14e4aad85c6297a552cddb0786375a334c63508de0f8429b86690b052a8e0d681ab12cd2a667318e890b963a3a54ace5d1cea172c7364a8b86aa0ed22c1c5370b052a0607c8dc894d31de4323458388de3ec2282c3710a09143606d8582880f0db4286840690972ee432b8b3c8ec306a44fe41cf8a6e11bc0e7450586de2dfa267c36d01f907d60b9884a83e7133c0f9850503ea3942317c1951fa515f6307857c899f07d484d852114d2133c282862f051e09fc0fa86531c1a292c57e8523035a0b643b08bdc94d318bc14481f50ba121b65a5886c948f))) (q (q (ReplayFast.packedGroup 6 0x114423785291ed2129c399836d0e1a25442da84a512a508861108eed055d3d465fe861e8833178c11b844708313bde5ae8c5a97e706ac5f982a49de73bdc1e38ef29b63007c00681c09267081c11b46ab8dc21aac0e68461126607ba353c5f70d4d1aa607a86a89b2f2ff41574d039b62383a67dc2871dc12fce68685809213036406d890890f721ec5f984df09ca2fc25f9c87b184621ec26c8bf2915f22bc68181091b8d22be07f81031aa515260b78548829b22bc0a68105021633ea440c881021a040c6cb4f318c2a18741654f0584ee0d0277fc63b0595129e1f084a710552dce6de8b729077037441d848c84430dfc1c4849b179d07ee11081fb05393bee10385e287d70fac2f14ef9836a03a415742c98c36184c164414d82220532777c42d02ca1bfa775c25f204d34960b68d249dd31054042483f8b4a401a126c24d107d3b8e4e78fe50b6a36d276fc3c3009d3b6602280a7003a0eca75dc19f03b13a8e2b4858c9ae30d546b84ea1889a37ea747c5db1b9534f61de8d3c9d1b068410a4e89816a1a1a71ac44b06353676214834f07c936562578dfa98e3097c481844b003a029a634cc69020631c2512c653144923660b488d89b1b1484279404f816a013a6c5c5a320b935c61e9890296d70f041e18f5096570aa47ec8b0b807603b2563ce0d157f174406e8900861b2c045b5830d16550c3e1878ac7062a2c2a187c311061e2afa6a0c4b3095a187a5b9cb731c6a040c6ca4b73820a04446c54ac995922dca644ca2d18df194c636c65914950866636821d04323222636cc850436367219dc33b1a8231b410f8d2a8677198c63780b3067531ee32084b8919b233408681031b1931d663a8d6298f331e46b8840318f531e620283ff18f13a1e21c86fe9d0700fc1c940f3806a03ca380c70108a9367e1ff8d9f0b961c06389870107c9367e1ff8d9e9d03016c63b82369cff40ac22a493d861605b4182490f927a036c487450b82de142c0974e7b81b603644894e798c3617644864e778cba19544d44b3f81a204aa4b6c96d1246268a59bcb37167e19745d54b378cae195459b4e7588e21bf2263c46b098e1222421c1f700c2016c02f805d00da334464c83e1023a210a63bc00b0036070a331c21d043634b2207c06d081d046e02d805f0469045e08b811b0cc522ae4558c769cdb018402f85e29ccb017c02e8ee89cc711e428b41298ad2008410382971b9e3354185844702520fca72ec05f00c2335272dc3891d41394e10388b91ca308dc05d80809c573e2c493803b1c5522ce82488b30bbd39263298a7c94b7196452d4a438ca6274a503c979154206a45034789807e1e241c84a3f947e290c0d389e88317183414e40ad848e02b40c54e39840e3dca71bc0790471107e20f85b0927f24fc06d89108d7f02dc35f4e2b840e082c0e044618c661182714c16720a938960d582d505020ada0cec25b1fce075c0ce82a89bf3096c3e64df5878a3a0a6f9c035010d37c614582a89bdb0f1c7824c1198220092129c44d04a537ae23c8362905711bc4154ca38ade328a056c21f015a3e726eec5f306392db630a8b6c9bb7096c0eb4001886e00026ebc0ab009d372e12c82149a2b10f41db4cad9a2a04ec09b8cac9a2b327c09e8df898ef31dc69081391a292abe4f9897b035a259a52ec1a703522aba509cdcb14ba069c5094dcb835606a44ff4dbd821e04340808dc8824303240904d0583420832635c4450fc9252627e812c9233068429c46bf84821afc682433b98de31ac19d8c6c877f10bc10f83be8f8342ac3e046978d2e1a0212ac91911ea07344a4419b833609540eb4dbb88860d7418d4db5837e41846d8c28700760aaa38cc3570e31368e06e879084cf02cc133804e9b3f10a422a4ca781b2123246ac0e71fb1232622283f2914f187430b84b8914b3cec2fa85dc912f17d42ef486b88fa12ea42fc03f098920de11e8d9e904f059c095480b816e11521d0c19f03b5084621883510741068e108820d03461772250c5690bbd027e15e8f16811b1f4432c885f013e1f4446a86f1112e026c0468836813f027c3e88013001203c4413853110d6202c27788a502e60ba43ef409f994e229c3e884cd194e229c04f809b0a8e368c46484a09b47329c453880b013e026c2a387d11b461f4417682d711c63f5c40c4da3899a360e0818dec894301146e58f3909423caa653c6550fa123260228f2909463722426c7d110a21bc431c88550a62213245bc5db07e9225e3e888b70a6214b444b48a590c214c443b486b91c614c445248278fa21bc446a4819903214c44134821904223543e848218cb21f42402c0430c36184c16647d18fa2329c464880502e6171443548059042329c46487d7100935fe3a281c71e8a173c0d281f10465201617488049af7081c6fa482185be20826afcdcf040e27ea682c2411a0909d62ed908a806302b4018415d82ba38e2137c27504de029a6aec6270c8d1e063c08f989ab700f47d580ec871b00f41c64d519fba3ef47cc472f88da0364244872f1fb9094e129901c80ef01dc77f4d4598fe12e2608cbf71821214e32b88529a73186c30982ca9a5310ec2334c7d8a5a2bea61ac03d01e12d765128b5d18692dce63e8b729a4b05a40ab4d0783c63a92679c56d1a49339623d836699af2cc42a24b498c822d22278cd7b09e1) (ReplayFast.packedGroup 6 0x204c0b981f505ba00122b1c6370c9507d60fa865310a907d62b181f510a20114021884d0de2149c3e282df10221f5c5b284bf0119158e2e28850800f158c0034dd788e6034a6eac61f060634126e7c653038d371e01f80fa9b6717742f182591a09366e12b8aec9b2b100439542d38ca60b4a503ca3f140d172e2e58ef48d7f01747304511885e1afa111c6bd04450d8e288844506c50cce04a8e650665363e32084bb194218745a446238c4e188a6c0c4290802114c81580729823194c4f84b4996923042647c5170a491dee240847f0049019e033877b191e10146f24457885e115a6b9c4230b61352e77d84471b9d247e0bb891e9a7b15dc10285de989f03fc0818d4a967f081c11a48b7888e22da2d6cbf10b5a02c23b1c0550ec50bfe0b682ff167d28465088c4e9a3314b42948b989a173f6c3234a6394c63df265eca4112fa1a0e0d481ab1419198e217868282af198c634413382ae14740994c7f893e222c2668ba8886310c482c821098cf081c2504c5f86e23fbc70d4c4591162e5c2718c22988715a42e347a38aba1e8a615c7910b653086265846f0a521bea397c17709b21cba548c0af1521306e22383f291c7195c32d88e2983339ec4a080d71525298e63f8ca09243298c49080dd16411d9e01f858b0ecd2a4620084290cc124fe49f80d901ae2a4241dc61b1359091e1b7883a848b091c1228e92861f27f432a89ee861b0c3c1864aed8c2e187474646238c52188c5764bf596ba311a547c62b151d071e29081c6914705ac0c3480b885e202a218c43111452fc62158d3c8c5f08bc3174beb88923652316c277046513c60138dd6862f1914278414f829e0c5a253c147094d107e05e841e8b0718b42c14a4185322902278c62309e115ce1488572971b2e345d0853117352f862ee85e3089637525dbc0b90b6115262898548974f00ec7ea4b8382da3eb25b5c2590bb634020e9c24903a52d9630a8d928be3059432885f095872b0c1e28b6a95872b0c1e483cb1e952b0e5618f4c96bf1bcc7934b2d84b607722b2cba71ecd001e2ae8565000d2c161eb8902905709dc41582ce85830a141604af38aba1182540c4d315012b0e1e38f54956f037424641d3886e16540e94a8f8ac217a42cc4a298b82005a4e1c4df17e908665af8b65170a13445f8406380c6086464349b58d62360237ec5670df9044e07c8112935b0b2c166825b1d7525567118953820236924a1c9431445251615486170c95250e32a8a28921f0a143b548d3885611520c5c1ad0e8a1b1c0c5857e905741040df47db83fa178a3e5c283156d1ec60228c208ef7019c6ec473f8e7e1dec4e1406380c608646cd821f1b651ebe17782df15851e4672283b08f1b003c00f80ec8ef726b439f836b13691cfe68c89ac8e7b243c06c80d7151d1cc605c808487f7146c1fd84248e1312f41ee870588760fca336cedf085619b20c2c08b012a0612067c0cf21211ade82f8cb906091aae1438cbd0f5d1a4670281b70b191736065812c8ab300d485144a78196059c09643178172077e01a8080838f146428f81c7062e077c253855907c2311c2758c1a8ab3071c0ef8559185a13a46858bb88ab3147c0e381df094e13bc2758c25173216fc2dc8c270f1a30a2253cbed09d62f1a0efc4a7092e147c28c84c1093e14fc2ac8bd317ba14a40bb85cd15c2077c07c811d02262c744938a888b9b3f6454480d71aae0ba44e445598a32127c29f8317038e129c24b85590b9a0f84237869118b614a47b487330e7205dc386869f1f662c1c7ec85d101ae3f746b981c5165d1a4623784ef175614a47b487330e1a3ecc56b8fd914fa26ec06b87ca8b9b1ec46234559862e127c2538519092a125c28f84c10776173427c8559186e310c2288177073a1adc57980f90d22371c68a86ab1b1d1a4657982df13cd044e06b82d702261a443c846b7986e05dc22883bb1fb22a7c06b85bf187a0db468f8d630d573e543ab45598ab214a402689f08ab311bc41587330e621c3439e84a518aa11440bb85588b9b0eec24f85b909f10c5e0e384a7092a147c28c84c118b22fac6228c6709de13ac5db853f185611440bb852908de156439e873f0e621c348198fb3094a045408e8b0518c62cb42db90ad18be060c1b68e3c838f191484d85190a3e071c32c8b82838f191425384970a3213040e38659173a2eac27485cd062e2aa417680d70b82313c4f88229835608a218bc5cd184a11bc3138fd915fa0b8c18b86470ef21d143b58df70ba709fc5f045cd8abe0c5e2e08c4e838f147c0e382218cb22f720e3c4970982196432281c7089e0884627855f06da1e8c3a1874b0d5a1bbc2e6840d0bce01b4301854d149508860e3844f11a61f4432285b518aa18942b082211496250c5548b4d1a2e27c42f382eb0b9a0c5c32342218c4a234c3e8864500da2d344f885d315523f641108afd034a0b8435587da8ba7189417581a70c8e1de43bf86b70d8e1aac1138c1915fa101e0f88f731651071e3228b4d080e313c2da8c55038e18942b08a4b00da102c38487050ef61ab432385d303ee2ca44f8892705d62aa20e3c407189e234c3e88943155209dc2da8c550c4a15840e387790c8e1c1e17589f0838f1c1c0e3840b0ba6018c0f88234928706dc11044a792aa240428f89370a3225141f0894f098213bc27589311286)) (q (ReplayFast.packedGroup 6 0x7ac0f38e4c8cd326044dd89af136219a44d54b8d971e2e3468c8baa9d8b2e2c5d88b81175a2e8275ec38b084608d274ec1e706cb0d941e383c31d790d961b28ec49d2300a40138c6881133a440448e9c9bbf040c552caa5078e0f046ef5035807a00fc158502d99c20d025afcc490caa317245ac4d113b51bce5af86f3116940ae27184d11845409e157861d09391efe7f2868505521efc15850238c360d9a80ecc710555401607c89da9e474014791501b81f22bea805c0a5201540261e38e2c8b5f16bc166500587823ca27f4cfe905613e8e2d08cbe91b3236443287b491c7194c4e445719f4615c447145618b1a186424e44618ac217a42304e8180be3a02801c22f084901fe03f842495cb06bc5724203852a080c185893d0b992c7e0f98b1e9ffb06ac6e64fdb853a18243234cf989f612ea500c61705b713ec16d41bb9fb60a247c58927084e06ec67c496d86fe21da491c92312da06a45004ff381ae0a92487c46d121d3fc630b82db074a21da7a5c0d901b6241a04cc5e50132163430d8ef888af159c7a540b7816e115a771c2771dc539e616990ba9a130b5c684463782da18da451c0c11145366e17e8d9a9b3f054424b80ee822f015408b44198832177a595c4291b3d08a61758228906f097c73c466d850e2caa331c2410cc509261e1866c80030924000469183ca20da04cc0990d213fbe0b386b29fd300f46a14be18c2a2f821c9c03d07250e9e31e83a708e213a425d4ad986de2b6258cc36f06da2c627efce650512249c070826e8667025c19942c1862a0b027edc1b3175d2a061718a809fab13a476d4a799b9e1272508ca7914213f4e29f8f389ea33d443164fcf86820d0c0bd88209f93303c26b8c549f8f0aac7e2c38506f621da7e1c2ed05c625aa7e0c34302e212fa7dfcafd09ae2b9a7ddc2a90562038c43b4fb982e212da523c091011e024c0be8337148d17c621c85f096170aa41558db116152ebe1458bae80ff004403f4fb580da32d27d9c0ef1a5d3ec67a882329f5b03748354fa7817208d27cfc11d0da93e7605e88089f33195c5cc4c3b987626ea7c7c6451c193e1e3298f798cb22bf27bbc6531edf19644f84f6d8ca6262a50ec65b0cb2287205dc0bb03bd3d8e5a080ec9ec32ffc4d54f5d89ee05327a9c4e90a323d4c25c4f5b8ad22d9a7abd04904ba177a7aac5f50fc93d4e0b88b869ea3202411a4f4d9c1e3f6407088189e9715ac5314ef588c6116c0534eed9f6a2d9a4d1c2f505e6268a775c023002207025efcbff17bd3b763298e7b8cb23152508ca11185d39860bd83428347068c2f04e599c1e340c0e0453d88f214f47724e3d92c625da70dca4112f9375e7d381f31bad365e22e8465014d31c60748d96938708cc638823489a7134c4e14e0589a613946124e0182e2029a0fbc1f71db93796147831f059537663c68ba68d5b1ab47cc4d9781c200926c7c23f1ddd352619380a68f7711ec3dd4cf9819603b235ccc7f0d71140e23685031f3133860b48fe9030131fe3299034971f2e342968537171d1f5e32a8ba2863b1f5c18e4c71806e070a622ce450e9d30ae13d8fce8f030a0442246c581ae1e02089c177099a044a356c11d0d89173e3a186ad0b9d09be23887ba824b04941374c018a0210c219ac63505ae0cd25ffc06702062fde5fb83ff97fe10041ff8cdc97ff3c7c2028ce097fb3e140e14bf799c63cb42018f2097c3186430e8c2a979f087c4ae4baf8f1a0aba35fc0bb0109001600286be974f00146c7477b800a1dea5a4c00516912e260028ba6970700145f04b47800a2e0a3edc0050fb52b960028d968d23001434840cf800a033a2b8c0050ae11eee00287ba94d300147a846ab800a1aaa523c0051f751a9e00286a69477001463849fb800a400a42fc00510bd256e0028eea91c700145a348d9800a3812137c00504dd094e0028252898b00142624883800a2b9243bc00517f921c60028bce90cb00145fb4459800a1162430c005148d216e002888290ab001451d479f800a1e7a428c005203921360028fac9093001470046b3800a1aca410c0051f7120660028f76902700147bc40a7800a029a012c005004920460028f6c900b1d4423047df8006021405d86028faf0ee42d9432b865629a23e8cddd0b8d088e6fb82230e991f3e06a8fd88f8f081c4fd8efa8f8b021c1cd80371d4514165c48505175d1ef630f81fd800a07f2378cc7f188918de180812e8c230cfc46c4527800a038c5ff436587823afa189c1031b310afe1a68372839706dc11c417385062112022c2810541010e0f581e71cb1005614281cb06260afa009c4df01b2317a004c0d919f10016410817300861f5c37887d10caa001440c82df0fbd001600281731042010c3788527008a004c00480150f9e18e425f861d0b7e0aac15480ed038202360a8884080871bc4293808d00861ef219ac0f905020d920b9c82102e60cd40328848866b171419a885b02e62184264808d0fae204c07c84f31b910cd62e281730f9e21843e886f10a52146443242dd9802352216dc61d097507d627e83f2813b148427b4043808a010c5b28ee4813718741554005800a238c0fa4005808600145b2880512b61842002c1f5013a026c2e28335000a16e416e831105b50b7631b82dd02e518de02188711ec21f1a16dc8770fbe0b6c0b940058b8a) (ReplayFast.packedGroup 6 0x75e0eb868481872cc4061431d8ada16320e9d00511b9063e30e847518e20aba04fc3cb078633b204dc09f031e026c70782a90562187430b861b0f7e125c24d89451d46171c2f9831c8137027c0c7809b007e126c24a8fd9124e0aac0358617051a0a2c43b864b10be0dfc3e8409b831e027c28f89c5112e13e404d80e901c20a9c24986ab03a61e6c41787370b6a190a39bc5c71a1e328a0e9c4f90136124c07486f10a320ce4159853f0e6e39742b485b51e9a0eac1a5887306ce2b0c0e98b6b171a17fc3a348738772401c74a4737a0c221ca355c1b71a3a1cdc35585c6912f063c04f851f138a14642dc85bf13061cdc77583b5112e026c3258ac301d23e045c68d0f110234fc7ca83f2912f146428f8649091e125c49382ab0c362dc46d98d05112e0fca39bc27710823c14726873702d202e44e7cb3f066d260e7ec84971fad1efe3df8df9068123767b689888b472ffc2d14873971e171a3cdce6500a10eae7f189cf068103ee8149016813f063c07d82b1093603ec7c58e0f10e60aa4145879b128a186c0c7858d0d72147c15880e9010e014456c89c515860ee437885c7075616942d586031d7220845b98169013e237440ccbff13051e6e0c78497056119a68168348862707ac0f3831281f7063c07d84f90a3e21cc4e286690b6a162c28c809b01c22dd41da881915861e6a5bac18f01f613e4334858b0136124c2c485b50a3e27145ba8baf209a180a5bac34b031e03ec27c86690b12162c04d82a70926187c28f85190b6a27144e785ff0c8613e437882b303a60edc7ca8b7283a714fc5618b8d1e723d647b28ed103ce074a334c18f0a3e21cc7758669165700fc1c7466981f6171c439818f09f2147c4e2809b01d207042498f850b522dda07dc5b910e6063c07d864b1fae16fc30b8da71dd6147c15583b501d20e3c0438d0f0a323e041fc89c515862e343348f60938b1804598835b069112465ff8b7c81f716e443985bf1dd60ed443985bf1d16063c5ba86490a32130474f853f171a03ec2df8eeb0a3e0fe42dc81c11cb203a401b8da7124e26dc2488669816a17fc3f4860b8e6e0d2205ac0b51906182c5be40b583ce02d2248c669138902d67648ec31d9e3b2c7698e97069a02d459540fb801e3e1424880fa9d3f16fc5ba8ddf9bbe1bca745c18f1cfb18041a48f950a3e1d5a3cdce650f35376e732806a8ecb19544dd46f18eca1bc25bac03f093203ea439c87316e936b67268346916b139c45a487390e62fee13b88411e0a05a40c080c117f52ebe28c851f07ee3e541a44ad990ee4072439c1b5035e063c13b8d1d10823c1440881691c9a3e540c086b3018208d43018d9b1b151d96445902a8137026c24e45a38b462e02088c1111d5e04146d241118222040c6d644679d121a1c0558ce287630f2c1e48ebe831f119c0c783b110e6383c1548f8b0682186c3b24873831e2ebc23382770bfe13cc7c5894516b639f21d8c3b1031f21cc233818f1fb2249c155861b1d9a0d043b2c16906b62dc419b418f90e6119c3c6803b01da00846ed834102d20d6c30185f304ba063c2798ad90eca2b0a6edc2771bb539f665184a10b8d376e3c6803b038203b42df85b50b1223f40658b41200242b43214d3f8bc633542bb81c099d317cc6ee88690c05305e68785b295bb3aa41e18eac91c7238c4e34ad9843233a2540cb810caa2dea4b0cad915b916ce2ef85e100c207f2233c4671f1616ca0ebce4d03ad16ce23384f3128a130c69f8baf042616cc70782b1202a39f460b83411bb62b4c4b389591502258273ec2b11a86004480a82a90c3a3fa413d82730c02150c76346858d0a376c1a24e679cfa078c0f28e669cfb3a7c0f48e5692d33a2c1e18e8491bb23740f183c71cf9259601e8390903f25a432a89648b67119c1d8ce0f06920d0c1548f8b05623fa42ff87bf0c2e186c6a1881f002213cc4a285c70b66402c1d84d3f88ce2dd63168f051b360aa216ecb7503ca0b725bacd3f01fe36b22d1c65316fd119e43984f308ce3b04766834102d20d6c301825f0b463f64317c927066d168e261803b0f1a03b45d881c1031e2b0c2da8fe315a61f9a233c4f31d9a21cc0db81af036a18bc2e384671a2e168c2ce8f6316e92dde56186b896eb0d044938ebc88cf03047ca873b08cd18be0da81b709e63b3443985b91fae192c1a08fe30c2e05a415580ed0042032c1da839106b6345c561825f19721fa448684470e7633a43178bff16ea13245bb4ecd90e609dc19f8ee3058e13cc760814d00761e340e085b50b12190c7b14ec79f2a00141fd83f5191d3b062df864b0c2e2c2a6f6cded1e193af635c8d231d7a08d47608ac30b4a345a760c421214521ce43782a710822c2c2df84f716e521a62098d28908727ac32a89f8905f00ec7c2861f171215ac0e047e79376194c4dc479b90e6216441787e70f36210c4344eb99d820f1c7664e33a01238ca6e8c3c719c52ec62c5870a843b393c661821d1d25172e0f281e71daa172c77e47d78fae2ec2674cc3b15a733a40f381ed1d3d027e5698dd1013e37226e8c2b9056a3742569cf471d712af676383c31d99283e5078ad304462af2826d00706cd27165ff89c48e171c2c1c850419fca3f9c1a0503b8042004407647918b521e42726c0910142060268cc65317011bae11586ea971f0a1c66549b183da))))) (q (q (q (ReplayFast.packedGroup 6 0xb32033c05100ce16e403f827710823c1439d8e4d017205a44e78bfa80ff026c33381bb033a026c31c85bf0cce2c2c30e85b90a3601fc1a483410e76072c16d87a680ff026c31c85bf0cce2c2c144861d0b72376c28d827b0c02110c29d81931f4201fa0ddc09b0c7216fc3338b0b0512186c30e85b91bb636cc46d83e70a7619a20ced03517623fa20b6c9d3133627c44f3872f11f5033e0268b128113273429689ca80a3019c04d80511c1e3f646818089036e347428f85c70c8211f40dd4089813601446818fd900ce190428f80890e6e3d8a044c28716150146033816d00a2033c3df8349033a236c0e5834102d228ec301845b1c4e23dc77a825b109a02220e5c463017210920cec06702da0d0428d834902d2033c0ce81cb124e0aac19b861b012217e412b8ce91f4a02261d7808921350ebe7bb830e80a3399408d80508397026c033816d069216bc27d81cb0076146c1a0863d05b63df47b140898b9602240f682f883970d041a4851b05520b6c453416d819e019c13b879b0396236c0b682b1055640a43d88601084905b60e5827700ce033c2d78a3502da00ec30088db176210920b6c1cb019e026c2d7816c839709dc3cd8273019e16bc04d863d075e20841fd82ab039618741a184fb10a212e21fdc2770f36033c04d863d0b5e019c51a83fb054e168a1fdc09b075a0ebc31e82770f3609cc7c582a90c3a1ec46828ca30c020fea0b6c2a90c3a185c0b645a38e822c2a067c5af00ce026c28d80cf06920d042ce82db9b123dea067c5af0136033c16d453b84e6168c41040cf8b5e376c33680cf0c260a9c04d827b09f616742a183431f7220847b584450a75033e2d78ddb019e026c33685c70e830a9c409861f0e6f13ec22b466d8136280415442db94020aaa067c09b0b5e0b6c15582a900761e3406742db813618f416d40cf8c7a033c67c45af8a3e019a23ec2870b5e3d8a0b6c4fb1a8600446a240678136019c31c86670b7205b4143866d08fa26b20b6c067013618e42df85b90cce05b413b8b0b0f36187414682890886064c0088eeb0ff1110e8058f950685064e13988210766168a0b6c349068239340b4862f00ce16e404d8639069239341a081691f2a1acc2df89c50cce05b41a082a9161600ec5fd8d17046a3d8c371883682db0d040b48289066d019e04d806704ee05b47078fd91a060a1c320819309f62c2c22b8f62837713ec6ec41938c820a1c23887b51f0a1df20b6c06704f605b4051907f02da028c0c9806704f609dc3cd8f6b0e6e110c1448b0b16ea06ea39bc067013605b40518f6b04e61aac0c98737124e0a2427d859d194214ea39bc09b02da064c222859d89f612da0b6c19300ce09dc3cd827b04e6026c053816d0556072c1a184fb10a2229a0e5c17109f6229a0b6c06704ee09cc13d879b014e064c04d81cb02da0d0c27d878d02ce21444538d9116162d6c4098741191d05b60e5806704e609ec13b879b014e064c04d888302e205b42ce8e630a4916766f5835d0e823e4c48c41cb80ce09dc3cd81930136072c139834309f6214425b41cb813609dc139879b04f6029c27d8fb88327019c04d82770f3609cc238819301463e541a18f6b0d560a24493803b01c220bc30981cb0752146456c85cd1f51072e0e587370a77028c226853b0b9a177468d41cb888a1cda0c9c067013611c40c9827b04ee1e6c35f8273014e167415889270556400430b85a30e82072c3d8d0350f611d067e58ca311b5168e7e08851097d1676033827704e61e6c04d81930d7e16741a188510a321d0439b849708e212e47c983550397168c02681ca8e8312f439bc497096d1676033833f092e2dca0c9c06704f62cc40c0806704f62cc404d83431ed6249c47087cc80cf019c27d819309cb125c7ec41938682064c67083488763196456d41cb97fe238a0c9c06709f6125c493406786820d240b481810116393404d80671c1e340c1438641059a064c3f58ba680cf0d041a481691c9a0cdc1a0834902d206040458f950eae3934359809b05123e2c2ce8813039606742c586030e82019c39b83b117fe13921d8cbaf03ca0ec239bc7371ec1019e569806711c51d060b4874116d612dc48685131f11019e7b0881900ce3ae415c90108b3b0d247ca87570b39027e04f8cf089cb2dfc2728b7a975f37b41e483cb1e0516767c589270076026c30185c70b3a18f47ef8f6296fb148427d47cd8f0e2f9425b424f849e1f322cfc59f1a812dd62b48b829307260c1e083c71e81260e79f83c31e7922ae2fd86029103240445583c1195a31a444081391a251eee63987bb0049251646d87ed1d29226e44d8d63078235aa083caa501fe041c440489780ce03fc63c8c751ac1220668f83c11a41041e083810119fa0f0467f48738ade39d22a9c06d07c2154a3dfc41d1ae2180a3a3cc1113dd1cde27384e313dd1aae7078f8b066d04ce09983448b533f846f444758caa2bea073cf0d07863c2a04ecdb5171d026e073809d0b7e11d4342809a813b027404d40e788ea026c07385a88d0b1484291838a81cf192c2df86170a460aac073838a8b5311d404d85210a46005c1c544758136148427984750136120e2df801688eb053423a809b0a3a148406f80e302a20d2442086011dd607042418f850d0a16a41da46858a7e2b0c5c6888088eb026c158815116e5) (q (ReplayFast.packedGroup 6 0x69c0368cb085c317043a082e116b20b3c13b84e10982103c1a444e196b20b84316819b04ee19642708825130913865ac82e10c5a066c13b88250cb216d432f86470ef21b1c47b8b5905c2138468488f489c318b40cd8277104a25e2207cbb7029e1582170c40f05c20bac16c8f6c85c323dc27082e114b5103e3688659081e139c511440f98fe194c32c8bdd0da213dc7bb86451f0e1c8c36586bb12020f241e5840e8da331bc2da8f7709ee196432f86470ef21b1c3918f868cbf18943148af689ef23dc6b444e18cb225e2264c2f51f85130e55482d915f912a61768aac8923244c44989408833081c20c44359ca600e4499435380a22d62161c44303be024410a42238c8a28a20ebc65309c1064613e8602822f02143f487de80d3126c15740158bfa104474a40098ca60b8c47b8b5900a2194c7bb80091cf200545188ae1178618a426f86470ef216ec3a2905b17d1005673c865300d218a400a8e0c80d3247457380138026137c302832a808f0cac3238f71106d002600488f70ca619645ee8f8716b201441d3865309d23ddc32c8e791202292c62a825b00da06a40e68e5719621cc40878e1c802b137c1954009808e005400482a905162d3402886551cf228b40eb850515f627bc0d48d99039a2672024cb5b11f9011e00484910dce0cbc4d38ac90b8213dc2618f16802b0024154827f165e255c5f68a5513fa01b402380150ec217e428c88e0808f00244ab8bed14aa01b44fe8b2f055209fc2488015985a304c2358b070c6a255c22d82df0446036403484c90e361c9436887270cbe1a7c00a82c309520d4c0a18191086a011c024811689230aa430d84910b19131e6838e6880130aa447b8b59119e1ec43a0800885c70bd4171898a80130a2c0ed800901aa131a004c6230012194c26986470ef21d1438e8837065624dc0348bc69253416c51840098ca6303462e89f5184e25440048b0091f319544f448cf855223dc14685190262194c32c8e791f0e24047bb8b29186e292c612811d119d23de3738b58898f188c32984d30c8e19643bc87450e3a20dc2638c24906f303c606883713a51d864ab8bed14aa116c3b0806d190923865978957188e116c3b0811d1af9233e0d480f91af91d86630876114a923362508e95041a02943f2486d8f9a0f7241bd05b146d20be2fe8ac2903316843da48138b822a32402c45f07b917e60438085001a17e2179c2f312fd1fe647c89c700da259a2e5c5cb1dcd1fae1f380a68f9b36ec3e645cf8b9e37da3e6ce350bc1047e7c2811e8f7f2b940124737939a137c39b45e59b6217921c9c3931d060aba138c09104e2095c7d882350842180a3d8c5bb00a11e9e3a086468f0f076c6d38df08efb157c6bf88048eef19645eb445988b210923b6cef9055206bc56c47699b2e345a3a0c6590f05096e6db81dd04b636b239bc9e913820cac4e6470b9b62305a373c5c100a100260e680f9001119b6602837117b5141680d8c2287f70fec2824669814604ba317c4e908e23f1c24e45f9811e04aa2e5ce53006a24ca015c02b1dbd16be35385de8b3315742cc417989be11b43bb417582ea16bc0bc894c8b5f05d449445a38142083c49e459786f631c2293c4990a4d14ee46d876d0bb9116e61680f9160d0b6e46d82db0046116a293d03b12c912461c4896c862b0c5471644838aba165c23ecf090afd0d9e30a861306cd118e30e902288b715d415542138bb6084a221ce5104650fee1fd8c0b06d60dbc5f143fb86da0dbc5e0417582ee05d45b043cd9e920f0c7a14315878238ba16dc3b30fda236c05281a2855730242ee424fa06230f2111cc2d182637fc4ab421d87d2178a0ddc69b033b194c11041938caa314a0a8c3231b21052e5ae8ef717ea14a4616409b8ca63812046c4b907ae12fa033ce4509750146028848300a2019c7ec808d0136019c05ac64101070a1c6818e0f00ff4184166406780a2019c13b88411e0a05440a9823502f6095c317406780a2120c03383410f3601441a4807f02fa402c4ad8523137901fe0a8892680cf020c3cd8eeb00a2019c15585270332064c071870b1a1e09cc04d8fe5034a18042ff8f830a46177c3b4833f0a3a052c1fc890d02e201fc35c8f6120a613046a08ec5062a02d45ff852d16f101fe5b98d411bbd019e04180510f360a9c7758877006e0fec051809b0512402c6e3861d04e6185c682861b0326069413086010bfe148c2ef851d10da2e1c260806717fe0b6a033cddf072e019c03f8bff216d01fe03f85850e961b9c37b83cd08a2067402689be833b33dc32a8bc280ff1cfc0ce821c80cf01fc0dd80cf00ce16143a586f7049e33dc1118a3c87f720846928fce862b2e6c5c28ba3175a2dea16dc9ab161e2b345c0831505be313c6df40cf819e2652127c04d13d906ee58f8a330446300a0c9c52100a1020e130879b00a2026c4678f8b05620aa47dd80e30c3a185c30d828b16b609cc13d824f03261ec41d483ad06ba3b647e785e302f632e42918787010606ec4a18f6109220b6c0d487d685b72a5416f8a0e8377233439f81bb043a2ffc517421d86da0dbc51541bb833a2f7c0dd81cd062608720ddcbff12c1067658c836d06de06a41118bbe832714ec8058f8280ff10945ff8bd480cf0db41b78bba80a3026c02886390cce019c7ec8d03050e1e347b18d391f46) (ReplayFast.packedGroup 6 0xcdc82343b189860ec2267c4c30ca62a22261c6530952194c0048d69034a19647c382811b9a21143658c550d5e16ec2c2836d17550b0e1618cd289170dc4245400980122d62248c4fd0979101e1b687ca8563191432c89011c1a130c27b417982f20b3a004c009008e383c17240098012011c1678841029e0ac42644009808e1324322879b1f160022195c2d51ff902660db8098843b15d410e425b88e23d4a110c61d1bad07fe12585f083bf09dc7a8418f8ca630620aac0d70d5901de26d84f6808f011c29080770ca603f429d81259ede08840d586451c1a426c1b880db0c99011e03b865301fa011c1708f6f024a0b4c0d58645031e0a0c15b909a824b0b8416986450cb2426c31682cf1c4a07fc0aa8afc80ef194c07e80470a76049403b8521024f08847b78127031d0496329853b01fa011c13b862d117207c40928519031e3dbc32281ab0daa19642aa811d1739063e32c8b28824b08840928f6f024f19140d587cb06e23832092c2991336248459081ab06e232ba03bc8b9126601dc02d807b024a220c6a5861b03fa049c75b41899df6352c1f9417990823c147ca80b90f3d055618f90ad208e3e547f740fd9ad201440aa85211c1e194c02382e101fa1474169818909be096c5708b1d17a618a414281790b7615745f441898cb2301a0aacd69008e133c19581891a3a0b3c3168e0f02aa09646e581df001e008c5724189808e133c6b4832b1c1e01440c4853b1a3a0b3c31682770ca612441008205031e101c2f385f303be127426087a71cf61dfc3708f8715e63dda0efc14f03be1dbc823432b85123b9c2e5832a899f14ec322819d002738340098554831329d41d3862282ab0b3c13b8603099e06240aa82ae899f0b3c05e862d0ab2020477382af001e2bb47268d26880f180c3c283db0939049610387c70612357c2238124865718b4167855903be124c68b80931b16417a0c4c0fd059e0a2c0a98d2681fb0b3c0aa8ee6808f194c11086530a76011c70780fd0a42062429d80470ca6290463686591ede253c036832b0e9a1af43678dc3203e101a195c65914823d142678c550b7631fa0c4c0471c1e35a207ec0fd148206245e1832b0e9a1b3c06d82a486573d142c28be906de16ec5c0418981fa31b47c7837101b632da07ec97d15262834544837101fa1d2c37b84df06e2181c1954047808e1ec47bb82e1008e135c169865318da19645548bdd15fa1c8c71286cb18b2062465181f10a42370c036894e89af1914329853b1c1a137c110825b8cb20cac3148afc808f3ddc02382e10c8a194c26b879b0a4200247738df305a631b473d81a90cb23e1c2aa825b09c22f7226bc2d30c8a19647c385d118aa29043c0404794ea0b8432980470e6e27d44e989c909ae0caa023c6450eb6194c1708a750c8a39e432387790e8a011c4948be88a770b8416944a1815e3602243c39d19d90b0e01a82c2881f19645b743cd9cba3a8c7ad80ac85c30b845ac43ad8ad2178c7aa84a08737123467b8908862f186441d42fba0920b1a170c5c1002b005408bc4e718fd02b61c4837f11b1005632280170b6a02b413b8015022e23dc1708653134a0bec3128e7a85f7191432986590ba215543628b2885c30c7c7b98665058d02b62da80ac84471eec012861d075a12fa056c2230159075e14881d8815b00541a48e4d1f2a1d5c4554049863e348a00ac1171cba3a8c2b4804907060dfc1c488650f6a222c2da81170ad20124751837f1cba0e2443287b50706191427c88f7022e19147518049070615a41bf8e5d071221943da8317015a1dfc35a87790dae0b8429d8a29073617fc45983cd094207c400a8369081e35a417581d705f6194c4f3811d11f502b632980ac881f14fc79c8f291e660f0c5c643cd863e0b1a1cdcea30ad20b8444e85e320920e6a056c64501590e6e08b856900923a8c1bf8e5d071221943da83830c8a13e41cd42e18a320122056c6470cb21c1c2e840498092191440940498b8219140248a2905c101262da8ea30c8a13ec55585691eae02b4024839b9cce3dda056c645145214943e281170ad23a8c5558f570a7613ec159831f215a143c74a85ff0bfa399c3f38abd01ce25a41e680ad013d0b8675181db859e2edc42041d7932226544c7898d1ece265a08bc223022e23dc7e182f5022f0b840eb81170ca62b9a08bc1d705c2290c5ac811704ee16d41708cf303b6209208bc39b03ae0b8424385b519e6076c3298117081d0e6e24381d70b6a0b8467981db16b23a8c248839b0ca6103e4e98bc3128228dc2078c0e89c301b40e68cb0890f23dc1708d7903af121c26d81d70ca6170456b448789c20b840eb85b519e6076c5ac848704ee13dc41288ec89ef037427b448789c2075c2da84870b8213dc06e891706d6245227bc7ab2106191a243c4870ef2191c30486251f5a246a243c6c70e3a2adc24388ed0afa23fa270c8f714b6075e47b81d712760b8447b81d70b6a33cc0ed8b5909c23a8c248839b0ca613dc4be44e191ee075c31484e10c8e1de438e85c10ac225c44b7836b194d158647b8b5903ae0b8467985b503b6158413b88248ac3045c32984f7951228342ab8ab489c323dc26d85c11c91124613b8435059e18b410085b1176e023c3ec41d791ee0b842e081d70ca618a432387790d8e368c38e8931126e0dac248440f839a))) (q (q (ReplayFast.packedGroup 6 0x27c406d836f0aba18ac62f829b1382146c4ef410d8b5a1d9432585b9098219544e989f906de413c43a408380c6020c143876d0046029e143863b0b72040a041c63b014e055c31d85b90c96130433385191bca043404181c905d22aa20e4c2e914fa2ad454b84d70a3e2a22041c08313e104363338519021a19540d1c2e9033f0134539410d8caa26cc4bc89d713d626544ef855d050614dc2b240638b8a018a03fc28700fe043415680e3859a3f8c165407f850e01fa053c4ef0c9501fe7078fd901c601fa031c063166e018c053819f009a18ec32584c10b7239dc4d989eb0aba3d143a1874b0d4a1bdc0e489cd06de068a0e4c5b913d60a1c31d866713ae18c41ce859b03920b320d1c7cf0919067e031815782ae0ba453541579cee055c17782e914cd055e4bc82e71341029e0d28e0f014d043e0818493033e0b32053c0630af6029a086c78d02070b2c65f82cc814f10dc32e8a068107266c4fc89e713ba25f408789ba80c718ec2bd80831fae13042bd81bf00c6068c2dc85c5014e3634333810303d60432081c57b1fae17146c68667037e075c2918156814f17142dc81a300c615ec0df8fd70982079c333810303d63bb40538e1904e6172a053c34113620c940ec800f021203c405341eb8d0606a40f081ab141240945018a05151e1e5c3a8410383ce199c2e2857b037e075c291838b0e7e040c6d041e79fae17146c6410d821a040c6c341d78af609220d1c1a303ae079c077886e83cf3f5c24b886e83af18ec7268e1905960b1c2dc81d683470d247268f950b72018c2fd85c51f2a07ac30140a783da34b2031c57b037e14ec2dc85c505b6018c29184df0a420e2c04482730bfe1804459882103460fb40538317067604340f3433b835207840d5836514050c5e2bd81bf02ae092650386551c35029e7eb81531b3e386402083168113137c1a4834102fa0c9405340638b7214ec0318667011209cc2ff88b30346092441083e707de149218bc8651c75092619382c682af15ec1c5873f021a3882044c34900c616e429d85c505b6022482a8e190aad02262bd81bf02ae26c42e285b90a760b6c0318e4d1f2a07ac33380ef0b9215ec0df83390c76022429e84790d66341428d838b02120cec44d895c83d71d5c060873a8113018c333853b02da3e547eb8e4d093e16e42e282db0982180c0f58341064e36144ad86b30a4a02241b481cb04ea0922044c0ef0af606fc27b80890ab60e6a0f5c57b0caa281a0abcfd700c6199c077849f0b7214ec2e282db0af606fc31d81c9209215f4303800f003e008c25584790ebe0e442d985e70bfa09240f581570e7a30647a2862b1e121662124c0ef0af606fc0b682490212055a124c0ef0af6281c0848e3d0a5a0922031c5b90a7618ec03182730bfe22cc26d8d05062e177a031c3491fae1714279853b0b7215ec0df863b1c9a3e542e58327067e1acc24789190c0e26c4031881e8c0f067c2be45cb8c76172c2f8c1d9058d172e14882ca83cf079c70e45ad8caa25f20abcc691a5634cc69a8d3102ae16b22bec1d9197e36b22b2c46f0df515862e880db1c19156632a8c18849335dc6b78d67069a3a44124455782d63cc4772453b851e0c7c77f44f7821234da270c2350472065402440a7814e1a9c79d81a280c7040c03144df864e398226dc63b1b250a6e236868f19ee0a6c39086af0b01135e1b685650f450e3e28f838f0939133e2ba8a6289932fb41b88c1283430684221419383263192087c283021d130e2d786a704121fac2ee445985ea25e221bc57b1245103e1bc821d07d208bc100845887630a1c19982ca85b3190414382a919f63f8c16642b78d4e1da2158c653166901f63f4807d030107be05080a30bf50676291801282832e347e940fd96b201ee3a080130a4201ec329813280f701ec02882990026148c07e81a50b76194c53a87a70ef21d147a28e7a8267137c542407b8992004c291807a824f2e24092c023212501ee009852100f6194c09290b480f715ec00981411d0209dc32280470682135c0ce85c700f617d43298883024e42d203dcda91d0209dc68b8d3d08ba070c4e1888300f600ec3cf8132833b291c1038ab8828315ec0df80468027194c171801316b1043e2ae8c208027194c00986291ef1004e009819d0282014432286530cb23e1c28d89f1186e09dc22f8d170bce16ec62a855d0efa2bcc84d87510a3e043c706890f1651043e028845f1a2e17d468e8207021e35ea0cec14100a2194c00986591f0e16ec52589f118aa117c0d4855d20b60734354874303de1a94130890515e50506009851f1ad2194c009851b0282191432c8e0d05622e7426a846d0b7627c44078fc8828324747df84f715cd04661038db91a96043e0fc8882802715ec0ce864500262d32059cf050b76210468e80b280271d0400940b382d239347ca8d970bf6345a009c2b705b2085c02883390c8a00240d285bb0ca629d400985190cb23e1c4808b9d13e2234462a81cd0aba3d1435487430e961abc0f786a50d3a1dfc0598af30b361e9c21b82410216043c7fd811902810b6615b8051001222ec32985bb0c8a369c32c8f87120227c4525855718a9004e3228012856f130c20784cf098600240d283b105020b64422877709ae196415b8bd889af328c6ee85f3037e081c100822b1e76345c2dd87571662) (ReplayFast.packedGroup 6 0x1b3c5e2853b159d046610382770c5a2cfc4e18da9024a00dc0cc82951f521f6c6a5811903a1075e0eb89ae83f72e6432985b9172d077e32b8b3283af018c16a8ace838b194c5cb418992d20f2c6fa410f94fa407c58b4001858e16fc2e080170b6a236c0308189000206942c58589021e0714198870507f223241f980a50126028c2d781f11fea0c1c13f81d71fa21bcc1b28983056a256417589fe83af236c0ef81d7207a07ec1308f3a83f73464036865303f629f20ebc65303ad077e379898303ce193c25441c5821e3c145ac410f8002162c2da85c111b616fc087809307e60fdc675821704f23c1417881c50bfa357c56481cb9e223a947898ef1005a08f41e081e504cd07162df8f0505e217040e2410f800216242c581a5031216fc2e080170b6a236c030810f06621c141fc88c907e6029405185af03e23fd4183827f03960d0413081df044a0d944c181e707ce0ad463e8b06844b2b544dc82d514f5077e3798a2714f62dfc497806d03f5072e17881c58de6212a087c0010b82162c2da88db0b7e043c17881c50de62b545dc89b9167a2ecc1888b0c838b1704694410f8b7e170400b894703be09dc82385db1e761d5c30140018b7e170400b85b511b60b8462b8ea30fca104404984470b62043c21a82cf05e22b241f78f1b1d4a3c4c66d84c7015e0f0c000410f98ae3a8c2df85c1002e1f9404985b1075a07c4208836905c216d446d83df038a072c679810f04fa098424a8224821f26e44c4897b0ff20b5c0874225920228b41c4806d081a1c3c1124389950e2dfc56f82d51989071662b8ea30b7e17041ab8c6b031216d446d8855007a0e24183861d0c2e12fc7ae41898b7e170400b85b511b6071462b85691d461f946358357075a02940518189025a034c7d58dd50c86125425b41c58b1211640c48021025a04c4047880908f233d40e2447998ce081c2ff823483130fe41f981890cd1116619886b1143e0fca21bc5c10de110ce0dc81b10049109e30f8f8501a2217a20ac65513b90fbe7378ead1e4e3cdc0f18c3287db02e440443bd8b6a170446d42f38d021a8c1ca42ab80c60bcc4d3427d93622092127c03f0072334a0e5c1cb11990836291851d077a09f412681bf0b8a16ec8248d0f007600441dd819507da083480085210142029412c83f30a8a180c15583d507b642145a68fd910f60fbc0a5807b049d0fbe7b28f5f1da23d6478784330b2a1a421f6c3bd04fa38ac0df43e798822bc40e689e4849f093c5088c2684fb1704126c51d049a0ef429180170b8e3bac0df856f1bba01441f9827d11490ef60f989b6849b16fc0df8d0f07ce0ef401d8051032a0934493820d136e17dc30143e79a1e0ef401d8195124e083405288b0877b02446808e2b1fe90ec675b861b1df50eae13b82350c5a345c2f084151f390e6e0d48988872b0ef4469424f9422093a1c9c35907250e4632e89a88677014459b43178b4604b421342e7812236aa16dc8110939072664e8f22821f337c1e18ce281c714fc0a58f38814f176c2fd408380a207240ab4063810616d403180a7010616e408740a7814e01447078083050e07246654083814e0a1c0418e0f01c618ec1738a2905b50b9e0538e0f050e038c31d806300a2170473c408385ce170404142e7814e0b9c189c05116990c164dc89f713b61fe445a848685db060c5b942e78106029c081c63b050e040c0d98e0e8107029c04182db80c601f4087c9a313e60bbc5b4407d850e18ec03e810f1fb1020e0538e0f05b606bc03180831cf10b6e028828700c62c2c1668e7885b311ec67284bf088a1512166c4ef1fad0b2e35982388537412465f830483cf0a6c1ca40fb83ce03ea156c86516910a6e1e183c71e9d09262b681b10b19084e51c87ee81f703ec44841ed9f4e3ec20f3c6550cb2079a0f5c655038d079e4fe82e91575075e4dd82eb14f9029e17280a681f70bb422c40a7814e174417480fa83973dd42ec8213169503ee18780a780c616fc07d80a705d2195455840fb95420ba44f440a791f227d2031c0a70af603ec00d800b0562018c70781c111ce347442940fb80c62d340538e0f00a207240ab80fa839316ec1d541a384f616ba0abc2870c820b3207dc0a700a216ec0538063056203ec46a84f510f6147429f814b1b0503ee70783ab034a3f64028828701f6210413b8f05035e01fc7268f9502d21acc11a81031b2e345c2f38e8f02ae13d443d8ad3061d055e310851f0eda165c1b3839709062ffc5f340fb9c1e3f640288d03050e15ec0e08d0f1dd62c2c07d81990a3e2404516869b00da055c84d85190a9e14fc0a583f907c233ba0abc5e30a32125c24d8708821b3ef40a240a780c6174403182b105d20c3a03fcde51ee60c7c31f82fa80c7018c03f801b010618ec1d8407f80c601fc2bd8c77012e006c2dc81d9062501fe03187d50caa1f8a03ec28700fe040c0d78e0e80c701f40538062821316e416c40a79c1e06bc0534083850e18ec02885bd020501f62e2815700c6020c31d864b0b7213042bd8f05108214ec086807d03460ba40e48a6f14ee29b42ae810918bd01f6193832504ee3bd468b81cb00fa13820e5cef51a2e17d435386b303f220ac16782051d1e00fc0e541c98caa2a4c55a836f10ea1d2c37b848d19ee306428e8a9e821b192c2dc84c1021a26cc4bc89cd13d6)) (q (ReplayFast.packedGroup 6 0x3ac421681ff01520cf4661805312a6388c05f8e99004e05846d282110242380c085818d00de3a946c786768423009c02986931ff219c433e868909e2098c037418d80560bfc0a380ff1a75058607883cb1d61048e202868b14fd03c64aa80f102463a9c6d2811101fe34ec24c83d909e5048e0918e03011e024404986b319860f14756840500a6022c4288e9901e207fc6d2815b0cc63a847594123811e024404986b319860f1475684050116214474c80f102161cac33b86e90a82152427e8122821700ac30d86170c3a024410b821b0215048e6408eaa81e303c475383c51d5a048c7548093011e02444aa86b31986101413f4123895e0442078c3c51d5a03c4217842b07d63aca085cdd51d2503c608581231d5e3694015808f0122255407f8d3b019a00f424c80ed01e205f414482870659048e26081108217024c048808b1d4a0cf466189531c46214474c823f02463abc08581611b49042e0138053005607fc054868704fa065c01f858b0216070c1538d3a82473a9404580930122254c71188511d3208fc19e8cc3004e014c24f802b03fe02a42578ea91b4a0584346868701fe1be413e8d3b0422065c066885f1d5500ae0158110816f1734701402b867a330c1e28ead02463aa405b81ff0126023c048808b12a6388c428818d00560c0475382671d5637ec2a2849f09fa10c2180ce2304ff024c1e28ead01520e5438a86f51bf6127c5f8402b9d32393c01590370061099e1ab83d9007e162c121c88d0a5d06360458093016e02440918ea9067a254c711885119860f1475683fd080210147558ea706ae06343388351005506361fe80b7067a330c1e28ead08023aac2028ea706ae09fc701871906c6022c049809102463aa44a98e2310a23a642158dfb0962187c6d285d702b61f747594123816e024c25783d70f223e4205bc3c51d5a024c75880b70a963abc0918ea907ae063441f83b717c23e320c6c3d7096612b46224123811e024404983c51d5a3ac42a88e230d66330c01380bf1d32152c75781ff04863aac09183fd080a06347538eb306ae0904180826704fa0d462c583d916550c0675684051d4e3a6410b821f0436393c749803f1a21048e1218eab011e024404983c51d5a154471186b31986014c05f8e99085a07fc1808217043e086c7278e9316d6340475985c90482198c3a4853302461c5a180c08f0122024c1e28ead0aa2388c3598cc3085a07fc0548e7f0e55090e1e28ead0aa2388c05f8e99011e024404986b3198610b40ff83510802090c6ca867b0cee1bd437482110a520f8a121c3c51d5a10040ff80a90122085c10f821b1c9e3a4c68085c90e0102de1e28ead1d6210b40ff833d1986254c71180bf1d32009c05b8eab08020c0425082630fe102de01380bf1d3202dc1e28ead085a07fc054818d08a61fc4389827d0cf21cac10b821b07cd063605f8e9900a60f14756842d0152024c1fe840507de3a9c74983570fca08ec1fa85c9031a410c3e48da4831b0d5c0c682431c9d0fbe1fe8405116e0d5c75340b79d660be402983c51d5a10b40ff80a9048202dc38886ff0797058c6d2402b84fa00ac72743ad99860cf605c89548603009c74c8053078a3ab421681ff0152024420084a108a61fc410b821b0e2209f474987631dde3fd470183011d4907fe1e28ead03fe0f2c75741ff87de0f1404981ff0b4a0eb20ffc3ef01260fdc2068ea71c160d54350858f0b3e36940ff82f99d3202fc4aa41ff9d623acc054808f0122022c13082f9198600e405c885b10ca388c19b83471d4a0cf40ff42f9878a3ab475982411d6210bc054809300a61f240ff86951d4a17b42e48d9b20720be2206c3c5078e3ab21fbc3c51d5a0fbc6e983c71d4d0fbe1e28adc87d735c475443e796d63a4a1eac3d50e9d0f160608954875b3ab456e83c71c163a9a1c4cd0d203d0ca62708340862316f4028430791e2035c4b941f39f2a1ada086c0d71a1205dc086414983e60524823430580ca0142178c06312fa0b5c4c542eb8c6618ac58342c7858e241c06c8a6e858f3d2c06b892c856b162c1c5429b89a2129213fc5131191089621f8e008417126461a420987762a2c68a85a883f7003c6fe40e781ce0f0c1e28e4681cf39041e58e42813f13f429f401589f62a346aa4001844a3dcc104820b051e38e4856831f0a7615a451480011bba177414d85f50b8217f42ff834502ce1acc13f858d1c1600542a2812d16ce10dc0fd8e671fda2ef45c68189013e087c07340158a3614643d98015151a13ec733830484ff0cc40de86b1007600fc3f6812d0a32109427d882f112e2a02000cf730bb638e41128ceb215a143c000809318560fca000d0ad0a1e38e41128ceb1ee6082c1478c3f063e000405183f30b8216d44a2851f0826105c29d84fb16ed00062b4828f01a6130c54d829b000108967b980510b8238aa0efcaaf03be29745518a0a83f7170427c41df93e6297452641d780c60ba416b898083a305c442641c58ad20ca41038ea308320fac21a417382e629c40288f991665066606b81771aa105ce5cc81c502e616fc5c8417382e606ac4d7417383ae066458881fb02e62e4a0ccc1d703f62e645c9855d03322e542f489af035615fc2e7874303e21a942308acf1ee6077a0cccb9903be26bc5cc81c50af60a640fd8b9310c60464510905b0e9a) (ReplayFast.packedGroup 6 0x4ee0d585851a1a0a82067c0cf0b8a392a09bc1371c9504e61b681ab19560caa09bc5c500a22c2432b8b2882532c8c07c8ac080e313bc03885190a9d02de05b8a14824f2d5c495407189d213bc0938655025204dc14c84fd185a052c5a68071160e11bc03f8b2f0a42055448041378ba21394583412989de0acc32a84fd09d2052c29f845b0b7627f40c98643039a123c1d08dae824f13f427484ef0982308c237812715f604a45538c2302960cd429080d7129904a627484ef1846049c57d86350b82313423784c10b76316c62985830aba1ca424b87450ed6174c2bf412789de049c2728aa6824f018c27784e9184611bc27e814b169a148403f894d02aa2c9a091c38705c1048614285ea822301fc03d410b83363f9c11940fb8b7e28a207bc2ab00a203ea07ac58b08c610ca079c28f05a1034606883311c4d03c63138d0a81a3389c1e783610b1903363158631185903262b5858c806700cc4c540c7942625ac4ac81ad130d02fe65e89f5149e069c55840b787362bfa037c30f05be01bc031847480df01bc16f89fc815706942e7407180c612a4583406f80c60b8c58340618caa018c52f82e905e1017e0318acb05de262a02ec5691df606c40dc812907e20092027c1cd000d00ce32a898480632734018804d170900c62e28e0c805f1714028402b8c4a0baa013c44d1971006621e83d4800f04440038ead07b6254c71180190306369407f8d3b00a2367a00cc02b026a006466180270156014c0038ead12a6388c2fe86011d663a64120802f00de19dc33f86c304d20ce480688a302b23a1c758402f842e086c10f8e93049a393a00cc9531c46054c00c402b800e0f6c756401992a6388c015802f0301001e00c89531c4600ac0c08019000e00be4a98e2302d236940c180ff068208c469d4019800e254c0a98e22800f001c7538da500620254051811101fe34ec01e849900320d541e886a112ca3e4c1d984ad0ace29a45a0820a8033001c75381111b4a03fc69d8499020a254c711803102ce380c06481691d4a05ac7588019012a00bc0ac80a3198602bc029844f1d522b7425180331d560d5c1ec8965071a05cc2c3851b207217240ae8e930bb63acc6f3824b0ca22ed47ff8ba11716164c2c882bb09fe1a3a019c401180100c66d289531c4600ac07f8d3b0dbe00644a98e231b4a00ac07f8d3b0c223e0c0c04019822236940188135000e3a9c4a98e2301fe34ec0a38e0302b612646618027089e0f640278ea915ba10ac019838b07fa0062027ce9900a635c43b38eb31c9e09f41df40339d32330c2c58e4f04fa08e45e74031800e3a9c01883d9022100c608880071d4e00c413e858b0a4e0332018c9531c4600ac2a18eb1085a001c7538e991986014c227803115ba35c475981810306056419c85108063009c057804f11de19cc33a86c30d4611540368183067209b200cc0af1cfe01c2003c3c7198610141b4844f12a6388c00380310c220062018c9531c4600bc20280af006204d473f8a7e8063254c711802f080a02bc22a86a312a6388c3088ea500a641540ac868d049617fc75940199d4a017402f8061142e380c749842505ee20c2003ccc31d3200c43768e99198600c433884f103d21bd4202803306d2014c227800700be002c00c80611d263aac21280bf04360d3c42c80b709420dcc75484d907ae3aba018c4050cf61c0c38a872b0062202c10b821b1c9e3acc749819516d609641078eab0b923672003ce99080a00cc02986f50ce213c413e81e9017e34ec01d8007016e3aa46d2811107ae031c3318eb3160a20fc1a5847b06c235042598375054e15ec09340c782c603dc75884af02e502de69d89531c460d3421583a3057e2fc41ba8631090a157407680f5028e36943a88e0302b6198c2cc40079a76008406380cb1b4a0444701815b0cc63acc5828ea9069a10ac1d18bf106ea18c4003847d0b3100be217842d1d66094c758402b875a03c4758802b1c460f147568551085a07fc05480f308a61c4c33c802f004e01c2017c02f1a7600ac71180d1011e04d409c80b681e70f14756840501e63a9a017c3c51d5a03c4758802b1c46154421681ff015200bc09e81231d4e03cc345807081e703441e28ead01260ff420087e51d5500ae01580cd9a7602fe07f8da48057023c04880930d66330c01380d101e23ac401586170c3a07fc1e28ead011603342538e0302be03cc05f8197054e2e241a581c3037a15ec2c582171d4e1014058869706e902fe047809101261acc6618053004e02fc74c83c51d5a03c4758842d03fe02a413e8e4f09e2119c10f866f048208ec33c8eb31d26365403983ef1d5503ce05f8e99011e024404986b3198607fc1e28ead007600f413e8e4f1d4e13c410f9037016103461e28ead09fa042c0688e030a3603cc66181390276388c69d80bf1d32048401d803d04fa393c11c8ea7043e10144af4121805613f408580d11c0603cc661813b1a76146409a861b0c2e3d8a079c0f10056187427e80d10a36146428b8e03021604d404580b91c4604dc69d80cd006a37cc07982a7051221dc14583f1058503461d682f90056042c09a80d1011e04ac1818e9300ae0bfc752824501e23ac40b2826104360f1475680f11d6210b4015861b0c2e18740ff80a9004e3a24548866104fa3aac20284271d4d042e1e28ead01e2)))) (q (q (q (ReplayFast.packedGroup 6 0x68c147803d0c3600d428c823900220b3c0c181750bfe18042ee8e33092e1c2411840298a3200e40d1861b0a3e12f42ee8d710072068c30d80290a3e12f42ee8011160a3b6a01cc1a30052186c72d851f002201cc28c80a9007208ac01f8fd50fa222941f940398346186c01480110a3e1464039828f0a4208840318009008201d401c8fd5046203fc2ee844100c61bca07fc8c9199d02a62ef8c1b0bc5010601480410c8211c424a84ba80e7190423884eb097500a60d18291052600a4833802500e6131401683cd0cce1f42039c1a305220a4c0149067004a00b428f83cd0c36088428c82db0a4213ac039818d0b8d01ce031828f001208c4149829120ce009430d84af0c82339422282d919ae05ac083402983460a4430d8e6d055a00a4016c37b1fa900a60d1861b05220a4c32080250052146401682db095e0b640b5886e805b068c1488293044202b40e140298a4208fc0d182910526009428f861b044219042388217090a31ec25f84eb06aa0d741d48b830bba178c054822b045e00a42e4802d0eae0d145a6402d81520d2c2d380c50d7204f409283390af6225c0168e9103ca01cc63480ff1919079633b867f0dd21b0c11e81e51e023c0c21483e483cb0794136423d9d360c6475a402d805a0f1c1bb86ed0cf601cc63480ff192100a61478063042e0b147098007067221843ab86b917ee403c7798029047a09a4360867900e6374466e423f8a32068c1488293004a147c0d2828f0c360884238808f18f63b9440484eb06aa0d742f181f11662018c11f889716362a1c5ed893503322f4211fc0630ca615542e88659019e3e7c61b4223853a037a0d1c1a309d613a411f41a3844611c476d87b50ad2088432081a3043e0e1474087bc847f21cc62187b4847700240c18175000e38b470f8e311952078c20189c684632e7c53d8b151752066449742238f6a125c0d18ee10c82096a110cfd908e2312c2ba8577050e31c468e83331dc1087e1ec864107a621aa10cd01f019d07660ec9045063908264f289d11332140c4bd41d782f60d120c4c1530691058666481e519b1050676181e51e0d04ee089878b0061042e06d836b09ba41aa07cc41513ad011611d860f0275010e4818e271a2d00ce7eb90530ac6011401985c500a2010c52c89750442013a021c5c500a200cc06f86550b8a014401980450ac6414c7eb8a7d14be03e41ce84d104123782019c10b0532192c30a856320a63f5c2e285bf0066050410c849d0a3214843968a390a7e0ed4110827d008618045c68e9d198905060b080330b7e1714085821f0ac6414c0d582990312075c0a08d551ce214646d48fae83130ba40c440338b8a042c2b190531fae30ec111818905ae00ca111c4d109c6275a0c4c1c91a2a40420b0c5bf0b8a01142b190531fae1f5c0c4898713b20e7416b84d101f205820c4c5bf0b8a1f5c022856320a63f5c0c48aeb16022bd41ce853109a20ba47948f911e710626111804482330914503410b8b7e042c2e287d720a6158c5458fd7053201140c48f0510823a040b4868519c206041ad81190fd2345a0c4c189009a27620c4c299073a08c40df80c709a23a12085c23f0af60a647eb85c503123c1413b810b006609f401f8125048506262b18fd7047e15ec14c81bf0442062413e803283133f5c82980450aba08fc2e2856315160a642bd81bf018e0da42c0821f0e9a1b3c300818903ae0a9211fc2d7047d091632a80be847f0a04022855d06d2087c442423185ae134479440458b7e08c414c821f0ac6414c7eb8045042e06fc11f8c29160631544fc80bf05aa39c426585c5176908fe14c8217037e195457b89eb147e08fc16a8e710b8a0f245d24045808a158c42140458ac63f5c0228b030caa2bda022c2310532087c2b1905305aa09140d588bf008a1b4c36586af1bee092c60f88c318aa291462881190582033a125c23105aa09140d5821f008a1b2c3578df70d9a1bdc12584cd0ac6414c126424b84620a6410f856320a6355473881bf007604940e1824b049b1954614424b832a087c32586130ac63c5432a8c63181e34f42f1851f0a32306a122c56316bd08fe57b8c49148a0a040d687c08087010c00381e31ce5011616a80448463158c017823084770dc42ad848a8463086c55a42238ac63f5c0e682d5000e08865968db70681087e06a814c8437195406f421180260c32107c7ef093a187423b8c3f08660c5c11081951279013e16f804e836f06dc154420d839a07a2081c10300f9082e01f8774837b01344ef400b8036002c0de41ff8caa033a0fec55d065606ac6f741e98f0e001a0e2c30701b2036c475405d9cba01720d1c56f099d067e73685ae8337018c3d740bd817a3ba20cbc0c117c9033631280cc831b18f4111416584be09c2033c47b00cd058e06b826482c30824794415f8e6611b426c87c282b72be457d41558b7e16d40ad889115f6064c4f781cd02a905762c58d73059d01de03b803082b71e0c322827701be3c142da85c1165a05540ad8af7174a27ac31484e70f4e2b4c3bc8b7d0d8e342412a415b8c4a17042da815b130a26cc27387a70ef21b1c68480fb04a9056e0e6804d15a105567828b2d000d037e6b48aa712f217140cf40899c1e3f64681820d09be022406f81fd0345051e18f8b4c81e70c7c079405d80ba071209ecb7d0305) (ReplayFast.packedGroup 6 0x15e4688033098214ec02b882301be025444f84eb013700c406d8e54812b00cc2608055039d010604a804100ae14ec01984c100aa014c01b809b0a3a146c05080a909da02ec0bb80d9027e1a64364871f194e1224307829f0ff60dac3fe40bb80b2014c3c787990f3a036c056c45106d612345598408815302a43db878f0f4a1fdc3c940a980aa014c0bb80d9027e1a6438f8f151002043440d40a180aa014c06f882312961eb204dc09b0a3200c204dc04100ae14ec28c80530ffe205c086851d0f41015e29d83110f0e015a043c829009e1f8202bc8c1010e013c02b40879052195441140418082026a042c3110205010601785c50081015e3f086550fa5010605485bf006616e4324851b037e147402a8053010e010402b852b010a11cc1c580a1193e325c64a873f03c2326a050c4810c321b8c28a88271f6e1772042cd0504e60b9c7034057837e015402c805300ae32646668cd1196614540638c8707420ae466040418e621afc0208084810f147402a805300ae018c0438ccd0bf23822043c51d0a56021c050832716da3412043c52b00c60154029808716760b245b6812b1b66341464d80bd16e1021e02a8053123214e4240800f0256021c64d40a98b7e147428d88411e0a016c0b48165066e018c0bc805500a636a4117812b1935026e017805900ae026c06f88d1019e23146f186d90dca175466388c10b6e22f204dc09b0caa211a04dc5bf01361954406409b80b2015c6f186d90caa1b9446b877311bd026632a88e4812b239432a88ca811301f4035cedd032501967b9831f05f5018603180fc8027004c32289010a4219145a6865300f601fc03084d300ca01ec03186450cb217440678c25035a03c2032c07b00c6018400982170af619147078d030382343c00d8f730ca6134c32c85550112033c62c84f503ed018610b857b01fa02d432980fd16b201fc03186451ad206b40c586590ef2033c030828309aa21142dd8c548027196432981350026018c10b857b13e2019462c8e5f0d5e1dfc03580b500e7026c6ae8c2480d7196432989f1026a019462c855f0c8a085c2bd80df037e08a400480dd00cf147c70640658cb2194c4f881a90c8a2d3409a801300c6085c2bd8111019e019462a862520b61d3435786cf0efe407c32380df1c1e36d40ab8e0480cb19643228b4d0222033c32989f1035204d40098063042e15ec65185bb03e2014406f81bf0daa002408e851b1739018603186471fb618146f74049864236b2020cfeb068d00e61928d48806f00e416b80370b5a00e416b80de807300dc03189850caa0bc201bc2e901be0b7c03040298072148401b8029070a0dec28f8049008200940ca805b84ee07b44204049806e1484014851f03b5010600f8029070600b41c281c2807300b401483850706006c01c403da07e08e201bc065169900b6274800d0a4200b4732806b011602540bf8b72805b00b40d7802906f631c431740358456348c6d68214805b00a41c2837b20ce21c4833802906f631c400d8036805313a428f800d08e2085c7ea85210a320e9c0148535005a046c01a8065055600f404c87870eda0e9425d836707ba1e145a28b3f065e072c1088ac8807b14840148fd50b821cb201acfd5005214842e0872d005a046c2908fd5005214d427483490eda182c1d280c107b900b613b852109d20bb2014c5c5001a0e9c28f8fd50a4200a405d8237073e00b483384e90a3200d401bc4e901d23fc41544035947200d425e88c9096d00d615580bb047500b613b80298a3e3f542748239029e2dca006c02d005200d4039800d09d2190423883a700ce047a006c0a9005a01cc01e80290c8211c47c28041009200340da8519006e14845a680f3026209dc27089c3208e39343fa4049807a0c4c23880730c822ff40164041806a2062016c521009200b4274851f00e600d4014864108e214643da804104060e9c0338578805b147c039803500521904238802d1faa1ed42908385043e419c137805a809300f4024854d0465012605480350f6a16842388573006a00f4014864105a201245a640a980e600f42e3404180820b0a03ac1470fe501ce01a84710dfa19044d6405b8af2047c020c00f034100f62758fd6806b186c1438293007a010472d80350a4213ac0758eda806b00d44208b4c8083147c01e829305220a3c143802900e6016c2748fd50a42010407540738a3e00f41498291051e0a1c01484eb00821d5476d405b8a3e1484148828f050e00a403981c30082373c0398287051e31dc01e8519006a018c02d823080e7018c143828f007a14640048231006a419c02dc05b00e621040ba40739c660c5417380c280b70a4414782870052190423889c31d1a372c52b403d8a32148401e8291052601cc02d802506aa0df42388081092a19047cb84b480e700a4147829119a6162c1488029051e334c14381c3007b0a441478029049d00d6014828f052200d428f804109d613a430d8e5b027a09dc01e40418a42093c76d8535058500d601a8521030500d628f8291051e0a1c01480350a42393457681c3088500f6148828f050e00a432084710a42270c7268e8c806b186c01a8293015a163428f852107da00a413b8328806b347401a40398386419a01ac521030900a601a81a3052608843a98028806b147c33380290076039400480630442)) (q (ReplayFast.packedGroup 6 0x162032c7b100c903c601880db01bd03ae2ae8bf281cf03043cf40e583c6001a06ec07d03bd036602680c78d7216e406c80c71769036635c85bf0676036410d8a7c81b330ec3eb81ab166e1f5c35c8c3b00be42240fe874d0d9e407c06c865501ba2b5a06cc6b901b22b4206ec53b021d036629d80ce818f19545d240c380a2406205eca1d0026242a053c6c70cb2088a042c64510f5020610c80de80730e444f840358826180a013c5fd0109007613c8e3680134064000c2770012009c2df85b50b8203ec02880350c06000401c852502ba00741098043010100e60008277006a180c01385c101f616fc0048525001a20fc01c8081803a20bc35c4039811e0244040858b059e1acc420400184ee00d430180270002002401c81f900f209d4167858b084900e60138d1d010200e4782408184ee00d430180270b82014400080fb0b6a16fc05280930bea112c040851f02ba076400e8a8d105e02f2040cfb11b96003c040803c806b009c2e0800101f609dc2fe80c3049200d417380a701263cec7d88e950429029e2e08757108100d606182490bfa009c00080fb04ee104c2108e95059e00d411a40279e0a029c68b80270b82031c1038e951fd621a2063c02704ae002407d80a71a2e031c13b8d1d1fee0c8c77a852501a7182c06088408193195432c89fc818f029c68b80c301f61704028815500120b3c751858d0c3210843c2852503d61272061c0fb0b16107c16740a784ee009c2da805d04b203ec0048f05108218dc0b4833705fa0ec40f9405d84b23cec053402781f6016c2e085b504ee08d40fc84210c06106c66a81ef004e28ec7824027801209dc11a84210c0616d420d8cd503de03ec013812d0c5a347478280f504be2432013c2770b8208d42108603001216d420d8cd503de404c28f862d0b1203ec2df802100863c1412f8337052e0c2c069861f0b3a190a004c5c10a3a146c02d851b0a3a030c42085b50012017401382cf0c322edc2c64009818617f4373851d0a3216fc28d84fb01de002202ec0c31a3a06e40d8877b0b6a009e78286e30a3a059428d8277004e145c79d85db1971009e013817100ba0cda061c8410a36345c598851d06b502f607782dd187502ee1bf80c880d335a4685806880fb194c05f40738ca6196c32c8b630ca601cc03e86450cb2292c0098e7909ce170435c407d8c8a1964031865300e6292c0098e790c8e18945a1407380e619640318653001a00c405d86470c4a31543d8807d01bd02ee006813280e71964031865300e501f606d87aa80d31964067404180824082004c063151a005449f82c700120ad4808401180220cea00ec4f9001a13ea008cfd9003a018c00881c9092e13cc08484fa803b01a42da801c80d3007403e82870c7e0d6405d8287003a01f403440bb92ca0aba03ec63f050e0d6405e401d8022014405d807d0b7e005c47b8175003902f601f8242817702ec03ec07d0b8d02ee14388a0803b01440c1904b01ce126c20e8d5a802302ec010836100220a1c00e802316920d7c2b883b70146024c722863b00a213e40c38b72817702ec05e85ab1c4d02f65c78e2681770a1c05d80bd12060a1c02885c7076606dc0c840bd9ada0a1c2dc8fd7076a12b44d640bb8b56332a058c22d031101161b881ab00be0112054c84104ee256c3cf8d1708be07b202fc2df00be0bd4037405f8b8a00dc02f80510335017e01b80a90776014402f40a98152195405840a9877602a2058c06305de2b12057c52d0a6e2ba2056c65500b102a602880368143195c02c409b80b219548314099806e143204ac78b15dd021e571893902762fba02cc059188e021c2e28ba0810f01344f340858bb6109202cc659186d015e7ec89271fd501560d583892111014e7928ce71e563cd40588405015e0bca016c4fd005a052c27e802d0a7e04740378e16809f2a1c488806d1415010602086530082196446840498dd601246804001a15a000418f8149051e09dc82381671f2a0d6c30185b50d6d01060208857109e195c46840418082013c04c8053062202143c388c10caa021a029c057012a026c02c805500a63da428388a9006613ac44a40538066015402c80530e661cd439c870d0d761a7c36e81631bc6028446080ad017602a427587a110ba148c43c8451081502ee02c846f0a52049c14d88150a7620b2056c03300b213bc2768833110e14ec05d40a1815a16f405040bb824e205a050c03310ba02842758172815b00cc02c80530776028405484eb0f42148c43c845108120db42db888e8153221c29087a4814300cc02c849f024e13cc05085210f25028629d85210f29026e01980550ffe13ac27788010ff611bc29490330e661c3414d85b91181025601984c11caa025406c878f0136148c3fe409b8066130402c8055205e0dac47487fb0b86201a04ac05900aa057c3b84057806613040298803006e015c44c84eb09da222443380db012a20e429d881d0136043443e85230f51026e02c80530159025676b8de280af00dc401805500ae222404d88391bc61b6c34e81630129026e401803700ae222429d881d0226025629087a880af370441e872510721b3c29d8c1d1039013e02088cb115a025444f846f00aa0164027850901be1ce436e8de300ae033a027c311010a1e1c3e988c1009e208a04ac03309820c14275809b01bd) (ReplayFast.packedGroup 6 0x20aa01ec3271e09009613b80250146007468e803d08be180c782895b069100f613b8235003a06247d84025803a02ac84d8d1d0d4e067c1d58d170bc215d428e852308ba0fca00ec01d004a2ae402d4025800209dc0128465007a0b3c062817d0e5a0094000827708ca16ec00e8603007a0b3c415805d007e225c0dd403d81720d22012c0ab2136347413b84650c06024c03785bb0122023c824805d040a081c00e85e700d6000473c82171e0a21043558feb00ae02e40be81a5010607542a380cd16ca120c28b83970a4a041c2cb8052803b09dc23286030bce023c68e80ab2136000473c85bb00d615741fe851f0a3607e403c801d00aa081401381a5081e01bc1b4838107b200942c0882b051a1d0c3a586a50dee026c01e887b01c5026e035802b0b32044404d84d919ed02ae0558d1708ca117468e82771e0a210405480e71efd02ae13b834904ee17242f380011cf202cc0a98235059e07c4055411f8caa020204dc7590a3e2492001c0030135022e001808a822f000c282405980060162027c003009d00b6001802c8227000c10440b7800602da088c00302b5043e001812880e3000c038406f800601ba071c00301c5043600184c88217000c336410980060fea083c0030295040e001845a81ff000c0e940fd80062a0a07ac003184503ce0018bda81db000c49a40d180062982061c00313f902c60018a48814f000c52a409780062bea04ac00317d902360018b2e8113000c61640858006316a040c003160d01f60018b1a80e7000c50c406780062b02030c0031575011e0018998806b000c4e84013806e0662005c47300a9000e0238061000601cc3bc86c700260ac400582e1034a00d2005c51f0015018647b8012808f000c03f8b588007000c009400b802623dc00982b101f6170400540358cb20202009c645002639e2001c5c10005004e03080fd16b201cc3bc87450026011c01a8013008e01cc3bc8745034a15fc30680a6806b06942bd87b11e8a0222009c5230a3e004c0ce80730ef22d64088851b006a22fc0d5865302d900d614c818e802735a40ce80730ef21d140098df7034a383a009c645213601f40338d6906a6117c009851f0c8a13d4042809500690216707819c806b16ec042845f10da08bc212805d00690216115880519461f3203ecd69033a19140418b4c807b16ec320845f007a180c30c857704ba20d404640679ad20d4c009819d00ce16ec041807d0036025c19985f080fb0de41c0851f0a46087c07687be80cf147c042851b033a0da403987790e3a015467b864500cd004e329801280f7147402a4013816201ec03987790d8e018c2bd80130222286c03e80bf203e283203ec07d0162004c529807b00e61de43a2857b1c1e340c0d2870b0be63d14528407d816201ec03987790e8a15ec6fb81a51c1e01f205ec51900a902c62bd80bc815f05a442482ca8017002c06340ad818e2fac0cb86f281370acc02f820d032502662768032812b0fa4801821c8117146c02a809501162cba04ac1510646059c823408b92ae147c609872f18b5021e7928f1f0a02384203bc1ad054901a656183dd018d016648f80ce8093190425d4003812a021c02c8645018e000c00b800b8c8a19642e880770aa9000e02c8095010e031c04c85b5000615a40918331128a147c2c583310a321bcc2fe87051d29000e28f811700b2191404c8017010e2d6417081a50b6a29d404a8069009201645ac8087012a026432280170b6a29d417081a50a3201a42c58da70d620cc400583090642000a005c055018e04b40b780a3127a2cc419183b313062b0c1b28ccf154a079c0e382bd015d000e5ac8087012a016404c8645002e16d453a82e1034a1464034858b0d620cc40058589061217bc19187b90006083c300833f018e1bcc1da847109662e24437400380b2000c3228017030201643228099002e021c17086b10a32162c198800b015a026c30e8b8914f1000e5ac8059013216d43228017010e031c0458091011e09ec3f486031856000c06880c105c20cc4358858b1a02146409680ad013618745c48880815b185c04dcb59025a24341a240998012016204ac2e5010f030c02cc0fd121601ec1694055813603fc02880590436015407f8087018e02b457780f5185e04e44ef4087813202b45e44055820e16fc07f8011018e0154026897680ab041c04a853b00aa07fc02c4055810e03fc2918063018e0a0c02a8bcb01e6042c5fc4055810e03fc04a852300c6031c02a89bf06da1f2c0d28963014318b405882ce80ab028403180548143021c2918107012a03d429d80ff0022018c06385b918722a7459289e3179a06ac2034095814203fc0088a65018e041c4cf8b5309c603cc04a8b5081ff171408340838106383a079c521010d02662918086812b02542df8b54810f026c0438106807b2d9c5a48205007a106c3ed4087813203fc01984c1010e14ec03185bf0b8a031c02689e111e6272c1238992813303fc043803300c6199c16680990a7e016406380d701e6013408140f3892e355a04cc0c7009a23ca043c0f3010e153a04ac1ab0131021e02c8655010e06f40634087806613bc27680ff010e016404a810881ff016407f821a8213195460a40958caa025207fc1070b8a03fa083c0f30a9d040e4ea89de81ff014404d40f581e616fc2a740f38ca6))) (q (q (ReplayFast.packedGroup 6 0x170400487b10c8600540118ddb124e3bac7e68b89003e002a006c0250551001e001801500462404003800c804b014400180090f620054011806b00de170428f8289000e00940138df3191607a465a80ff039a02da013c00300a2147c00a80230512376c7e28007004a01c481340259202000c45d800d801a02f2011c5210005005600180510b8200042f240078006147c003400d8006002402a809f0076324c652811d021d001e644890100da06ea001c003169a000400381bf00062d34000800d000e26d456380370b820052006cb4d0002001c00180fb037d001e00185d1075e2d340008007034e3222003c0070a460ebc02f80031c1a2afc7d94007875e017c00180070ac234ba003c05f169a000406a8c891c1a06ec0228e79145237cc7da89008007000c1d7802510f6017c707802509ea01f46e44003875e2d34011904100be001c00680028047009443d8025169a3f6406a8001006a00c4058874701ea008c2358e791b6a009c2444035924a00945a68fd901aa000432a80a7018602240118f151cf236d4013c7210d5e416c5c7806a804b008c5a68001016a0092001c003022100960378b4d00a216ec0f481110192000e001811e80471b9c5a64017813a383a009c0610096021a007c00f0096013478e400d8f622d32004c66700460c4c28f800d0a42199c03780091cf2008c480801301ae1742009cc890ba201cc0dd400d8cce0172004c013001212540a640098b6a00240118667002e004c28f8edb004e003401e8024801b003433380230026147c00485b51db611c401380f7002e3e6c25983bd0742001c0888035007b0d6c4374035817a03dc437887f115e1cc429683ff0129009e0518b31004a21bc1d9813d017601441984013892e008c333800d08ae126c2c68497017a14840048013003e32ec02882ec803f007c14a8fa9032a24f44a4401389361634290851f0012069405e80d5004e06cc009402980ae01a2009c5d1191206ec480801300da1b3434e8143023a07fc0464027862632ea011c5c10b76008c01486671cf20ebc0d48c888047199c5a6866700461484035851f005239e400685e50f360ebc64481bb1202416c036874b0e9a1a7437786bd044e07c40138d7507be00d41c287db000a426a01ac66709d23b6c05e80e90aa61f6c84d40278cce13a4290808101aa03a405e814502863fc408a811d06160162011c66700d6003400cce790ba201e432a83af03fa025a009c2a50546017c14088dc801b00342df800d0023170406c83ae801f3c840298f26801b19040068471001e004407487751c1d003e00984eb0c8211c400784bb08e2003405e851f002613ac01388730c8214840118033003217141d989030321009e320861b051e01242488db2801f004c275852108e2003c02488a7089216e470585c504260eca007c00f002613ac290864108e2187c01185b90af1008e1ac8212801f004c275852108e2003c01181fb0109004e00681bf002602f4290864108e22d3403f850b007612e406584950a4202f40098b4d007a147c0068fd5004e38a41a040279cf203740138035037500f618f83270079004e28f800d0a42004c39886bf06922d32009c5211202020c73c8013035a1742009c51f001a148405e8c891cf2004c03a806301a2033c0bb80d700ce3ef403b4013823a3254027806d002603ca042c5c5071d020e0068c88802319040068471050e00447ea820b055d02061b48fd5006901f60818655022d01e604081fd018501860308f2c80cf3f74033814480e700d465b406780e601b403e40619e6a140470a405d803a2d3202dcf2f020a371202bc43b03e9015651280850a520222029c3c1018d01361e180c680970f1c06340478096031a01fc4fd07f100f627e812e807713f4098403586da031a016c03701de07146a6402b806e13e43788e70804f36840808e20800b0f8405e4001803a001402880c7000239e407b84fb151a009c56380ef009a2a6401a8c3106de06946b282cf08460e2a013c01d000a03dc02880c7000239e413b851d0a460154084804d15321d1c01a88e31862036c59c81a5022622e484d401d800a09dc000801d0c06171c2d28025818e03dc66284950de5007613b80d2800b02ac84d85bb00d600740128207040200fc0518027209200f401585190a4200a402a853f020e00ec8238005005a011c033810f169d00ee5a3802d1e3204da016c02d120100ae01d802704ee02ac84d801d004a080401f8f05007a16ec035802b040e000473c855d00a6117c28d808b0c06179c32a80fd019e025c088812080a702ac84d8525004e00740128201007e028c2dd8277000207445a3816900a638fc27a8b7280a7180c2ed85171cc6185430e847f09ea0c6c1c98068807702ac84d801d004a080401f827702f60d22013c2770076009c0c482ce80773c14055909b004a0074100803f0146347405440278156426c00e8025040200fc13b822f00a600ec0138d2503ad00fe68e82b6804f09dc055909b004a08bc029803f004e08042dd9045007601ac0008e7900ae14640148055020e14fc2e881bb075e01c40b0814121121274201874308d219aa02bc0010156426c2dd805304ee0094117803f004e01ac73c8037158e0ebc02b8061021a03aa013c45f004e180a02bcac7075e195406f810b01d5014e012822f0002) (ReplayFast.packedGroup 4 0x3c12007c0010b7e001c1cc81bf0002030400581811c9a16e4300816904fa172c0ee400b8a46000400185b90b7e001c0048033071600dc005801702f605f40568015037e04940a982771e0a010c463823500f6003c12b89fb0026021a00ac38b0029005e0008007006e16fc004838b108206fc00ac0131cd5002e0008007006e16fc0048003071616e401981a5014202fc005834306921d74128827b00f6005c00a852d140d005e7cd8225001d002e00085bf000e069405080bf006e0024001838b006602b4503800b002b0e2c792801381b21cfa008c04d1a9d00360b4835a801714b403d4009800200cc24a8001017a16e4019852109de01440048037013e002c00783b9076e0ed405180211292004a005c001006613bc2908e7c800f00bc00040058b720002001c5c500032d3400285bb000e000c00e800101ba06fc004802a800f16d4002c011000a000400c806a800b01ac0018001003a037473c855d0006148403180011cf215fc3a686cf0ba23fcc48040018006014428f85c11cf2001c7078fd91a06019446a81a501c2000400b8eeb0382343c035801b0aba002c05e803f2136035403780030a3e15fc3a580710d3a36f402d8067000a03b2005c0090fb602f424d84970f9a00a2003c0010006008c28f800d1176001c006800300a2)) (q (ReplayFast.packedGroup 3 0x36400286570caa00044d040058072000600080090066001424f907a800b00042e28001001200cc279800f000e002400580050ab203c2002c007006e002c00480ef000a00346a940058002002c003800901de00dc01980050c72012c0088d4d095a382c3b380a51a5e3aec072400f8002003c04c80f8801f000400385bf001e00dc0058009038a03bc0df81191a5d003e00085bf000e00dc005800901de071442082771e0a046c0b481651f2a0d6c0578d530f12012c016400d87320304005800700120ce400680ef006e07140c085430bfa18046ac8d471aae011c0ac824104d610e43618040801b0e64005800f001a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26488 : (runProg 6 (evenMask 217) (s26488,get4 s26488 0) p26488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h75 h76 h84 h92 h94 h110 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s26488 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4279,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1053,Z5195,Z1053,Z1053⟩,⟨Z1928,(R Z5769 u112 112),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7311,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z295,Z4532,Z295,Z295⟩,⟨(R u57 Z1239 57),(R Z5366 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6901 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7545,Z3380,Z3380⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4930 u112 112),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1487,(R Z5498 u127 127),Z1487,Z1487⟩,⟨Z2310,(R Z7047 u75 75),Z2310,Z2310⟩,⟨Z3663,Z7706,Z3663,Z3663⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5090 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1751,(R Z5662 u127 127),Z1751,Z1751⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z7178 u75 75) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4342 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),Z5249,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u110 Z1965 110),(R Z5798 u112 112),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3018,Z7403,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4596 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1312 u58 58),(R Z5397 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2198,Z6925,Z2198,Z2198⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩,⟨⟨Z621,(R Z4978 u127 127),Z621,Z621⟩,⟨Z1581,(R Z5550 u127 127),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7075,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3712,(R Z7743 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5120 u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1787 u3 3),(R Z5686 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2643 116),(R Z7207 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4083⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4404,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1139 7),(R Z5291 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z7469,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4655 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1364,Z5429,Z1364,Z1364⟩,⟨Z2242,Z6959,Z2242,Z2242⟩,⟨Z3546,Z7608,Z3546,Z3546⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5020 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5601 u112 112),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2449 u112 112),Z7107,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3763,Z7777,Z3763,Z3763⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5141 u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1822 4),Z5715,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7249 u75 75) u92 92),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4478,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨Z2069,(R Z5862 u127 127),Z2069,Z2069⟩,⟨Z3318,Z7504,Z3318,Z3318⟩⟩,⟨⟨Z476,(R Z4720 u127 127),Z476,Z476⟩,⟨Z1403,(R Z5463 u127 127),Z1403,Z1403⟩,⟨Z2259,(R Z6995 u92 92),Z2259,Z2259⟩,⟨Z3609,Z7654,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),(R Z5064 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5636 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z7146,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3809,Z7841,Z3809,Z3809⟩⟩,⟨⟨Z972,(R Z5166 u84 84),Z972,Z972⟩,⟨Z1879,Z5739,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7274 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,Z5203,Z1064,Z1064⟩,⟨(R Z1946 u46 46),Z5774,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2941 57),(R Z7333 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4559,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u121 Z1268 121),(R Z5372 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6906 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3386,Z7553,Z3386,Z3386⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),Z4944,(R u12 (R u4 Z560 4) 12),(R u12 (R u4 Z560 4) 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5514 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3674,Z7712,Z3674,Z3674⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5100 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨(R u116 Z2590 116),(R Z7190 u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4367 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5257 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5810 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7428,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4619 u127 127),Z334,Z334⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5402 u112 112) u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2213,(R Z6936 u92 92),Z2213,Z2213⟩,⟨Z3509,(R Z7590 u92 92),Z3509,Z3509⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨Z1590,(R (R Z5571 u112 112) u127 127),Z1590,Z1590⟩,⟨Z2402,Z7082,Z2402,Z2402⟩,⟨Z3718,(R Z7750 u92 92),Z3718,Z3718⟩⟩,⟨⟨Z877,(R (R Z5126 u84 84) u127 127),Z877,Z877⟩,⟨Z1802,(R Z5691 u112 112),Z1802,Z1802⟩,⟨(R u116 Z2647 116),(R Z7220 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4091⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z4420 u127 127),(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u7 Z1148 7),(R Z5296 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5838 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3105 116),Z7483,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4666 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),Z5441,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u12 Z2246 12),Z6968,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩,⟨⟨(R u110 Z682 110),(R Z5037 u112 112),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5615,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2453 u127 127),Z7124,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3780,Z7787,Z3780,Z3780⟩⟩,⟨⟨Z917,(R (R Z5147 u84 84) u127 127),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5725 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2719,(R (R Z7253 u75 75) u92 92),Z2719,Z2719⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨Z264,Z4484,Z264,Z264⟩,⟨(R Z1206 u56 56),Z5350,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,(R Z6884 u75 75),Z2083,Z2083⟩,⟨Z3333,(R Z7522 u92 92),Z3333,Z3333⟩⟩,⟨⟨Z486,(R Z4904 u84 84),Z486,Z486⟩,⟨(R u12 Z1408 12),(R Z5474 u112 112),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2270,Z7003,Z2270,Z2270⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5072 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z7151,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3833⟩,⟨⟨(R u4 Z982 4),(R (R Z5172 u84 84) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1903,(R Z5746 u127 127),Z1903,Z1903⟩,⟨Z2836,(R Z7283 u75 75),Z2836,Z2836⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1073,(R Z5215 u112 112),Z1073,Z1073⟩,⟨Z1951,(R Z5785 u127 127),Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7354 u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4568,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z6912 u75 75),Z2166,Z2166⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),Z4950,(R u12 (R u4 Z566 4) 12),(R u12 (R u4 Z566 4) 12)⟩,⟨Z1560,Z5523,Z1560,Z1560⟩,⟨Z2332,Z7059,Z2332,Z2332⟩,⟨Z3689,(R Z7733 u92 92),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z827 1),(R Z5106 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨Z2625,(R Z7196 u75 75),Z2625,Z2625⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5267 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z5818 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7447 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4628,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5407 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2221,Z6946,Z2221,Z2221⟩,⟨Z3521,(R Z7594 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z650,(R Z5001 u127 127),Z650,Z650⟩,⟨(R Z1602 u127 127),Z5587,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2407,Z7087,Z2407,Z2407⟩,⟨Z3735,(R Z7756 u92 92),Z3735,Z3735⟩⟩,⟨⟨Z897,(R Z5130 u84 84),Z897,Z897⟩,⟨Z1813,(R Z5697 u127 127),Z1813,Z1813⟩,⟨Z2656,(R Z7226 u75 75),Z2656,Z2656⟩,Z4100⟩⟩,⟨⟨⟨Z194,Z4462,Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5306 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z5843 u112 112),Z2041,Z2041⟩,⟨Z3231,Z7492,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4671 u112 112) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u75 75),(R Z5447 u112 112),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u12 Z2251 12),Z6976,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩,⟨⟨(R u110 Z691 110),(R Z5046 u127 127),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1672 1),(R Z5624 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z7131 u92 92),Z2463,Z2463⟩,⟨Z3786,Z7808,Z3786,Z3786⟩⟩,⟨⟨(R Z940 u3 3),(R Z5155 u84 84),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1846,Z5730,Z1846,Z1846⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7261 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨Z269,Z4494,Z269,Z269⟩,⟨(R u120 Z1212 120),Z5354,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2112 121),(R Z6891 u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3353,(R Z7527 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R Z490 u76 76),(R Z4911 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1412,Z5486,Z1412,Z1412⟩,⟨(R Z2289 u112 112),Z7027,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3642,(R Z7688 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),(R Z5077 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5649 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨Z1023,(R (R (R Z5177 u84 84) u112 112) u127 127),Z1023,Z1023⟩,⟨Z1914,(R Z5754 u112 112),Z1914,Z1914⟩,⟨(R Z2850 u56 56),Z7294,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4334,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5233,Z1077,Z1077⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z7364,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4591,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R Z5390 u112 112),Z1288,Z1288⟩,⟨Z2177,Z6920,Z2177,Z2177⟩,⟨Z3454,(R Z7578 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z603,(R Z4959 u112 112),Z603,Z603⟩,⟨Z1577,Z5532,Z1577,Z1577⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7070,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3696,(R Z7738 u92 92),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z847 65),(R Z5113 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,(R Z5679 u127 127),Z1767,Z1767⟩,⟨(R Z2635 u52 52),(R Z7202 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4075⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4391,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5281,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),Z7455,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4648 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1349,(R Z5414 u127 127),Z1349,Z1349⟩,⟨(R Z2238 u75 75),Z6954,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3530,Z7601,Z3530,Z3530⟩⟩,⟨⟨Z654,Z5013,Z654,Z654⟩,⟨Z1606,Z5593,Z1606,Z1606⟩,⟨Z2415,Z7094,Z2415,Z2415⟩,⟨Z3741,(R Z7763 u92 92),Z3741,Z3741⟩⟩,⟨⟨Z909,(R Z5136 u84 84),Z909,Z909⟩,⟨Z1817,(R Z5707 u127 127),Z1817,Z1817⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7242 u75 75),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5318,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,(R (R Z5849 u112 112) u127 127),Z2057,Z2057⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7498,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4704,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1398,Z5454,Z1398,Z1398⟩,⟨(R u12 Z2255 12),Z6989,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3594,Z7639,Z3594,Z3594⟩⟩,⟨⟨Z705,(R Z5058 u84 84),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5631 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2476 u46 46),(R Z7136 u92 92),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3803,Z7827,Z3803,Z3803⟩⟩,⟨⟨(R Z966 u84 84),(R Z5159 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1858 116),(R Z5734 u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2758,(R Z7266 u75 75),Z2758,Z2758⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z289,Z4515,Z289,Z289⟩,⟨(R u120 Z1224 120),Z5359,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2121 121),Z6895,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,Z7540,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z503 12),(R Z4919 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5490 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7040 u75 75),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3651,(R Z7693 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5081 u84 84) u112 112),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1739,Z5655,Z1739,Z1739⟩,⟨Z2556,Z7167,Z2556,Z2556⟩,Z3859⟩,⟨⟨Z1046,(R (R Z5186 u84 84) u127 127),Z1046,Z1046⟩,⟨Z1922,Z5762,Z1922,Z1922⟩,⟨(R u120 Z2858 120),Z7299,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4283,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z5196,Z1054,Z1054⟩,⟨Z1931,(R Z5770 u112 112),Z1931,Z1931⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7322 u92 92),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u57 Z1242 57),Z5367,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,(R Z6902 u75 75),Z2131,Z2131⟩,⟨Z3382,Z7547,Z3382,Z3382⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),Z4931,(R u12 (R u4 Z554 4) 12),(R u12 (R u4 Z554 4) 12)⟩,⟨Z1490,(R Z5502 u127 127),Z1490,Z1490⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7048 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3665,Z7707,Z3665,Z3665⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5091 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1752,Z5663,Z1752,Z1752⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7182 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4343 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5251 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1968 110),(R Z5800 u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3019 57),(R Z7413 u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4602,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5398 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,Z6926,Z2207,Z2207⟩,⟨Z3500,Z7587,Z3500,Z3500⟩⟩,⟨⟨Z625,Z4980,Z625,Z625⟩,⟨Z1582,Z5557,Z1582,Z1582⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7077,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3713,(R Z7744 u92 92),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z856 65),(R Z5121 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u3 3),(R Z5687 u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2644 116),(R Z7212 u75 75),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4408,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5292 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5831 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3069 u127 127),Z7470,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4656 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1365,Z5431,Z1365,Z1365⟩,⟨Z2243,(R Z6961 u92 92),Z2243,Z2243⟩,⟨Z3550,Z7609,Z3550,Z3550⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5028 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5606,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7112,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3775,Z7778,Z3775,Z3775⟩⟩,⟨⟨(R Z914 u84 84),(R Z5142 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5716 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2706 116),(R (R Z7250 u75 75) u92 92),(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1183,(R Z5339 u127 127),Z1183,Z1183⟩,⟨(R u120 Z2072 120),(R Z5865 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3319,Z7508,Z3319,Z3319⟩⟩,⟨⟨Z483,(R Z4730 u127 127),Z483,Z483⟩,⟨(R u12 Z1404 12),Z5465,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2260 12),(R Z6996 u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3610,Z7662,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R Z5065 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5637 u112 112) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z7147,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3823,Z7847,Z3823,Z3823⟩⟩,⟨⟨(R u4 Z973 4),(R Z5167 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1893,Z5741,Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7275 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4310 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1067,Z5206,Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z5777,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7337,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4560,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),(R Z5375 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6907 u75 75) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,Z7557,Z3388,Z3388⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4945 u112 112),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5515,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2325 110),Z7055,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3675,Z7714,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5101 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1759,(R Z5671 u127 127),Z1759,Z1759⟩,⟨(R u116 Z2602 116),(R (R Z7192 u75 75) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4368 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,Z5258,Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5813 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7430,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4620 u127 127),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5403,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2216,Z6937,Z2216,Z2216⟩,⟨Z3512,(R Z7591 u92 92),Z3512,Z3512⟩⟩,⟨⟨Z646,(R Z4990 u127 127),Z646,Z646⟩,⟨Z1591,(R Z5576 u127 127),Z1591,Z1591⟩,⟨Z2403,Z7083,Z2403,Z2403⟩,⟨Z3719,(R Z7751 u92 92),Z3719,Z3719⟩⟩,⟨⟨Z879,(R Z5127 u84 84),Z879,Z879⟩,⟨Z1803,(R (R Z5692 u112 112) u127 127),Z1803,Z1803⟩,⟨(R u116 Z2649 116),(R Z7221 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4092⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4422,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u7 Z1149 7),(R (R Z5297 u112 112) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5839 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7489,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4667 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5442 u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2247,Z6970,Z2247,Z2247⟩,⟨Z3568,Z7620,Z3568,Z3568⟩⟩,⟨⟨(R u110 Z685 110),(R Z5038 u112 112),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1659,(R Z5616 u127 127),Z1659,Z1659⟩,⟨Z2459,(R Z7128 u92 92),Z2459,Z2459⟩,⟨Z3782,Z7798,Z3782,Z3782⟩⟩,⟨⟨Z922,(R Z5149 u84 84),Z922,Z922⟩,⟨(R u4 Z1836 4),Z5726,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2735,(R (R Z7254 u75 75) u92 92),Z2735,Z2735⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z266,(R Z4486 u112 112),Z266,Z266⟩,⟨(R Z1207 u56 56),(R Z5351 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),Z6887,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3341,(R Z7523 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R Z487 u76 76),(R Z4905 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1409,Z5475,Z1409,Z1409⟩,⟨Z2271,Z7011,Z2271,Z2271⟩,⟨Z3632,Z7675,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z740 71),(R Z5073 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z5642 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z7153,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨(R u4 Z984 4),(R (R Z5173 u84 84) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1905,(R Z5749 u127 127),Z1905,Z1905⟩,⟨Z2842,(R Z7284 u75 75),Z2842,Z2842⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1074,Z5216,Z1074,Z1074⟩,⟨(R u110 Z1952 110),(R Z5788 u127 127),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2955 121),(R Z7356 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4584,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5381 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2169 110),(R Z6914 u75 75),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3445,(R Z7568 u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z569 12),(R Z4951 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1564,(R Z5525 u112 112),Z1564,Z1564⟩,⟨Z2336,Z7060,Z2336,Z2336⟩,⟨Z3690,(R Z7734 u92 92),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z840 65),(R Z5107 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5675,Z1763,Z1763⟩,⟨Z2630,(R Z7197 u75 75),Z2630,Z2630⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4383,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5270 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5819 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7448 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4636,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1341,Z5408,Z1341,Z1341⟩,⟨Z2223,Z6947,Z2223,Z2223⟩,⟨Z3522,(R Z7596 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z651,(R Z5005 u112 112),Z651,Z651⟩,⟨(R Z1603 u127 127),Z5589,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2411,Z7088,Z2411,Z2411⟩,⟨Z3737,(R Z7759 u92 92),Z3737,Z3737⟩⟩,⟨⟨Z899,(R (R Z5131 u84 84) u112 112),Z899,Z899⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨Z2665,(R Z7227 u75 75),Z2665,Z2665⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4464,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5309 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z5845 u112 112),Z2052,Z2052⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7493,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4672 u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,Z5448,Z1395,Z1395⟩,⟨(R u12 Z2252 12),Z6978,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3574,Z7631,Z3574,Z3574⟩⟩,⟨⟨(R u110 Z693 110),(R Z5050 u127 127),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1675 1),(R Z5625 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u64 Z2464 64),(R Z7132 u92 92),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3787,Z7809,Z3787,Z3787⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5156 u84 84) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u116 Z1847 116),(R Z5731 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7262 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨⟨Z270,Z4500,Z270,Z270⟩,⟨(R u120 Z1217 120),(R Z5356 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),Z6892,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7528 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z491,(R Z4913 u84 84),Z491,Z491⟩,⟨(R u12 Z1413 12),(R Z5487 u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2290 u76 76) u112 112),Z7031,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3644,(R Z7689 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z758,(R Z5078 u84 84),Z758,Z758⟩,⟨Z1734,(R Z5652 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z7160,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3841⟩,⟨⟨Z1025,(R Z5181 u84 84),Z1025,Z1025⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨(R u120 Z2852 120),Z7295,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4335,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5234 u127 127),Z1079,Z1079⟩,⟨(R u110 Z1959 110),(R Z5795 u127 127),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2962 121),Z7372,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4592,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1290,Z5391,Z1290,Z1290⟩,⟨(R u110 Z2180 110),(R Z6922 u92 92),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3455,Z7580,Z3455,Z3455⟩⟩,⟨⟨Z605,Z4961,Z605,Z605⟩,⟨Z1578,Z5540,Z1578,Z1578⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7072 u92 92),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3707,(R Z7740 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5114 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,(R Z5680 u112 112),Z1770,Z1770⟩,⟨(R Z2637 u52 52),(R Z7203 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4392,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5284 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4650 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1353,(R Z5417 u127 127),Z1353,Z1353⟩,⟨(R Z2239 u75 75),Z6955,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3531,Z7602,Z3531,Z3531⟩⟩,⟨⟨Z657,(R Z5014 u112 112),Z657,Z657⟩,⟨Z1611,Z5594,Z1611,Z1611⟩,⟨Z2438,(R Z7097 u92 92),Z2438,Z2438⟩,⟨Z3756,(R Z7767 u92 92),Z3756,Z3756⟩⟩,⟨⟨Z910,(R (R Z5137 u84 84) u127 127),Z910,Z910⟩,⟨Z1818,(R Z5710 u112 112),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7244 u75 75),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5320 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2059 120),(R (R Z5852 u112 112) u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7500,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4707 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1399,(R Z5457 u112 112),Z1399,Z1399⟩,⟨Z2256,(R Z6992 u92 92),Z2256,Z2256⟩,⟨Z3595,(R Z7646 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5632 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7137,Z2507,Z2507⟩,⟨Z3805,Z7829,Z3805,Z3805⟩⟩,⟨⟨(R Z967 u84 84),(R Z5163 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1861 116),(R Z5736 u112 112),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2761,(R Z7267 u75 75),Z2761,Z2761⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z290,Z4516,Z290,Z290⟩,⟨(R u120 Z1228 120),Z5361,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2123 121),Z6896,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7541,Z3375,Z3375⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4920 u84 84) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5492 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7043 u75 75) u92 92),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3656,(R Z7694 u92 92),Z3656,Z3656⟩⟩,⟨⟨Z787,(R Z5086 u84 84),Z787,Z787⟩,⟨Z1740,(R Z5656 u112 112),Z1740,Z1740⟩,⟨Z2560,(R Z7173 u75 75),Z2560,Z2560⟩,Z3860⟩,⟨⟨Z1047,(R (R Z5189 u84 84) u127 127),Z1047,Z1047⟩,⟨Z1923,Z5766,Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z7300,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4286 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z5198,Z1056,Z1056⟩,⟨Z1937,(R Z5772 u112 112),Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z7326,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R Z4552 u127 127),Z297,Z297⟩,⟨(R u57 Z1248 57),Z5369,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z6903 u75 75),Z2136,Z2136⟩,⟨Z3384,Z7548,Z3384,Z3384⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4936 u127 127),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5505 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7049 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3671,Z7708,Z3671,Z3671⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z5095 u84 84) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1753,(R Z5665 u112 112),Z1753,Z1753⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7185 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4344 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5254,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),(R (R Z5801 u112 112) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),Z7415,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4614,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5399 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2210,Z6929,Z2210,Z2210⟩,⟨Z3501,(R Z7588 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z628,(R Z4984 u112 112),Z628,Z628⟩,⟨Z1584,Z5561,Z1584,Z1584⟩,⟨(R (R u110 Z2396 110) u112 112),Z7078,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3715,(R Z7745 u92 92),Z3715,Z3715⟩⟩,⟨⟨Z864,(R Z5123 u84 84),Z864,Z864⟩,⟨Z1793,(R Z5688 u112 112),Z1793,Z1793⟩,⟨(R u116 Z2645 116),(R (R Z7217 u75 75) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4087⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4416,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5293 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5834 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7474,Z3071,Z3071⟩⟩,⟨⟨(R Z386 u68 68),(R Z4659 u112 112),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1378,(R Z5436 u112 112),Z1378,Z1378⟩,⟨Z2244,Z6963,Z2244,Z2244⟩,⟨Z3563,Z7613,Z3563,Z3563⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5035 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5607 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7114,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3776,Z7782,Z3776,Z3776⟩⟩,⟨⟨Z915,(R Z5144 u84 84),Z915,Z915⟩,⟨(R u4 Z1827 4),(R Z5718 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7251 u75 75) u92 92),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨Z261,Z4482,Z261,Z261⟩,⟨Z1203,Z5344,Z1203,Z1203⟩,⟨(R u120 Z2075 120),(R Z5868 u127 127),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3321,(R Z7512 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4731 u127 127),Z484,Z484⟩,⟨Z1405,(R Z5466 u112 112),Z1405,Z1405⟩,⟨(R u12 Z2261 12),(R Z6997 u92 92),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3611,Z7667,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5066 u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5638,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),Z7148,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3824,Z7850,Z3824,Z3824⟩⟩,⟨⟨(R u4 Z976 4),(R Z5170 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1894,(R Z5742 u127 127),Z1894,Z1894⟩,⟨(R Z2771 u125 125),(R Z7278 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4311 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R Z5207 u127 127),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5778 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7338,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4564 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6909 u75 75),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3390,Z7561,Z3390,Z3390⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),Z4946,(R u12 (R u4 Z563 4) 12),(R u12 (R u4 Z563 4) 12)⟩,⟨Z1554,Z5519,Z1554,Z1554⟩,⟨(R u110 Z2326 110),Z7056,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3677,Z7723,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z817 1),(R Z5103 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5672,Z1760,Z1760⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7194 u75 75),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4056⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4375,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5261 u112 112),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z5816 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z7445 u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4623 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5404,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2217,Z6938,Z2217,Z2217⟩,⟨Z3517,(R Z7592 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z647,Z4992,Z647,Z647⟩,⟨Z1600,(R Z5583 u127 127),Z1600,Z1600⟩,⟨Z2404,Z7084,Z2404,Z2404⟩,⟨Z3722,(R Z7754 u92 92),Z3722,Z3722⟩⟩,⟨⟨Z882,(R Z5128 u84 84),Z882,Z882⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨Z2651,(R Z7223 u75 75),Z2651,Z2651⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4434,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5841 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3219 64),Z7490,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4668 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5443,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R u12 Z2249 12),(R Z6972 u92 92),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3569,Z7623,Z3569,Z3569⟩⟩,⟨⟨(R u110 Z687 110),(R Z5040 u112 112),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),(R Z5618 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2460 64),(R Z7129 u92 92),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3783,Z7799,Z3783,Z3783⟩⟩,⟨⟨Z926,(R (R Z5150 u84 84) u112 112),Z926,Z926⟩,⟨(R Z1839 u52 52),Z5727,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7256 u75 75) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z4488 u112 112),Z267,Z267⟩,⟨(R Z1208 u56 56),Z5352,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2089 57),Z6889,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7525 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z488 u76 76),(R Z4906 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u12 Z1410 12),(R Z5480 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2276,Z7018,Z2276,Z2276⟩,⟨Z3635,Z7677,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),(R Z5075 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,Z5643,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z7154,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨(R u4 Z987 4),(R (R Z5174 u84 84) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1909,(R Z5752 u127 127),Z1909,Z1909⟩,⟨(R Z2848 u56 56),(R Z7287 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z5220,Z1075,Z1075⟩,⟨Z1954,(R Z5789 u112 112),Z1954,Z1954⟩,⟨(R u121 Z2956 121),(R Z7357 u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4587 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5383 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2173 110),Z6918,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3446,Z7572,Z3446,Z3446⟩⟩,⟨⟨Z599,Z4954,Z599,Z599⟩,⟨Z1566,Z5530,Z1566,Z1566⟩,⟨Z2339,Z7061,Z2339,Z2339⟩,⟨Z3691,(R Z7735 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5108 u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5676,Z1764,Z1764⟩,⟨Z2632,(R Z7198 u75 75),Z2632,Z2632⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5272,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5821 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7449 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4644,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1346,(R Z5411 u127 127),Z1346,Z1346⟩,⟨Z2236,(R Z6949 u92 92),Z2236,Z2236⟩,⟨Z3524,Z7597,Z3524,Z3524⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨(R Z1604 u127 127),Z5590,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2412,Z7090,Z2412,Z2412⟩,⟨Z3738,(R Z7760 u92 92),Z3738,Z3738⟩⟩,⟨⟨Z907,(R Z5132 u84 84),Z907,Z907⟩,⟨Z1815,(R Z5701 u127 127),Z1815,Z1815⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7232 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5312 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),(R (R Z5846 u112 112) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7495,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z440,Z4688,Z440,Z440⟩,⟨Z1396,Z5452,Z1396,Z1396⟩,⟨Z2253,Z6986,Z2253,Z2253⟩,⟨Z3589,(R Z7633 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u110 Z696 110),(R Z5053 u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2471 64),(R Z7133 u92 92),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3789,Z7823,Z3789,Z3789⟩⟩,⟨⟨(R Z943 u3 3),(R Z5157 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u116 Z1850 116),(R Z5732 u112 112),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2745 u61 61),(R Z7264 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4164 u84 84) u112 112)⟩⟩,⟨⟨⟨Z285,Z4508,Z285,Z285⟩,⟨Z1222,Z5357,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7530 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4914 u84 84) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1414 12),(R Z5488 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7037 u75 75),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3645,(R Z7691 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z770 12),(R Z5079 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1735,Z5653,Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z7163,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3854⟩,⟨⟨Z1028,(R (R Z5182 u84 84) u127 127),Z1028,Z1028⟩,⟨Z1920,(R Z5760 u127 127),Z1920,Z1920⟩,⟨(R u120 Z2854 120),(R Z7297 u92 92),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5240 u112 112),Z1082,Z1082⟩,⟨(R u110 Z1961 110),(R Z5796 u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2963 121),Z7398,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5392,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2186 u122 122),Z6923,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩,⟨⟨Z609,(R Z4965 u127 127),Z609,Z609⟩,⟨Z1579,(R Z5541 u127 127),Z1579,Z1579⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7073,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3708,(R Z7741 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z851 65),(R Z5115 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z5683,Z1773,Z1773⟩,⟨(R u116 Z2640 116),(R Z7204 u75 75),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4396 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5285 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5827 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7465,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4651 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R Z2240 u75 75),Z6956,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3534,Z7605,Z3534,Z3534⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨Z1614,Z5596,Z1614,Z1614⟩,⟨Z2440,Z7101,Z2440,Z2440⟩,⟨Z3759,Z7769,Z3759,Z3759⟩⟩,⟨⟨(R Z911 u84 84),(R Z5138 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R u116 Z2700 116),(R Z7245 u75 75),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4475,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2062 120),(R Z5856 u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7502 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨(R u12 Z1400 12),Z5458,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2257 12),(R Z6993 u92 92),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3596,(R Z7648 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R Z5061 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5633 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z7139,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3806,Z7831,Z3806,Z3806⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5164 u84 84) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u68 68),(R (R Z5737 u112 112) u127 127),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7268 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨Z293,Z4523,Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5362 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,Z7542,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z547 12),Z4921,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1484,(R (R Z5493 u112 112) u127 127),Z1484,Z1484⟩,⟨Z2295,(R Z7045 u75 75),Z2295,Z2295⟩,⟨Z3658,(R Z7696 u92 92),Z3658,Z3658⟩⟩,⟨⟨Z798,(R (R Z5087 u84 84) u127 127),Z798,Z798⟩,⟨Z1743,Z5659,Z1743,Z1743⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7174 u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z1049,(R (R Z5192 u84 84) u127 127),Z1049,Z1049⟩,⟨Z1924,(R Z5767 u127 127),Z1924,Z1924⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7301,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4291,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1058,(R Z5201 u112 112),Z1058,Z1058⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5773 u112 112) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7329,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,Z4555,Z298,Z298⟩,⟨(R u121 Z1265 121),Z5371,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6905 u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3385,Z7549,Z3385,Z3385⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4940,(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5508 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7050 u75 75),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3672,Z7709,Z3672,Z3672⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5096 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1755,Z5667,Z1755,Z1755⟩,⟨(R u116 Z2589 116),(R Z7188 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4366 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5256,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1977,(R Z5806 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7417,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4618 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1322,(R Z5401 u112 112),Z1322,Z1322⟩,⟨Z2212,Z6934,Z2212,Z2212⟩,⟨Z3505,(R Z7589 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z631,Z4985,Z631,Z631⟩,⟨Z1585,(R Z5570 u112 112),Z1585,Z1585⟩,⟨Z2401,Z7079,Z2401,Z2401⟩,⟨Z3716,(R Z7749 u92 92),Z3716,Z3716⟩⟩,⟨⟨Z875,(R Z5125 u84 84),Z875,Z875⟩,⟨Z1799,(R Z5689 u112 112),Z1799,Z1799⟩,⟨(R u116 Z2646 116),(R Z7219 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4088⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R Z4419 u127 127),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u7 Z1146 7),(R Z5294 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5837 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7479,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z387,(R Z4660 u112 112),Z387,Z387⟩,⟨(R (R Z1388 u75 75) u92 92),Z5437,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2245,Z6965,Z2245,Z2245⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩,⟨⟨Z679,(R Z5036 u112 112),Z679,Z679⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5610 u112 112),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7118 u92 92),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3778,Z7784,Z3778,Z3778⟩⟩,⟨⟨(R Z916 u84 84),(R Z5146 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u4 Z1831 4),(R Z5724 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7252 u75 75) u92 92),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z263,Z4483,Z263,Z263⟩,⟨(R Z1205 u56 56),(R Z5345 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2078 u112 112),(R Z5871 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨Z485,(R Z4732 u127 127),Z485,Z485⟩,⟨(R u12 Z1406 12),(R Z5472 u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2262 12),(R Z6998 u92 92),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3613,Z7673,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R Z5071 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z5639,Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z7149,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3830⟩,⟨⟨(R u4 Z978 4),(R (R Z5171 u84 84) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1900,Z5745,Z1900,Z1900⟩,⟨Z2825,(R Z7280 u75 75),Z2825,Z2825⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4316,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,Z5210,Z1072,Z1072⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5782 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),Z7347,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4567,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z5377,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u110 Z2163 110),(R Z6911 u75 75),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3425,Z7563,Z3425,Z3425⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4947,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1557,Z5521,Z1557,Z1557⟩,⟨(R u110 Z2330 110),(R Z7058 u92 92),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3679,Z7727,Z3679,Z3679⟩⟩,⟨⟨(R u1 Z823 1),(R Z5104 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z5673 u112 112),Z1761,Z1761⟩,⟨Z2613,(R Z7195 u75 75),Z2613,Z2613⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5817 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R Z7446 u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4624 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5406,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2220,Z6939,Z2220,Z2220⟩,⟨Z3519,(R Z7593 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z649,Z5000,Z649,Z649⟩,⟨(R Z1601 u127 127),(R Z5586 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2406,(R Z7085 u92 92),Z2406,Z2406⟩,⟨Z3733,(R Z7755 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z895,(R Z5129 u84 84),Z895,Z895⟩,⟨Z1808,Z5696,Z1808,Z1808⟩,⟨Z2655,(R Z7224 u75 75),Z2655,Z2655⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4443 u112 112),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u71 Z1161 71),(R Z5302 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R (R Z5842 u112 112) u127 127),Z2030,Z2030⟩,⟨(R u64 Z3221 64),(R Z7491 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4670 u112 112) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5445,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2250,Z6974,Z2250,Z2250⟩,⟨Z3570,Z7624,Z3570,Z3570⟩⟩,⟨⟨Z689,(R (R Z5041 u112 112) u127 127),Z689,Z689⟩,⟨(R u1 Z1666 1),Z5621,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u64 Z2462 64),(R Z7130 u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3784,Z7800,Z3784,Z3784⟩⟩,⟨⟨(R Z938 u3 3),(R Z5151 u84 84),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1845,Z5728,Z1845,Z1845⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7259 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z268,Z4492,Z268,Z268⟩,⟨Z1210,Z5353,Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z6890,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7526 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z489 u76 76),(R Z4909 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u12 Z1411 12),(R Z5481 u112 112),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2282,Z7024,Z2282,Z2282⟩,⟨Z3641,Z7682,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),(R Z5076 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5648,Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z7155,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3839⟩,⟨⟨(R Z992 u52 52),(R (R Z5176 u84 84) u112 112),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1911,Z5753,Z1911,Z1911⟩,⟨(R Z2849 u56 56),Z7293,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5221 u127 127),Z1076,Z1076⟩,⟨(R u110 Z1955 110),Z5790,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2957 121),(R Z7359 u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4590,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5389 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2175 110),Z6919,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3447,Z7575,Z3447,Z3447⟩⟩,⟨⟨Z602,Z4955,Z602,Z602⟩,⟨Z1574,(R Z5531 u127 127),Z1574,Z1574⟩,⟨(R Z2347 u125 125),Z7062,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3694,(R Z7737 u92 92),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z845 65),(R Z5110 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R Z2634 u52 52),(R Z7199 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5276 u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R (R Z5822 u112 112) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z7450 u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4646 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1347,Z5413,Z1347,Z1347⟩,⟨(R Z2237 u75 75),Z6951,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3528,Z7599,Z3528,Z3528⟩⟩,⟨⟨Z653,(R Z5011 u127 127),Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5591 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2413,Z7092,Z2413,Z2413⟩,⟨Z3739,(R Z7762 u92 92),Z3739,Z3739⟩⟩,⟨⟨Z908,(R Z5134 u84 84),Z908,Z908⟩,⟨Z1816,(R Z5704 u127 127),Z1816,Z1816⟩,⟨(R u116 Z2694 116),(R Z7235 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),(R Z5848 u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7497,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4691 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u12 Z1397 12),(R Z5453 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2254,Z6988,Z2254,Z2254⟩,⟨Z3591,Z7637,Z3591,Z3591⟩⟩,⟨⟨(R Z699 u94 94),(R Z5056 u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5628,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2474 64),(R Z7134 u92 92),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3801,Z7824,Z3801,Z3801⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5158 u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5733 u112 112),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2757,(R Z7265 u75 75),Z2757,Z2757⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z4510 u127 127),Z287,Z287⟩,⟨(R u120 Z1223 120),Z5358,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z500 12),(R Z4915 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,(R Z5489 u112 112),Z1461,Z1461⟩,⟨(R Z2292 u76 76),(R Z7038 u75 75),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3649,(R Z7692 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z771 12),(R Z5080 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1737,Z5654,Z1737,Z1737⟩,⟨(R u121 Z2551 121),Z7164,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3858⟩,⟨⟨Z1032,(R Z5185 u84 84),Z1032,Z1032⟩,⟨Z1921,(R Z5761 u112 112),Z1921,Z1921⟩,⟨(R u120 Z2855 120),Z7298,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5246 u127 127),Z1088,Z1088⟩,⟨Z1963,(R Z5797 u112 112),Z1963,Z1963⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7401 u92 92),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4595 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5396 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2189,Z6924,Z2189,Z2189⟩,⟨Z3458,Z7584,Z3458,Z3458⟩⟩,⟨⟨Z620,Z4977,Z620,Z620⟩,⟨Z1580,(R Z5544 u112 112),Z1580,Z1580⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7074,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3710,(R Z7742 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z853 65),(R Z5119 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1777,Z5685,Z1777,Z1777⟩,⟨(R u116 Z2642 116),(R (R Z7205 u75 75) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z5828,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7467,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4652 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1363,Z5425,Z1363,Z1363⟩,⟨(R Z2241 u75 75),Z6958,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3545,Z7607,Z3545,Z3545⟩⟩,⟨⟨(R Z674 u46 46),Z5019,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1640,(R Z5597 u127 127),Z1640,Z1640⟩,⟨(R (R Z2448 u112 112) u127 127),Z7103,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3760,Z7771,Z3760,Z3760⟩⟩,⟨⟨(R Z912 u84 84),(R Z5140 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1820,Z5713,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7248 u75 75) u92 92),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4476,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5326 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2068 120),(R Z5859 u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3317,Z7503,Z3317,Z3317⟩⟩,⟨⟨Z472,(R Z4719 u127 127),Z472,Z472⟩,⟨(R u12 Z1402 12),Z5462,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2258 12),(R Z6994 u92 92),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3608,(R Z7649 u92 92),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z720 7),(R Z5062 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5634 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z7145,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3808,Z7837,Z3808,Z3808⟩⟩,⟨⟨Z969,(R (R Z5165 u84 84) u112 112),Z969,Z969⟩,⟨Z1871,Z5738,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7273 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z4528 u112 112),Z294,Z294⟩,⟨Z1235,Z5363,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7543,Z3378,Z3378⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4922,(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1485,Z5497,Z1485,Z1485⟩,⟨Z2308,(R Z7046 u75 75),Z2308,Z2308⟩,⟨Z3661,Z7699,Z3661,Z3661⟩⟩,⟨⟨(R Z805 u76 76),(R Z5089 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1746,Z5661,Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7176 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z1051,Z5193,Z1051,Z1051⟩,⟨Z1925,(R Z5768 u112 112),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7307,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4275⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26488 ok26488)
