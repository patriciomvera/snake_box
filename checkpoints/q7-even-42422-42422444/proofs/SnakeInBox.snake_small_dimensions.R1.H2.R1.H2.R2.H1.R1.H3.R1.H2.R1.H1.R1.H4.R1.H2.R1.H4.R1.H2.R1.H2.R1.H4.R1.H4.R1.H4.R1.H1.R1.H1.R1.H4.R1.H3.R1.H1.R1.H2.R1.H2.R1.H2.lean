import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 1035926878798266420) (lf 10805829785) (lf 10805829785)) (node (lf 15235326147) (lf 1103489671583268896) (lf 15235326147) (lf 15235326147)) (lf 16577847527)) (node (node (lf 9887797121270128132100) (lf 10200743943) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11208532105) (lf 8486529196882861523002) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 1103509465611436106) (lf 114912724082829) (lf 114912724082829)) (lf 1974385)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 8412679184486756958292) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 7010438369321756573716) (lf 14430134419) (lf 14430134419)) (lf 1117028512710705334)) (node (node (lf 88520954929289) (lf 8265096202707324796972) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957927) (lf 1103464381204840456) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038111) (lf 101166881636400) (lf 14967038111) (lf 14967038111)) (lf 3375385))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 918834386655871030) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1103512761596231716) (lf 117111747289283) (lf 117111747289283)) (lf 136905372803303)) (node (node (lf 647199) (lf 14362001415) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 125358553464916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449862223) (lf 5903633718300100444168) (lf 7449862223) (lf 7449862223)) (lf 132507057660081)) (node (node (lf 117110136316053) (lf 8412670144302153367576) (lf 117110136316053) (lf 117110136316053)) (node (lf 1369121227842879504) (lf 8855473099850629562452) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 8560009908611962896406) (lf 1761367) (lf 1761367)) (lf 17181868268)) (node (node (lf 1270046982567772170) (lf 100067638165556) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653869361651826838) (lf 1103463281961631756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709957996704) (lf 8781587032269226901566) (lf 123709957996704) (lf 123709957996704)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3391851) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 8855464076158700388406) (lf 99517413499043) (lf 99517413499043)) (node (lf 1892559) (lf 134701583630378) (lf 1892559) (lf 1892559)) (lf 61030076801067)) (node (node (lf 3288473609) (lf 1026943867054456839) (lf 3288473609) (lf 3288473609)) (node (lf 102816082649251) (lf 131956428636256) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843418129) (lf 101164197281800) (lf 62127843418129) (lf 62127843418129)) (lf 2023669)) (node (node (lf 84023517546408279781031942) (lf 1008889887871205400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 1035945569153761366) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 101165405241370) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 10738679948) (lf 117659824472116) (lf 10738679948) (lf 10738679948)) (node (lf 11584834533905444192282) (lf 134702523645972) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15504007363) (lf 3260721))) (node (node (node (lf 1188963496839159814) (lf 3375481) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 56628540203047) (lf 136351925076026) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 16443179096) (lf 1663051) (lf 1663051)) (lf 62129856929839)) (node (node (lf 1204243) (lf 8264952076524132401176) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 16107159664) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 7453151215494289850380) (lf 16175079633) (lf 16175079633)) (lf 8523817079)) (node (node (lf 13745439023113) (lf 9150404810258172526636) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 1080989262411546724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14899888282) (lf 855785095410728998) (lf 14899888282) (lf 14899888282)) (lf 3211535)) (node (node (lf 12819112095) (lf 954862085505450036) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672815) (lf 1103489670912180246) (lf 69823216672815) (lf 69823216672815)) (lf 9003074085041038983332) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 102266795671606) (lf 15100813465) (lf 15100813465)) (node (lf 14161633475) (lf 1103509462792863776) (lf 14161633475) (lf 14161633475)) (lf 1908841)) (node (node (lf 11610988677) (lf 954857684640038923) (lf 11610988677) (lf 11610988677)) (node (lf 15637815463) (lf 102263037968442) (lf 15637815463) (lf 15637815463)) (node (lf 114912724033677) (lf 1103512764549021776) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 9150548947436481200212) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 8560009907512451268628) (lf 48933972369477) (lf 48933972369477)) (lf 206716307161176)) (node (node (lf 101715631349909) (lf 9150548925446248644652) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505339063) (lf 1103473177297993736) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690018337) (lf 999895880608448560) (lf 53332690018337) (lf 53332690018337)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 8486457137089800208438) (lf 12013887651) (lf 12013887651)) (node (lf 13758931077) (lf 1103486373450989606) (lf 13758931077) (lf 13758931077)) (lf 16712016103)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (node (lf 1044936280432230536) (lf 136353669906516) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16040730831) (lf 675614716802023432) (lf 16040730831) (lf 16040730831)) (lf 9445818464107210014928)) (node (node (lf 117110136283269) (lf 9150539907251877609496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369155862660497424) (lf 1117009263874359380) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151126) (lf 828753600967917590) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720444884563509310)) (node (node (lf 12550627475) (lf 8855256909476329340980) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297269) (lf 1103478675124649996) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 999906875724726340) (lf 1859683) (lf 1859683)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 100064014712886) (lf 11611185285) (lf 11611185285)) (node (lf 126458200178882) (lf 134702523875376) (lf 126458200178882) (lf 126458200178882)) (lf 1630363545428901930)) (node (node (lf 5436219409) (lf 131948912394251) (lf 5436219409) (lf 5436219409)) (node (lf 102266125508770) (lf 15301689444) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078771728) (lf 1044909887320686600) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2023651)) (node (node (lf 118208171548823) (lf 1026904286380720152) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 1117010363385987158) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 101165807894560) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 2214846491) (lf 12080463924) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 1103496267847827476) (lf 102816351084699) (lf 102816351084699)) (lf 57731139018789) (lf 3391797))) (node (node (node (lf 10268844169) (lf 3473785) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 8265096210403906191418) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893214411) (lf 1103489673596534846) (lf 13893214411) (lf 13893214411)) (lf 61030076833839)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 8486529206778466173004) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8559955859918876213260) (lf 1728595) (lf 1728595)) (lf 8523800679)) (node (node (lf 48929945346057) (lf 8855274919476792344620) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319140) (lf 1117018060370149476) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690001999) (lf 101166210547750) (lf 53332690001999) (lf 53332690001999)) (lf 3326223)) (node (node (lf 14966579355) (lf 9150548929844295155764) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 1103509462121775126) (lf 105015911309471) (lf 105015911309471)) (lf 61029942616103) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 1103478676735262756) (lf 55531042021381) (lf 55531042021381)) (lf 66528037642341)) (node (node (lf 918828891648401540) (lf 12080021515) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879620745) (lf 125358016593996) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 1103509466953613406) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132507192107241)) (node (node (lf 10268876947) (lf 10201579544) (lf 10268876947) (lf 10268876947)) (node (lf 16040468655) (lf 8855446078252865290324) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 855765298966937620) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1153058410315284712)) (node (node (lf 720660063086346376) (lf 1035922479409578028) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 1103486371437723656) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457315872) (lf 107764488273988) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8412679167994082541622) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 134701315194918) (lf 125908377247941) (lf 125908377247941)) (lf 16175145189)) (node (node (lf 1695919) (lf 868363) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 126458199326806) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827023) (lf 828750301493461000) (lf 1827023) (lf 1827023)) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 8486466127796380549144) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686383) (lf 1117009264277127252) (lf 16174686383) (lf 16174686383)) (node (lf 122609976631447) (lf 882806692101259286) (lf 122609976631447) (lf 122609976631447)) (lf 17248952545)) (node (node (lf 12550660251) (lf 7822257255745224917044) (lf 12550660251) (lf 12550660251)) (node (lf 12416622745) (lf 134699570364428) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 1044949469739286608) (lf 7181492323) (lf 7181492323)) (lf 3162411))) (node (node (node (lf 73735) (lf 3441009) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 112162668904506) (lf 15369281669) (lf 15369281669)) (node (lf 1908945) (lf 1103496269726875696) (lf 1908945) (lf 1908945)) (lf 16175177901)) (node (node (lf 14026940557) (lf 7895981166252251250712) (lf 14026940557) (lf 14026940557)) (node (lf 3288703019) (lf 15435907174) (lf 3288703019) (lf 3288703019)) (node (lf 132505178595533) (lf 5903624713299868942348) (lf 132505178595533) (lf 132505178595533)) (lf 1859763)) (node (node (lf 118209782210711) (lf 1080947480969691160) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 8855464099248444571744) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565912) (lf 828753601907441700) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326217)) (node (node (lf 2080595991) (lf 8412634130898297126964) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 1103512760522489876) (lf 102816283967642) (lf 102816283967642)) (lf 1603336999258325028) (lf 3522871))) (node (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 9150539925943575281722) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1103509464806129726) (lf 1679437) (lf 1679437)) (lf 132507192058063)) (node (node (lf 10403111059) (lf 8412535036313332006936) (lf 10403111059) (lf 10403111059)) (node (lf 1062944631225090188) (lf 8855473095452583051340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151171) (lf 828753600296828940) (lf 5839151171) (lf 5839151171)) (lf 7986798647)) (node (node (lf 48930482233353) (lf 123156845821996) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 9150666050922397696102) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 855775194571587622) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277077)) (node (node (lf 8191210140627843104918) (lf 9150593965840568942644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844126878) (lf 1103489671180615706) (lf 105015844126878) (lf 105015844126878)) (lf 131407277777123) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 12214681654) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565911115702276) (lf 1103496268921569316) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1621361844068098148)) (node (node (lf 253963) (lf 13690830855) (lf 253963) (lf 253963)) (node (lf 12416589961) (lf 136353133035596) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 5903624711100845686792) (lf 6376005711) (lf 6376005711)) (lf 141303419363537)) (node (node (lf 117110136283283) (lf 9150503878454858579992) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 8855464092651374805076) (lf 12819226791) (lf 12819226791)) (node (lf 134154714497220) (lf 6051252714582900473878) (lf 134154714497220) (lf 134154714497220)) (lf 1153058410180968632)) (node (node (lf 828750302635262088) (lf 1080958476085968940) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 134699301928968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 8781532989073698357310) (lf 123710025113761) (lf 123710025113761)) (lf 3244321))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 8412724203990356328502) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695939) (lf 1103478677137915946) (lf 1695939) (lf 1695939)) (lf 16712081641)) (node (node (lf 2214731789) (lf 1032203) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 14362329174) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 8781370829800298774536) (lf 53331750412365) (lf 53331750412365)) (lf 811091)) (node (node (lf 84022336846697872777953286) (lf 8412724187497681911832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 9150593984532266614870) (lf 16174686353) (lf 16174686353)) (node (lf 16577650839) (lf 999881586957287446) (lf 16577650839) (lf 16577650839)) (lf 3318163)) (node (node (lf 10403094669) (lf 8855274923874838855732) (lf 10403094669) (lf 10403094669)) (node (lf 1116994424628740248) (lf 1103472078591655956) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 7181459491) (lf 3309867))) (node (node (node (lf 9739988966106397196292) (lf 3391859) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 125356808634426) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027366537) (lf 1103512762401538096) (lf 14027366537) (lf 14027366537)) (lf 1080994217999302828)) (node (node (lf 11879587985) (lf 774702707247513624) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 16107044970) (lf 3020251149) (lf 3020251149)) (node (lf 16174948557) (lf 6493920523659648335884) (lf 16174948557) (lf 16174948557)) (lf 2007269)) (node (node (lf 963870386419859607) (lf 98967589650476) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1482805) (lf 1117015861346893920) (lf 1482805) (lf 1482805)) (node (lf 14967005339) (lf 1044925280483475492) (lf 14967005339) (lf 14967005339)) (lf 3260685)) (node (node (lf 6375596055) (lf 8412670159695316156468) (lf 6375596055) (lf 6375596055)) (node (lf 434221) (lf 1103475377260806166) (lf 434221) (lf 434221)) (lf 9003074085041039229124) (lf 3547567))) (node (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875364007) (lf 8412724206189379584058) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1103503967650562116) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317645164718)) (node (node (lf 14161240211) (lf 8412553050711841521688) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 112158642618444) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8781505939988143390732) (lf 14295916739) (lf 14295916739)) (lf 16712130743)) (node (node (lf 10330573015638421438472) (lf 131952938975276) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578662) (lf 136347898544234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321375) (lf 8560145027595900534826) (lf 15101321375) (lf 15101321375)) (lf 3227927)) (node (node (lf 1297054836638023696) (lf 1026919679543509044) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11880144581317376901187) (lf 1103475377931894816) (lf 11880144581317376901187) (lf 11880144581317376901187)) (lf 16577798375) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 9150666023434607001652) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 1103496268653133856) (lf 1663171) (lf 1663171)) (lf 16040911015)) (node (node (lf 11611021453) (lf 10200743947) (lf 11611021453) (lf 11611021453)) (node (lf 15637733541) (lf 1026922976736215098) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871749) (lf 134704133767248) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913489)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 8486466160781729382484) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 675621313871790100) (lf 1728707) (lf 1728707)) (lf 2039929)) (node (node (lf 101715631349911) (lf 9150539918246993887276) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 1103466580228128776) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008928926440472734) (lf 855780692129726512) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408153))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 7896161326730020814902) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1103475378334548006) (lf 125908377182403) (lf 125908377182403)) (lf 16175145191)) (node (node (lf 647215) (lf 14362001419) (lf 647215) (lf 647215)) (node (lf 1044936280432230564) (lf 126458065109076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (lf 141303419314385)) (node (node (lf 12147925125) (lf 8486457120597125791768) (lf 12147925125) (lf 12147925125)) (node (lf 1369155862660497452) (lf 9150621005030519259220) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 52232775721043) (lf 8781370837496880168982) (lf 52232775721043) (lf 52232775721043)) (lf 69826438225983)) (node (node (lf 10404224882845061103626) (lf 7822239241346715402292) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653868811560468630) (lf 1103472078054785036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668512) (lf 1044939574134636606) (lf 140752589668512) (lf 140752589668512)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3441003) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 9150611981338590085174) (lf 125905692565667) (lf 125905692565667)) (node (lf 1892567) (lf 1103503965905731626) (lf 1892567) (lf 1892567)) (lf 61030076604459)) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 837765199746654370) (lf 136354475212896) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192721) (lf 855758701897170952) (lf 62128917192721) (lf 62128917192721)) (lf 2007267)) (node (node (lf 100615582834835) (lf 8486529178191163850776) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 8855473100950141190230) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 738678305724858400) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 10335977612) (lf 123157382692916) (lf 10335977612) (lf 10335977612)) (node (lf 105015911276715) (lf 1103486372243030036) (lf 105015911276715) (lf 105015911276715)) (lf 15504007331) (lf 3309873))) (node (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 12483280954) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 134705074077790) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826572574823)) (node (node (lf 1543675923) (lf 8412526029114077249560) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 16644030584) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 7674512144379207122956) (lf 15101206673) (lf 15101206673)) (lf 8121147495)) (node (node (lf 48929945346069) (lf 102266124582956) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740197) (lf 125352782151780) (lf 101716973740197) (lf 101716973740197)) (node (lf 14899822746) (lf 882806693175001126) (lf 14899822746) (lf 14899822746)) (lf 3244303)) (node (node (lf 14966595743) (lf 8265105214304626065460) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672799) (lf 1103496267982045206) (lf 69823216672799) (lf 69823216672799)) (lf 1892455) (lf 3260741)))) (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 837769593363054646) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 1103512761327796256) (lf 15235375299) (lf 15235375299)) (lf 62129454243941)) (node (node (lf 13758472325) (lf 1026915279751708683) (lf 13758472325) (lf 13758472325)) (node (lf 12416508041) (lf 116561923440716) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323533) (lf 134705073340504) (lf 130306155323533) (lf 130306155323533)) (lf 1657386792662138960)) (node (node (lf 46732801122309) (lf 10201415704) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 963886876946251860) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 828753600833699860) (lf 48933972369429) (lf 48933972369429)) (lf 206716307046488)) (node (node (lf 101715094446217) (lf 9150593961442522431532) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1103475376321282056) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 1044931877553242160) (lf 53332689952801) (lf 53332689952801)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 954863183674900534) (lf 15235113123) (lf 15235113123)) (node (lf 15369674949) (lf 1103489671985922086) (lf 15369674949) (lf 15369674949)) (lf 1908967)) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 1044936280432214152) (lf 14228111444) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1695947) (lf 8559964864919107715080) (lf 1695947) (lf 1695947)) (lf 9445818464107210014896)) (node (node (lf 7822230218758660702340) (lf 954846692342661144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369155862660481040) (lf 116556689129556) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12618104419557713788950) (lf 828759098526138390) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1720444884026638398)) (node (node (lf 1269907) (lf 9150404814656219037748) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 134702523580428) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 1044942872669519940) (lf 6913040483) (lf 6913040483)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 9150666024534118629430) (lf 15369347237) (lf 15369347237)) (node (lf 1712325) (lf 1103486374122078256) (lf 1712325) (lf 1712325)) (lf 1630361895557480490)) (node (node (lf 9731940489) (lf 1117024657037197319) (lf 9731940489) (lf 9731940489)) (node (lf 102266259726498) (lf 131956697071716) (lf 102266259726498) (lf 102266259726498)) (node (lf 12396716473473078755344) (lf 1071931485487562760) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2023635)) (node (node (lf 118209782161559) (lf 8855473066865280729112) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 9150666042126304673878) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 855771896036704288) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 2214846487) (lf 131953475846196) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 134700107235348) (lf 104466155454634) (lf 104466155454634)) (lf 1603338648727339076) (lf 3359031))) (node (node (node (lf 1187977) (lf 3506553) (lf 1187977) (lf 1187977)) (node (lf 88859811120685952352403462) (lf 8412670162993851039802) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 1103496270666399806) (lf 13758980291) (lf 13758980291)) (lf 110621361578709332567834670)) (node (node (lf 10403094675) (lf 7822239225953552613400) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 8855464088253328293964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (lf 8523800663)) (node (node (lf 18143619751945) (lf 112161729380396) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296319124) (lf 1080990361923174502) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825498701911) (lf 999900283486847014) (lf 69825498701911) (lf 69825498701911)) (lf 3178773)) (node (node (lf 12819095703) (lf 963869284760207412) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 1103512760656707606) (lf 860289795624386718) (lf 860289795624386718)) (lf 13208400242012188368994) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3293529) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 11953868503918561476612) (lf 134702523777060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1621357445551800420)) (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (node (lf 15637815461) (lf 126457528238156) (lf 15637815461) (lf 15637815461)) (node (lf 1062963875027648652) (lf 1103512766159634536) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507192107217)) (node (node (lf 99516071190675) (lf 8412634115505134338072) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 8781505944386189901844) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 9445854497302812360888)) (node (node (lf 828750302635278484) (lf 8855473077860397006892) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015642841239) (lf 1103489669972656136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457250336) (lf 114361558040656) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 8486466144289054965814) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1103503965637296166) (lf 125907840311429) (lf 125907840311429)) (lf 16712016101)) (node (node (lf 113261375897744) (lf 16107044875) (lf 113261375897744) (lf 113261375897744)) (node (lf 90067113590792198824411146) (lf 14362165334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 7010483398720960593928) (lf 1958095) (lf 1958095)) (lf 9445818463007429755056)) (node (node (lf 30238650327059) (lf 8855401009271242670104) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686289) (lf 8412724221582542372950) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 101165136805910) (lf 14430134423) (lf 14430134423)) (lf 141303889133792)) (node (node (lf 12550627475) (lf 8264979113515059462196) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 1103509461450686476) (lf 16711622837) (lf 16711622837)) (node (lf 6913024067) (lf 1071971067906162768) (lf 6913024067) (lf 6913024067)) (lf 3195179))) (node (node (node (lf 188423) (lf 3457393) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 116560715481146) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712265) (lf 134701986283568) (lf 1712265) (lf 1712265)) (lf 15906676941)) (node (node (lf 10805715081) (lf 8264916047727113371672) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 131956831289446) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 6051198665889813790732) (lf 15101206735) (lf 15101206735)) (lf 1728691)) (node (node (lf 819742003801809042) (lf 9150666008041444212760) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12550824099) (lf 9150612004428334268512) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495457816) (lf 855785095276511268) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3178765)) (node (node (lf 4228112411) (lf 8486421107193269551156) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 1103469879702585366) (lf 855786745484361882) (lf 855786745484361882)) (lf 1603338648727093284) (lf 3391803))) (node (node (node (lf 352267) (lf 3416479) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 954865384040333370) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921925) (lf 1103512763341062206) (lf 44535388921925) (lf 44535388921925)) (lf 132507192058031)) (node (node (lf 12013723795) (lf 9150404799263056248856) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693858444) (lf 9150621000632472748108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151123) (lf 855785093665898508) (lf 5839151123) (lf 5839151123)) (lf 7986667575)) (node (node (lf 10330320810210796666888) (lf 125355869110316) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 30239992635415) (lf 1080990362862747750) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913288357382309134366) (lf 1044926379995103270) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3326229)) (node (node (lf 1318945) (lf 8486529193584326639668) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 1103509462390210586) (lf 105015575691422) (lf 105015575691422)) (lf 15638257891) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 131953610063926) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 134701180977188) (lf 13758931139) (lf 13758931139)) (lf 132506789404901)) (node (node (lf 385035) (lf 13690830859) (lf 385035) (lf 385035)) (node (lf 15637881009) (lf 13691240524) (lf 15637881009) (lf 15637881009)) (node (lf 7449747535) (lf 7010429355525432049672) (lf 7449747535) (lf 7449747535)) (lf 141303419363505)) (node (node (lf 10268876933) (lf 918817895323631640) (lf 10268876933) (lf 10268876933)) (node (lf 16040452263) (lf 9150611997831264501844) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497172) (lf 828750302432985110) (lf 134154714497172) (lf 134154714497172)) (lf 2105589)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1103503963624030216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 909831584239665214) (lf 141302345490593) (lf 141302345490593)) (lf 3277089))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 9150593966940080570422) (lf 11611185315) (lf 11611185315)) (node (lf 1761475) (lf 134702523826218) (lf 1761475) (lf 1761475)) (lf 16712081641)) (node (node (lf 3288473613) (lf 1026937269984591879) (lf 3288473613) (lf 3288473613)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (node (lf 62128917192783) (lf 738665111585325064) (lf 62128917192783) (lf 62128917192783)) (lf 811059)) (node (node (lf 84023517438318590189256710) (lf 8486511163792654336024) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 8486529212276024311894) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568553951382) (lf 1044917583902081046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326211)) (node (node (lf 10805747853) (lf 9150422829054728552500) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 1103473178103300116) (lf 1531963) (lf 1531963)) (lf 15504023779) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3424627) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 126456320278586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637979273) (lf 134702926594110) (lf 15637979273) (lf 15637979273)) (lf 1957999)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (node (lf 3288703013) (lf 16643981418) (lf 3288703013) (lf 3288703013)) (node (lf 14027432081) (lf 828743704692031500) (lf 14027432081) (lf 14027432081)) (lf 2007253)) (node (node (lf 963870386419851410) (lf 8486313016404165951532) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3557187621) (lf 1035953265735155812) (lf 3557187621) (lf 3557187621)) (node (lf 14966939803) (lf 828755801064947750) (lf 14966939803) (lf 14966939803)) (lf 3293453)) (node (node (lf 6375858207) (lf 8486457135990288580660) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 1103478675795738646) (lf 1564735) (lf 1564735)) (lf 9003074085041039229092) (lf 3490115))) (node (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1035927981531652258) (lf 8486511182484352008250) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1495239061920104460) (lf 1103509465208782916) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131957436039342)) (node (node (lf 7748434236364146507923) (lf 8486340027006813945880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 9150666036628746534988) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1044912086343942156) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 88520954929301) (lf 136350985551916) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578646) (lf 1117024657439916144) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162959) (lf 8781505956480817807402) (lf 123710025162959) (lf 123710025162959)) (lf 3277079)) (node (node (lf 10625756950164884619280) (lf 1035926877456089140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1614019) (lf 1103478676466827296) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 1080962875072053300) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728707) (lf 134700912541728) (lf 1728707) (lf 1728707)) (lf 16577781927)) (node (node (lf 13758505101) (lf 11543085063) (lf 13758505101) (lf 13758505101)) (node (lf 12416589991) (lf 9150611983537613340730) (lf 12416589991) (lf 12416589991)) (node (lf 112713566560397) (lf 1103503968455868496) (lf 112713566560397) (lf 112713566560397)) (lf 62129856913457)) (node (node (lf 29138736029701) (lf 123155503644696) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243495) (lf 963886875604074580) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 8559964871516177481748) (lf 1728659) (lf 1728659)) (lf 1693419988264484952)) (node (node (lf 101715094462601) (lf 954857687458938924) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091751) (lf 1103469878763061256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 8781505959779352690736) (lf 1843297) (lf 1843297)) (lf 3424537))) (node (node (node (lf 106663500726404) (lf 3514795) (lf 106663500726404) (lf 106663500726404)) (node (lf 12013854883) (lf 8265096208204882935862) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 1103478676869480486) (lf 14295867589) (lf 14295867589)) (lf 16175145191)) (node (node (lf 81605370723245044590002182) (lf 15033171975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044931881714614408) (lf 14227947604) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712335) (lf 828744803935240200) (lf 1712335) (lf 1712335)) (lf 141303419314353)) (node (node (lf 14295408773) (lf 954846691000483864) (lf 14295408773) (lf 14295408773)) (node (lf 11216124826914795126800) (lf 1035944470984310868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 828752501456273430) (lf 52232775720983) (lf 52232775720983)) (lf 1720444884563640414)) (node (node (lf 12550660251) (lf 7896026217641687826484) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 1103473177566429196) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 1071961172301512766) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 8855473083357955145782) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909059) (lf 1103509463463952426) (lf 15503909059) (lf 15503909059)) (lf 1630363545429098570)) (node (node (lf 3288604689) (lf 1080989262411497483) (lf 3288604689) (lf 3288604689)) (node (lf 95669055742114) (lf 15033417824) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502292496) (lf 8781505937789120135176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007251)) (node (node (lf 118207768879251) (lf 8855464059666025971736) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282405043) (lf 9150621006130030886998) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348761) (lf 828753601639006240) (lf 53332287348761) (lf 53332287348761)) (lf 3383707)) (node (node (lf 10738630796) (lf 125356405981236) (lf 10738630796) (lf 10738630796)) (node (lf 105015911276699) (lf 1103489670777962516) (lf 105015911276699) (lf 105015911276699)) (lf 1035953273856082082) (lf 3326257))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 8265060181606887161914) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 134705745166440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826438324327)) (node (node (lf 1812111379) (lf 8486313005409049673752) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125901) (lf 9150539935839179931724) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948497) (lf 666609716570521612) (lf 16174948497) (lf 16174948497)) (lf 8121147479)) (node (node (lf 18143619768329) (lf 8264979109117012951084) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 9150666049822886068324) (lf 99517816152213) (lf 99517816152213)) (node (lf 14094516378) (lf 909828290939273254) (lf 14094516378) (lf 14094516378)) (lf 3260687)) (node (node (lf 10671579287) (lf 8412679166894570913844) (lf 10671579287) (lf 10671579287)) (node (lf 11732412989545260630046) (lf 134700241453078) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029942616163) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 123705863905425) (lf 112162400469046) (lf 123705863905425) (lf 123705863905425)) (node (lf 1613893) (lf 1103473179177041956) (lf 1613893) (lf 1613893)) (lf 66527500755045)) (node (node (lf 112711552835717) (lf 94565113888779) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637880999) (lf 117661435084876) (lf 15637880999) (lf 15637880999)) (node (lf 1062963875027697860) (lf 134705744511064) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1657386792662138928)) (node (node (lf 10182836929063844724740) (lf 131951596797976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702695) (lf 8412724220483030745172) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 855785094202769428) (lf 48933972254741) (lf 48933972254741)) (lf 141303956299961)) (node (node (lf 101715631349897) (lf 8486529189186280128556) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802102669479) (lf 1103478674856214536) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 1071953475720118320) (lf 53332287299617) (lf 53332287299617)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8855392018564662329398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295801989) (lf 1103492970520854566) (lf 14295801989) (lf 14295801989)) (lf 136905372803301)) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 8781325793804024987656) (lf 14966972619) (lf 14966972619)) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 9150666041026793046100) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822102) (lf 792716003695263766) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 17249018097)) (node (node (lf 1532059) (lf 819754096684089396) (lf 1532059) (lf 1532059)) (node (lf 16711622839) (lf 1103486371706159116) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 1071964470836396100) (lf 7181475939) (lf 7181475939)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 1080963974583681078) (lf 12148056197) (lf 12148056197)) (node (lf 1908933) (lf 1103489672657010736) (lf 1908933) (lf 1908933)) (lf 16175177957)) (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 5534689831825006821388) (lf 14027448525) (lf 14027448525)) (lf 2023603)) (node (node (lf 118208171532435) (lf 9150620972045170425880) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550856883) (lf 1080981566769725526) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 1044923081460219936) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 4228128799) (lf 136351522422836) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 1103503964429336596) (lf 104466155454618) (lf 104466155454618)) (lf 1603338648727339044) (lf 3408183))) (node (node (node (lf 1253513) (lf 3539321) (lf 1253513) (lf 1253513)) (node (lf 11745419427) (lf 8486457139288823463994) (lf 11745419427) (lf 11745419427)) (node (lf 13893198019) (lf 134702925807678) (lf 13893198019) (lf 13893198019)) (lf 110620845065368920025317422)) (node (node (lf 12013707411) (lf 7896026202248525037592) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907620) (lf 9150611993433217990732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5704933443) (lf 6272586616372495335436) (lf 5704933443) (lf 5704933443)) (lf 8523800631)) (node (node (lf 48930482233365) (lf 116559775957036) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098977826827436180) (lf 1117019159479009382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701855) (lf 1044936279760633894) (lf 69825498701855) (lf 69825498701855)) (lf 3195157)) (node (node (lf 14966579351) (lf 8412724202890844700724) (lf 14966579351) (lf 14966579351)) (node (lf 105015844192430) (lf 1103478676064174106) (lf 105015844192430) (lf 105015844192430)) (lf 108203214782563847118798886) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (node (lf 11953940561512599404548) (lf 1103486373316771876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1621361843598311524)) (node (node (lf 385041) (lf 12214255627) (lf 385041) (lf 385041)) (node (lf 12416491657) (lf 13691076684) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (lf 132507192107185)) (node (node (lf 12147925139) (lf 8486421091800106762264) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 1008922873220038740) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 8560172037099036901396) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1153058410315284664)) (node (node (lf 828746454143238280) (lf 9150620983040286703660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 1103492968507588616) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401054597152) (lf 127555697705048) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 8855401025763917086774) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377182341) (lf 1103509463195516966) (lf 125908377182341) (lf 125908377182341)) (lf 16712016101)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 131955757547606) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 720650713075810312) (lf 16040845519) (lf 16040845519)) (lf 974947)) (node (node (lf 47832446984211) (lf 9150548914451132366872) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686381) (lf 8486511197877514797142) (lf 16174686381) (lf 16174686381)) (node (lf 16577716439) (lf 1044936278686892054) (lf 16577716439) (lf 16577716439)) (lf 3162371)) (node (node (lf 10805797013) (lf 8412553066105004310580) (lf 10805797013) (lf 10805797013)) (node (lf 136901614280857) (lf 1103464382010146836) (lf 136901614280857) (lf 136901614280857)) (node (lf 6913024035) (lf 1071984262045827160) (lf 6913024035) (lf 6913024035)) (lf 3244331))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908873) (lf 1103503966308384816) (lf 1908873) (lf 1908873)) (lf 15906676909)) (node (node (lf 11879456905) (lf 8486276976612030644248) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 136354877866086) (lf 3020251173) (lf 3020251173)) (node (lf 16174948559) (lf 6124985642184786214924) (lf 16174948559) (lf 16174948559)) (lf 1108019663920054450)) (node (node (lf 963857191877664914) (lf 1080947481909264408) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12550824083) (lf 1026943868799320160) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987498008) (lf 855774095059959844) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195149)) (node (node (lf 6375596059) (lf 7896161325630509187124) (lf 6375596059) (lf 6375596059)) (node (lf 483381) (lf 1103472078725873686) (lf 483381) (lf 483381)) (lf 125909316706469) (lf 3309887))) (node (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 8265105217603160948794) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1103496271069052996) (lf 44535388921869) (lf 44535388921869)) (lf 131957436235982)) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 1035940072937799756) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 101164465717260) (lf 14430150867) (lf 14430150867)) (lf 16712130791)) (node (node (lf 10330573015638421454868) (lf 126455380754476) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307581975) (lf 1117019159881777254) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321431) (lf 855785095679164458) (lf 15101321431) (lf 15101321431)) (lf 3162391)) (node (node (lf 53328528793625) (lf 8855464075059188760628) (lf 53328528793625) (lf 53328528793625)) (node (lf 860289795624386718) (lf 1103472079396962336) (lf 860289795624386718) (lf 860289795624386718)) (lf 135805726957799) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 1103503965503078436) (lf 14295802051) (lf 14295802051)) (lf 15638257893)) (node (node (lf 647179) (lf 14227767303) (lf 647179) (lf 647179)) (node (lf 15637815433) (lf 117661971955796) (lf 15637815433) (lf 15637815433)) (node (lf 6375989323) (lf 666607517547266056) (lf 6375989323) (lf 6375989323)) (lf 132507191877809)) (node (node (lf 12147957909) (lf 7896161310237346398232) (lf 12147957909) (lf 12147957909)) (node (lf 16040583343) (lf 1026937271729553492) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 7010483406417541988374) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105581)) (node (node (lf 10404224882845061103626) (lf 1080958477025542188) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 1103509461182251016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 8560199081786545356862) (lf 141302345375905) (lf 141302345375905)) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 8486529194683838267446) (lf 12148056227) (lf 12148056227)) (node (lf 1892547) (lf 1103486373719425066) (lf 1892547) (lf 1892547)) (lf 1974505)) (node (node (lf 5435957261) (lf 1026937269984591883) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 828753600028393480) (lf 62128917192781) (lf 62128917192781)) (lf 679987)) (node (node (lf 84023517546404981246148614) (lf 8855446045267516456984) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 8855464093750886432854) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1071939182068957206) (lf 53332287348821) (lf 53332287348821)) (lf 3449251)) (node (node (lf 87971266199692) (lf 112162266251316) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341803) (lf 1103475377126588436) (lf 4228341803) (lf 4228341803)) (lf 15369789635) (lf 3211569))) (node (node (node (lf 1188959098322862084) (lf 3506547) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 12483117114) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 134703329247300) (lf 15638077577) (lf 15638077577)) (lf 62129856929895)) (node (node (lf 14027202705) (lf 7822230218754297856024) (lf 14027202705) (lf 14027202705)) (node (lf 26941055082509) (lf 1032298) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 7010429357724455305228) (lf 132506252353741) (lf 132506252353741)) (lf 2007221)) (node (node (lf 1253401) (lf 8855247897879028072492) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 8855473108646722584676) (lf 29140480991253) (lf 29140480991253)) (node (lf 14161633435) (lf 765703202024013862) (lf 14161633435) (lf 14161633435)) (lf 3326221)) (node (node (lf 10805829787) (lf 8855392017465150701620) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148511) (lf 134702523662358) (lf 34638576148511) (lf 34638576148511)) (lf 9003056068993060733092) (lf 3178821))) (node (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 1008908578226700346) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 1103512763743715396) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1080995317645164718)) (node (node (lf 1220629) (lf 9150422813661565763608) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 1080976069211586636) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 5903633724897170210836) (lf 1761491) (lf 1761491)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 11543756844) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 1103458883646619656) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025162911) (lf 1044928579018358826) (lf 123710025162911) (lf 123710025162911)) (lf 3293463)) (node (node (lf 1297089471455674384) (lf 8855473082258443518004) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13624713411) (lf 134702523744288) (lf 13624713411) (lf 13624713411)) (lf 16040911075) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 1116991672091082804) (lf 10805780625) (lf 10805780625)) (node (lf 1859779) (lf 1103503965234642976) (lf 1859779) (lf 1859779)) (lf 9076870068535266394278)) (node (node (lf 112711552868493) (lf 11543085067) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 1035930177333149754) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871693) (lf 1103509466014089296) (lf 130305886871693) (lf 130305886871693)) (lf 62129856716849)) (node (node (lf 46730922074117) (lf 125354526933016) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449468967) (lf 8855401042256591503444) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 720657310145576980) (lf 1744981) (lf 1744981)) (lf 206716307161192)) (node (node (lf 88520954912905) (lf 8486466138791496826924) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 1103472077786349576) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018385) (lf 936845485422542896) (lf 53332690018385) (lf 53332690018385)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 8412670160794827784246) (lf 15235080355) (lf 15235080355)) (node (lf 15369609413) (lf 134702523793446) (lf 15369609413) (lf 15369609413)) (lf 16712016103)) (node (node (lf 1302673) (lf 15033171979) (lf 1302673) (lf 1302673)) (node (lf 1044936279761125512) (lf 131955623329876) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14966989007) (lf 7010438362724686807048) (lf 14966989007) (lf 14966989007)) (lf 141303419117745)) (node (node (lf 14295670933) (lf 8855392002071987912728) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126800) (lf 1080980466318524500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315822162) (lf 738672808166719510) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1720444884563640382)) (node (node (lf 1302683) (lf 8412535051706494795828) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 1103475376589717516) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589553824) (lf 8781695118660283990078) (lf 140752589553824) (lf 140752589553824)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3506539) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 1035927978309894198) (lf 12148121765) (lf 12148121765)) (node (lf 15503909071) (lf 1103512761998884906) (lf 15503909071) (lf 15503909071)) (lf 1630363545429098538)) (node (node (lf 5436088337) (lf 125352782102539) (lf 5436088337) (lf 5436088337)) (node (lf 102266259734699) (lf 126459138850916) (lf 102266259734699) (lf 102266259734699)) (node (lf 12396716465226540220432) (lf 999873890375893000) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2007219)) (node (node (lf 100615985504407) (lf 9150611964845915668504) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550840499) (lf 1035945570495938646) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 7674593220167616217120) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 1302559) (lf 126455917625396) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 1103492969312894996) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3375413))) (node (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 918836585679126586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 134706147819630) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 61030076833871)) (node (node (lf 1812127763) (lf 9150395792063801491480) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 963882477557563468) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966672) (lf 8191020978444014092300) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8121147447)) (node (node (lf 48930482233367) (lf 8486340038001930223660) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 1080989263351119972) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 12819095707) (lf 8486466143189543338036) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1103503964563554326) (lf 105015911309487) (lf 105015911309487)) (lf 57731273482279) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 1008894837821472912) (lf 116560447045686) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 1103475378200330276) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642343)) (node (node (lf 13758734477) (lf 1080958476085461003) (lf 13758734477) (lf 13758734477)) (node (lf 12416589989) (lf 123158993305676) (lf 12416589989) (lf 12416589989)) (node (lf 1062963875027697804) (lf 134706147213400) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1657386792259289136)) (node (node (lf 10182981044251920580612) (lf 136349643374616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819243183) (lf 8486511196778003169364) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 101165002588180) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 141303956185273)) (node (node (lf 6789122479188201341064) (lf 9150611975841031946284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 134702523547656) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457315920) (lf 1071961177267748926) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 9150539923744552026166) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 1103496269055787046) (lf 15369543813) (lf 15369543813)) (lf 16175145189)) (node (node (lf 1695903) (lf 868359) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 125358687682646) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 6051252706886319079432) (lf 16040714443) (lf 16040714443)) (lf 9445818464107209818288)) (node (node (lf 30238650343447) (lf 8412679151501408124952) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 1080980467258097748) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038163) (lf 855785094336987158) (lf 14967038163) (lf 14967038163)) (lf 17249018081)) (node (node (lf 102815008776339) (lf 102266661453876) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297241) (lf 1103496267310956556) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806307) (lf 1044946171204403274) (lf 6778806307) (lf 6778806307)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 1116992771602710582) (lf 15369412773) (lf 15369412773)) (node (lf 1613961) (lf 1103492971191943216) (lf 1613961) (lf 1613961)) (lf 16175177933)) (node (node (lf 11879456909) (lf 7822194189957278826520) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 15301853284) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 5682263784414951669772) (lf 123709085573325) (lf 123709085573325)) (lf 1859795)) (node (node (lf 118209782145171) (lf 1035911485635477528) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 1117010363788755030) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1071944679627096096) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 6375612447) (lf 12080627764) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 1103509461987557396) (lf 104466155389082) (lf 104466155389082)) (lf 13134550210374361710628) (lf 3424567))) (node (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 954865382698156090) (lf 12282290339) (lf 12282290339)) (node (lf 113263389532354) (lf 1103503967247908926) (lf 113263389532354) (lf 113263389532354)) (lf 110621361578709332299202606)) (node (node (lf 14161191059) (lf 8264961083723387158552) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907596) (lf 1035940071595622476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 7453178237092054122508) (lf 5704933395) (lf 5704933395)) (lf 7986798679)) (node (node (lf 48929945329673) (lf 117659287601196) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296204436) (lf 126452293779558) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12913153249393488019486) (lf 1071957877524906022) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227925)) (node (node (lf 14966841503) (lf 8486511179185817124916) (lf 14966841503) (lf 14966841503)) (node (lf 105015844192414) (lf 134702523695130) (lf 105015844192414) (lf 105015844192414)) (lf 13208400238713586335782) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910645915652) (lf 1103489671851704356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1621361844068098150)) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 15637880997) (lf 131955086458956) (lf 15637880997) (lf 15637880997)) (node (lf 5436465227) (lf 5534689829625983565832) (lf 5436465227) (lf 5436465227)) (lf 141303419363561)) (node (node (lf 14295408787) (lf 918817893981454360) (lf 14295408787) (lf 14295408787)) (node (lf 16040452267) (lf 8486529211176512684116) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 7674755343157132083220) (lf 117112149942421) (lf 117112149942421)) (lf 1121531563521933496)) (node (node (lf 828750302635278472) (lf 1035922480751755308) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802505322647) (lf 1103496267042521096) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490641) (lf 882809986475393086) (lf 141302345490641) (lf 141302345490641)) (lf 3211553))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 9150548930943806783542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1103512761730449446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908965)) (node (node (lf 1140957193) (lf 16643981323) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267570048622602) (lf 136353804124246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 8560009900915381501960) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 47832447049751) (lf 963853891597418520) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833297) (lf 8855446079352376918102) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 855766398478565398) (lf 14967038103) (lf 14967038103)) (lf 3195139)) (node (node (lf 10805797005) (lf 8486340042399976734772) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 1103469879568367636) (lf 16711622809) (lf 16711622809)) (lf 7181459523) (lf 3260715))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 123157785346106) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077637) (lf 1103509463866605616) (lf 15638077637) (lf 15638077637)) (lf 15906480301)) (node (node (lf 14026940553) (lf 9150359763266782461976) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 15436071014) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 6272559594774731063308) (lf 15101206733) (lf 15101206733)) (lf 2040053)) (node (node (lf 963870386017198226) (lf 1116976278928293912) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 6863008549520194945170) (lf 9150666047623862812768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967005387) (lf 8781505953182282924068) (lf 14967005387) (lf 14967005387)) (lf 3244301)) (node (node (lf 4228112407) (lf 8265096207105371308084) (lf 4228112407) (lf 4228112407)) (node (lf 483373) (lf 1103473178237517846) (lf 483373) (lf 483373)) (lf 128108474179749) (lf 3350935))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 8412679170193105797178) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 134703328460868) (lf 42336231399437) (lf 42336231399437)) (lf 131957436235950)) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 1080976068272013388) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 855760900920426508) (lf 1745107) (lf 1745107)) (lf 16712130775)) (node (node (lf 10330573011789929414664) (lf 11543593004) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 65424633159703) (lf 1117024657037197418) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321423) (lf 855777393594843178) (lf 15101321423) (lf 15101321423)) (lf 3211543)) (node (node (lf 53328528744465) (lf 9150611980239078457396) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033730115) (lf 1103473178908606496) (lf 5033730115) (lf 5033730115)) (lf 16040927463) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 12214845494) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 1103509463061299236) (lf 15369543875) (lf 15369543875)) (lf 15638257893)) (node (node (lf 385055) (lf 14227767307) (lf 385055) (lf 385055)) (node (lf 15637880969) (lf 123159530176596) (lf 15637880969) (lf 15637880969)) (node (lf 7449731147) (lf 8559955857719852957704) (lf 7449731147) (lf 7449731147)) (lf 132507057856721)) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 1035944469642133588) (lf 1450033) (lf 1450033)) (node (lf 134154714382484) (lf 720658409657204758) (lf 134154714382484) (lf 134154714382484)) (lf 2007277)) (node (node (lf 1270031589404983306) (lf 1116987274044571692) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076626847213796245654) (lf 1103512759717183496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668560) (lf 936853182003937342) (lf 140752589668560) (lf 140752589668560)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 1026920777712959542) (lf 15369281699) (lf 15369281699)) (node (lf 1761487) (lf 1103489672254357546) (lf 1761487) (lf 1761487)) (lf 2040041)) (node (node (lf 2214731785) (lf 1080980466318344203) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 15033253984) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395921) (lf 855785093397463048) (lf 53331750395921) (lf 53331750395921)) (lf 1666396739890462770)) (node (node (lf 84023517546408279848181766) (lf 9150593950447406153752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 9150611998930776129622) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 828753601236353050) (lf 66526426882133) (lf 66526426882133)) (lf 3482023)) (node (node (lf 10738679956) (lf 116560312827956) (lf 10738679956) (lf 10738679956)) (node (lf 34638576050203) (lf 1103478675661520916) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3244337))) (node (node (node (lf 1188963496369373188) (lf 3252619) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 56628540137507) (lf 131953878499386) (lf 56628540137507) (lf 56628540137507)) (node (lf 127557309071496) (lf 134704134553680) (lf 127557309071496) (lf 127557309071496)) (lf 69826572574827)) (node (node (lf 7674638256168252833928) (lf 7896017195049270280216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 7231790286609372577804) (lf 132505178579089) (lf 132505178579089)) (lf 2023543)) (node (node (lf 18143619768341) (lf 100067101294636) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 1035953267077333092) (lf 3557072917) (lf 3557072917)) (node (lf 14899888330) (lf 828759099599880230) (lf 14899888330) (lf 14899888330)) (lf 3162383)) (node (node (lf 10805829783) (lf 9150539922645040398388) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 1103486372377247766) (lf 69823216705591) (lf 69823216705591)) (lf 9003074083391570215076) (lf 3195205))) (node (node (node (lf 9887797121270329483274) (lf 3506559) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416508069) (lf 8855446063959214129210) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 134703731114058) (lf 114912724082885) (lf 114912724082885)) (lf 131407076245678)) (node (node (lf 29138736029715) (lf 112160387203096) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 8265105231896812109908) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 828744804740546580) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 101715094462613) (lf 7896161321232462676012) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091763) (lf 1103463281693196296) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038159) (lf 855785096081817648) (lf 14967038159) (lf 14967038159)) (lf 3326231)) (node (node (lf 10625756950164884619280) (lf 9150620987438333214772) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1103486373048336416) (lf 14161584323) (lf 14161584323)) (lf 15504007335) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p35186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a9e0e9805506ea3a9a030c0c100c13c9e2c184fd0ac91f5640c87d48fdb1f5c3f64e418ea61e2e437878a9c6338c41578e409e4b01bc05d82dd006601e2791c021086d3c860ef8f1f8716054a78ec1df01653c6e01184369dd312cc7744f19862e19fa78bc6890991099602a82648ecb114c2d340a58eca029278ac05506ea39a2789c0dd1dc93c4606e8f0f894e02ca786c33101653c2e06a80b28ee3212c3b84f098d0e131a783c63d0d653c1606d80d103893c0e19980b29e030c4477fc4b301653bf61d5839a906717ac42c88329cd339a40524efb85fe38c277cc17103f53bde06e8ef48fd321c43f44ef5861602ca779c071060a1d7e02880a50ebe21bc3a3805d000e38d2728c337016515ce39185728eeb1dd44378e509cd70294735813a9de30c340594eef80c23a0e74181fe9ddb16142644eeb859a0c82774c31b1ce13b9e1ba87ac9dcb12940594ee389b602ca1fac37107e93b8604784929dbf00a403e4edd814a1d7c43787f3098d3b6e259867e9db30c5c16547698ed20292766c0511d993b5e028816502753b5632184669da7162c6ee4ed18e961fda74ec1651d393b3e3af80a49d9b02943af886f0e8e017271ace3504c93b2e16682c690e737cc194485990e6216435f4ebf80a23afa764c74b0f7d3b1e42980609d8b0594761c0bf1d8301440304ebf805a016275ec165017e0be43d64ebb8bc619fa75cc0511cc93ade028802f00b539c6301867e9c8b162c26447ad80a239c440c87ad04c600440038e449ce301443a7877d1ce139a673482689c97029472581fe9d6b1de43c74e55802e029472a87368f7320643dc47e190be1f82759c21d05dd395e0748e868ec31d84052419d877e029472b819c9bbb02942648ddd0ebd3ac618886a89d5f107c1224ead9d0607e2755c051016e01e402d8ea98e961d5a753c0e702710ace1df82b29d4b079c7294ea380e60aca750c2f305e20c2c1654e9f87aa29723e9c8730fa53a7602880bf039607e409c8e9b8ef21e6274cc7fb0fae1d7274bc7b910321d6a74ac22306260b2a3a0c741100937f66fe85909d271b84383486590ce21923b3c767014937c6407882510fd1ffe43987fe8f631ec46f883209417282c50c83df15b93a460f383f09d1f1bac2b587289d1b079c1fa4e8b8c1a374a244c489012121d643b88751c4d1db63b688710e913a2625480b29d0f07ac1c381529d0b21bc3d847a990be1ea2741c7990e97217c3a54e8182ca07e273fc053014a39ac0a04e7d87560fb273dc7b31cde0c923aac8710ea938ee2e686bf1c76209a73cc7a71cef21c43d94e699cd21ea2739c0551ce539d602380909327265c32f89928ec71d8c0524e73842e09924aac31505952546343894b12aa19944a84e7180b2001409c4327864e0292737c8710f7939b625180b28f871f0c052477990be1de2735c7791cd3217c3b147c38eca37bc09c43278ece0c9c39cc7390f85399e43787749ccb0164429c0a510a61d1a3c8c84b0f2139066f983208f4b39043d24e6383a204e2730c319073d397e43787a48f1b21c43c64e5d814e02a41f84e5b843a0b2a72cc19f014a395e3c68e5590e21d82729c30f07e139463ca81fa9c9f0314726c1f9014a392e42987949c9307841f84e4781d2054a3bdc77b10961eaa722c13900b2390e3ba8e4190de1d1a71fc7971c7b21c43b64e3b90ee215a71cc7390f5938de43c884190e6210271ac7ad014a1ce43b34e33862a0b1a718c21704c51eee19080a50f76214e437875e8e7f1cfc4294dc58dc21c9c6e287048e8b1d1441885ea9b931b846e443ef8c52181a1f6c3ef015a0fb23e8c6db084a14623a1c7430fa1089e11282270da938be36b86270e2138b640287090e831d044354e259c4a21d2715c14b073d38a604284929c4f1b8439447c990e61f22711c6dd1c4538963a288610e11388e1a2836a9c4302c42c146218dae1cb43104e1f8dc21c2270ec6d7075e18fc38b4e1b8442009270cc6ed0e510ed608e83b48f9721dc3e543b58dae0d1c1da836a8c7318e43544e178db613d408f851a9c2b04c41bd485b90b61afa400c8671001384e07c80f70da91e1e3a087868c4318843884e118dae18e4388473d8e7a1f3c1bd4e0f8ffa202643b88089c1b0f341e7835305891a4634887209c17007c01085c49c13021410581c09c0f08ac18b82c49c0b1bcc2a281310a51380e18a82c29c030c4c1624dff8b1e37f64328867104137ee36c85189bf313ac2874df7879a0f44579c21d15db0c541624aeb8a6e14bc07d4ae995d22bac305861115e52bae57d860d15e12ba65768aeb0c1e2ba238cc72f0e310006003800105f209946fac3251be71e946f8c86f0f7537be425877a8bf317cc2fc86d49bdb0d1c1b44221843e088436a4deb8e221bd437b84489bd31aa43598de78622379625a80b29bc71bd438b481590de20526f0c6d70e31377e06c833a9bbb21bc3f94ddb862219f22cec59d0e41165e2cb87209bb31b7412785e0848b096412280249baf1b9c2a787089bab088c1614dd38e0e17346e8c863105321cc4144dcf8c0636da6e6c0ef01f206fa6e5c4d309c602ca6e4c7071b8f1c9c6e2c8611b8721dc43a4dc18dca151c3844dbf8d961b1439783af0e2936f66de8b110a7e2cda6dec5430a922c1a6ddc6e70e1136e627c84fb004936de111831304f5) (ReplayFast.packedGroup 6 0x4741b55049848e0da2823c11d07620daa822c6cb0a35410e27e8560a083197c393503f884e176281ec5190d9e176281dc4f70fa140e618a83f2a06f15dc237503589ee1462819c0d109cd40c62e5902f9056210a816c08f05e540ae3968720a053034404850278e221b242ed502589ee146a811c7ff1052172c35c850ea04313ac3ff850ea03f09541b6501d8c5e176280dc34706d940660479017835a070a80ac6ff07391fbe3f78648a02710ac28f4de981b2167c0f18de8a0231cc4390500f80da0662806c73109c2169a805c4f50a3540262b38e26a00f1bfc0a5839c8c93197c32447ef90761fba802c7ff0ad6207c2c750038dfe052c29d5001835a15826fdc42b1bf53ffe036845e9ffb21ac3844ffb90c61c227fcc1250a393fde2df85bd00493fd62a485110a1e03f420681c5092607cc25b85949ca30cbc7284ff38416080c0594ff1824e0db27f7c11f0a353fb61a383ca9fd70c5c7f4c21d05893f9e03a806f1fc13f9603a80731fb93f8e43288429fc312f423d4fdf90ca1c227eec5ad0c953f6e093851a9d1b0c541e38e8c9fb301d424f88249faf03340594fd583c6036c7874fd3805e3f46060805c9f9f02ec23b803500f93f36188869d095219e27e5c57f09fa157a7e4c65709213f1e05580a90cf53de603c8f7903f53f160e680589f8705547e0c3ab02b53efe0eb837502713ef627e85750abd3eee0cc81529cf70b3c10a8e7a9f73077c1074fb783c2083a7dac52502813ece34e833a9f63008407680ef08923ebe2fe86010da93eb6187833a9f57101c20286d4833b01cc180819c9f531e941324ea786ea3a9c3bd82629f4f0dd40718efb0ef604e27d2c00500bd3d2627a851885d30ba47a44fa384263afc7d0c7a504c53e7e1a283689f3b12c42244f9b893220927ccc1eb01653e5e2cc820e9f2b00a423c8f9380b63e46754807a9f1f1d447c6c7fb09913e2e0f681528d4f02dc014805b0e921d5416c80788d431a9c35087209f1302dc014805a9f0f0c0c3b143eb83de0faa7c2c3bf03a6068a7c1c37107e53e061f883f3069a0f42788c30f03de3c427bfc1ef1ee53df627a87d09ef703a40ad4f798eaa1e5a7bbc4b51e990e5e1cb83930da93dd617c85e90d0a19b27b9c31d1bc91d6e16b875a9ee311e403d46a38b1a07ea34fc6a30d3e1c827b7c0a9014e0fca7b6c79b03f53a6e2c4852503f63a6c09d4df585f217a43428df504c93dae00f825a9ed3045411e80249ecf14340874f6583de3b5a7b1c471098d3ad609d8eb5033d3d861fd84489ebf0b4c7aec02900f13d6e2908f598bc611227abc3bb03453d56110825a9ea700b402e4f519c721d3c7604f4f8dba1b5c1dc4f4d863a19f27a5c4a508913d2624580909e8f16ac6e94f4589c21aca7a1c31d1dfd3d0601880789e7f13643594e7b85ee39ec15a4f3d803e03cc1b5825a9e77203c35f4f2987760faa790c7471d81122606884888f6301cc16782150f611d6e0198215056a1ee43ad80789e1310041ff86d49ddf07544124edf80b6390c7314ed7863a0fca3dac0c105ee00b41678215056a39143da4de18e5a378276ac8230b1d3b3e03c8e450ead3af60b28e629d570f540864e699c721d3c02e43a18dfe0e6a1ccc3990d9a0e82722c74b00b9018602880609c6301547184e3580a23bba3d8c2f70f6137ae02a8e3490ef0154734487181923c22159c073056521be06184c490cf1264722485f85f60ca242ec0751da915ce250857290b701bc75548578dae37aa42ac1cb1dad21360e58ebc909701bc76f405d80a2017202fc05100bd016e028805a84c70154131407d80de01f2040c06f01010ad603982b4833f01c40cf41a380e2068a03cc06f00f1119603a846484cf0154133426b80aa09aa134c05504d1050602981408277014c09d413d80a604f209fc053027d04e6029813888c701d4231407b80de01ea03fc06f00fd0ae603982b888cf01d423342b780e60ada0d0c0710341212636b8f28908b060c790483f90ce216a41ac86710692036433880c8f9f219c3e7478590ce1e12415c867105520e642f88388f43217c3d0476f90be1dba412c86f1d9d1cd643787348fcf21bc42447d990de1f9a3c4c7d90f110fe641283f890472094411480f904a203a402c82510091fc641287f0907b2154422483790aa20da416c85510591cee43b873a907721dc41f483190ee20c23ebc7d71099206e3eb883c90331f5c40d47fb8fae1fea3f2c7d70fc9205e40c883a8f4720643d148119096205a3efc84b10211e6e425879a8e6f21c439b47db90e21f7a3cfc8710f3d1afe42e86be8e77215c35f43f98fb60fe200bc73b002d1cde39b80168e6b1cd400b4059817e014402c4efb80aa3bea731c0e700a6398a79cc6f51c5d38463968e108e331b5c38c4de38dae378a2edc6d90bb50db636e836c8e231b5c388451b8db6146a2ecc6d90bb1178636c85e08bbb1b642ee45df8db2177a28fc6db0a3d146636d85188a3b1b6c28e436b8dba0daa1b7c6dd06dd0da636e83688e271b5c38947178dae1c5a38ac6d70e29395e0bf8e568c431bd43104ded8dba37b279bc62b0c0d1ec63d882b49e6b077c0c1815280b33ab402c4f3383be05ec7234eef8b1a3bba798c7330e413cbe3cc81f89e5b077c0c081529e57195c1764f298dee1c42737c2fb018a0c823d9ce6f0f65)) (q (ReplayFast.packedGroup 6 0x44328d6c60b20b1422618d908885d30344174484b816e212a1d3c11d074d37561898dd4a35711f445f8090a347011412d48c988de008c20490010591231614c829f0d5922fe00d801d111f0b14058846e911b06b42b1488b835a22262b086d307a111f605480ab058a008c237447b88f611f44484847896a1fc618b80b288fb0f6444691a300ea01bc45f888f0c9a222c7f288470fe211f4206840f206a222245fd1a300ea01bc32a8651118a3f9442387f108fa10342079035117d223646486511119469e25e858e88f7224423d88b09fcf467c463c7411b81228e3728e2d233d11ee8d1807500de0f644438655118e211c3f88fe708f612dc8d391a307b2221c32a88c7108e1fc47f3883d10fa159c45c865f0e4a229c37585751145231e03a80731fca192446351a7a34e229a8d4c1ad22fd469e38e859ea34b0af405951a387b2221c32b889aa3430d341cd519f8212435a8cecfe30e11466e0b2913ea33305ac0158fc4a32f0d1c1e6519582b23dec0cc5193859e39ba8c8c4af231f0c5c33c46b1842e1ac28c6c3d511b52a06308860f1501462e20785d0a31314fc8c3c4eb0a55461637786e50dd62dd28c1c0cf05ce0cea42dc02910b53dce0658f72a3031dec09f517f89ee15828bec6d51e1245ee2e1802488c70fdc2398462a2f308247f9857b02a938061118e00a2ef00e42e48414a2eb03c474351738e62417233bc21b04f519d633a80b10ced37763448ddca2e31e7c3d3516f8a8215142a38b12a2071b8c2d591030e0d45b62d5860d22d7451438351698e5e1c828b3ce250e4945961b88e8ca1770b7410982f922ca1d5c3d087a92176098c1ac83710771459616e80789ffb075c89f480f8dca149c4078ffca2b7072c05f915aa2c701cc10b8736a2c302e403d515f821e1dbc3c7515d86ea21328adc1651d073a0c02d51598e8e016a8abc2dd00f945561098262a2a7198c2f551518dca1c228a7c2171bd539ce17f8e72a29b21d4749514b8f3e1ef28a4c1ad222d451e7418ebea28b1cec43051438b76176a8a0c6dd0e4144fe1828ee6a27b1a7c35082a8a2771b843924ee18cae3b8289cc213223544de6fe870aa1830744860513590461642899c1f3031d44c632685d8a25f1954390512d826234e2895c1090a2944a675f874704c22092893cec90649449631f8716994b33040b38ca4a24709ac3bd8140a2431ca476aced510fd447e0d681be9c1f14a4707850e9c0b13ac88e8e0f1c0944760849056a2370be46f551198d9e1b4c1165117869a0f3288ac213060e099274bc4c51c8b39143fb47eb803a008c6dc851c8f73125c239846308261f843f54793815602a433f42b3877e0b4c15981a3000a004474b42b38f261e443dc87590566001c03c4e9785ee3a5a889c1d101ce0502888c40b0da9443e1fe804b004944360bd81548d630bfc13546ad8d5a1c743584fcb88d23f2a884d1090da9442e6e5859ea21312bc205846ea20f3fcc2d2510582aa0e8a881c8631052172a880c6e30e0943fe37f86d49e973d2c22f47158df20eb438a50fd8d760d8287dc5ad0b9543e637f853a874f0e9c71150f783c2420287ac6e10e0943ce0e081bf00860242873c5bb21cd40c632f85ad20621912878c34b02320db2877c65d0b621912876c657011e0bba875c41f085e0092791c0191e4521466ad8d650c8635ba415c82b10a13ea612382ea9aff3ea402e4d2b9a56357c1ba8d7ea1d301b415550e78c3a1762872c0fd0a21438e0368196a1c31afc86fc8050a1d21b64368708a1bb0f7c6e450db8b5a173286cc6d106d938563798e14a1af13ac2a085108b2721fc41185928be317c436a473d8e7a21ea3a1c37b0e8621b2754c02900b63aa442550d5907e21ea869ce430271434635a86b90a4d433e38d90cd845208ac36a50cb8e360d4c864c6d504560f42863c583014e139a862c3ff09ea187421b50c381ba139a860c0e71cd542fe03a849d104942f618281db0ec542ee1098232a17305a409f50b7819e0b8404850b58dd21c9a859c0d920e5120e2418720a1630364857c1e3016542b618582df043a0b0a43ac87510c142ae30885d3213737443835095a12a0ee484d81e107da42ac05883f2a157078484083d1036a06a41b6824d047a42a621d8024a14f13f48004fdb89ea3f6a2e8c5ad0ba1429623a847319bd428e7f18646a1431a3484fc73f10d142764008842a1370d1c1f650998b5616c451f509583c2425284bcce502d2333284ac20f0e5e4212849c0db019a338a842c6f7210942461678ea2a11f190c73d508d805211d403d4e9785a63a5a845c04902553a5e03c8e971d454226301827aa10f1cbc842c63f0e21420e0e880e703453d9e01b8f66a1030c54059507f8e9a016a3b6c50d0eda016a83ec3c507d941ee07180e7199d1db63b6810ea0f3122c048865109cd41de7c7805aa0eb1cdc3a4507383c202ca735c0531cd541c60268024a0df170437e86d48f670bdc19087b31d4541b617b8215059e0ad2835c687065141a60f280f102b5380e1e38e02a0cf191c832c3db055a0f2a831c0cf0121418604781c4a0bf415c2b587fd1b861c9282ec6510e41416e3fe88090a4d41662d585cca0af13ac29e8510a09b13ac8264e3b8b5638ea82ac53d20a715ac74790518b22208c43f504f87aa271a826c53d1d1e1444400887aa097) (ReplayFast.packedGroup 6 0x4b3c470854713c54b3e2a7854311bd4b3695e83cd03c206fa950c25125414b2e08b812500494b2696183cca58f4b0c01292c583524a62961c35306aa0092960c6e70dca284295fc20f03814af60df81c3019a083a95dc30b05894ae612885dca03b193480e52b787fa11ba95ac65f22754ace36c83530b7e1b52524ca490e11419e2d8866520ce42d2958c6fd04ee16ec30f8606a4d7176493585e0a55f13a428c52ada1423a4a955c6630c1e1a2a954c0ad03de3832908c65324210ebe37c834d07960f3470081a503520eba90dd21b01654a9e3148de2a54b03f40f981be8867222c114865308654a8e012835322f9292637086e714914a8611f8db8a53f047c28f529d8c9e40aa1d7c3a323420ebc0aa529b8dfa170c36a529987a22bb41e6529787b225d26fecdfd0e114a562069282a527374438252918b7e08fc2ed528f869a0f9c1e5528da3522222945c4af0d5947ae33291eb1c6e42d2944c6d7069a1be436a528787e60f2a942cdff21e94a0e84d90faa39b47ac30691cca1bf43ec417d0df105d4a060848510a4971c94925858ea4ff1cc42cf527d8cca1ba43924ffb867e21647fd527b881e408a92cc27724b149e61ec897aa4ef0f644b85275939e49ce1ec897ca4db12dc32d86ac91132224328864f24d9494e929882ea4e30fa4840526f8ad61c92936c2291115498638e92609d1716ac3718e8aa3cb0cfc378873aa36f0ce4359519d8a9227ba444d245111210cc8f2902b08c246dc55290a711160ab45508a9f15522aac54e8fdd0dc2150c8ce4eb19d621aca8dbc889248a46dc219c1b308d206b444585610d9e1b4c6fb83cd0bbe121421981c1243643da935c6d11bed46de8db8889205649a64bd83d9139946de44491b724ae46dc92281b308d222242309267035a429c4458561055a13a43698fdd079a210c18a8801058a006c90d90f7037e03f41ec85110a7e25ba933c3d912e546de44491b723cb1cc492d51b7938a118438189cf138606b4853888b0a9215844e082ad1c0246dc27486cb0d9e15ac304860d23ca181c4e3521b810a070490d81c2a4c71cb4931526589ba167a786c3391e1918e626c8638a4c71be431d83ad0e25492e25b865b0d514446371924a88131024888526189c2167a92fc53f0a922cca8f5c5b10cca191245fc4e10d51223e3d082328453223c45f91ab1c0223240d690a7038202c4057846d004a15840e18e0d04521b2c095910d23d549761ec896ca4b706b439086c50ac1496637e91a0a4af0f644bb5255841204aa8f7c4e90a21223e00f8021111d22268f78888a47f0cd491f5253900a1452928c6e51571171620585c48c3716ec30d85daa49f43ac2ec41b38a0a06cc2b0524d894611ba925c60d0e0d49265a9853d167d491e2078df8a48b100c921c4ab08dd490636983cc911306b42b088890d8a141420482bf0e4211bc39880ab015e009404481c30382046c10751efa3de222a91fc24b05d948f61a683e9079548ee18e86aea4733a7c4e45237866a1ab291ac0af07e548ce3708fdea4630f54530522f80420074095522d8a923fd4385522b937e0f54529522987aa295a0cdc19b0381489e19f8360a44b109c77051698dae45a2911c4ff004948862d6919d0c95487e19a82f2a43b0804059521b840e04aa7fac86310d61ffc4118ff4a433036c0e0516b8b621b8c8b55217845608742ed5215a40a475e8eb887aa427183c8805211884e439a907c6bd0a2148364318706a417218c385509da13a1442904c841240f213c34552058dd2198c3924b1f963e2c9a901c3e90739480656c866315a12c7e3318b1ea3ff197c3328b209b1336246c687231b0547f6012835523f7140436a51f981923b72815c6d7205547d639885a49c5b38b428a51f38a9214528f7c46b08d2023c8f791f3038607042b0850523ea0bcc8fbc21d009200928fac30b01b20b2c77a801b040204aa8f9c46908d606ac0d391f2a32b46540cb51f3811e47cc17983331de947ce10e91f1849200928f7c08f08d211ac0d682bf203207042b080ef0da60f3401290b300920bca8f6c0ad041d47ae1f98189073d47a632e8b2490eb21d438451e78ad616428f2c6eb0cb61c9443d880d0a4d478e402886b21e9478621385dea3bf187c2ed51dd8cbe371226dc4db23b710a42494e259c4a3a3a8ecc83d10fa1c9a8ebc8651d2547561af8dd2a3a7198c85a51d183ba02ca8e7c6310bb547367f19100a397092c2f0502fa05e17328e4c6e11ba5471e4318704a38b01b40c851c38a8624728e0c44f054946e619982f2980f46e42c3858d180d46fe4fe8665140946f618b867aa377152429e89e8a37330142c58c8aa36f27344e489c5139e43d42d68fe30c9546d62a4854b11cd3a5e0618e9685670bec1594f7981723de27ddc1ed1f753da61268f689d37073c74d419d83a6067271ac0c31c693cf60748f3ca207183488151538dd2454a3dcc3f70f7146ce064906aa17b015485e4ef9817e3be282fc6eb20bd431e25390c69f4f075c7d34ea7860a3a9a7d8c4b31f6146c624d8870a3131b948c451578066455a8b1c05522c546be0ea81a29f6b07647da507981a241e27b8c0bd1ee142ce18790b29e8b1cc47a24f3f8c9e3cfa7cac0bd1f29219e063886690bf031442f485d893e21722b9c1db0ae5118e24b8462a2c300c48b0510d83be))) (q (q (ReplayFast.packedGroup 6 0x1c2443188610ffe370c28893511c4d4cf66fb81b506d548869748a49154a06b46fb836d023a37b41e882ad0dc2488495483a5207148860d690a70ac64cf42309220a6ab110c56b4a49a4ea4ba4555854914924d4e0d69354949306b41e882ad079a4ba481c92a903c240042b181bf09d2118407e85111006201441e886b1fba292241fc33f0dda20fa999c1ad0da60d341aa8e1d200215942c0930b01524ccc96f9244a5d30ed49749268a5f31bfc97c52e9876a4ba45615345881e494c8c552e9a68a4ba49a953559bee0e946f652e9874e0d1c36e83b5035a465c6fb8e0d07b637b407e838909b613f49745353876a4d141a381ad232e37dc81c83db06da4aa407e90a725d34ba45714e378cbe4c3471b8646a6a3159c9a7c4e920014d362198abaa69710cc1da8acca6933a64262509d8c220b52817c3471bee0f441b682ad01fa427216ad02f109e20a442090db05aa164a9a3c0c90d0e0bf41935345876a2aa27fdc6e71ff54d0e19c84e50d594d063828dd121b54cfe2a6853f12594cc641487ff21b64cc4288533d8a9e470a99dc64f0e414ce605288110add4cde43c87ff21ad4b1600f92c4a66b49dc4e152df835a11ac96f92c2a667083c9595051a0a21ca27b5c0491ed54a9629e9246a0ab4154952904c8e57164c71b872aa66303f4117836c9c231bdc708502f8b5a1a3416882db205e164a990c3b32249427684e8592a62f0edc8925313876e1c5a980d31113954b7637586ed134947661a392669c1b06fc95e80ad03c23832864d1d90b2716b432344dba1924a621dac1ad09b60ed427e92fe876b06b470e86d309ee0f442c983b504524aa42588582845306b411485629c3b06b4800856525524b6a2c9c1ad07a237dc98085931bda4aa41d4903889b7136c96e86f91c394b760d684db25be4b7485384fd0b02159481c846b25854b7e08d808b03854b7626d86d725ba40ac0d693210d961b3c36983d1079a40e47008315015e19ec1f792e0a5bb06b43e886d30d9a1b442b2846b090e4b7c08d81c28fa306b481c820125524c5a26dc1ad0dae136c1a686f925320f446fb90cd26260ea46f644db835a1b5c998871d25ba4c4c3e8856520024c84980846b25521bdc3688355257a4b7c959804309b6083a998c6d70e424c648429321262713dc9895321835a159480084692552160a98cc1ad068e465c81c92a903c24c5e2b1848703814c461ec8978a5bb0d1c0d692dca61305fc0c181bea60b109494f5301a62e4a62771c01b003e04aa266c4cd1dc5499e93389c4a5fb495c4e452cd835a4b32970cfab0891437e20790dea5bb37dc1d98deca57f006c00f9320a56706fc0e0926b808604aa8f0c6ef09d64382219c43325ba4b4c8f089bea3e740a47ea81c0886710cc8f092dd138547860d692e1068e37dc8f08347035a37dc1b6811d07a24a642c992a9262240e410792b3235702ac2c145938ac623248d5847d015e4afa219c1ad23e6164c98291f3035a4b4c21992a924d64c0481c526ba61249aa8f9d2fd23e60d1c0d68df706da03f48cb83d1062a0f6c94c931915c6413455b90a725664aa41f95319a32e0d1c1e883151bee37b41d4931907e54bf60d683471bee4b848f052e9a09a2ada8f9c70323e6164a6e3cdc70e1147ce0d683471bee0db407e929925d2465c1ed91f315c2413455a90a70b024acc81c51f3a5c20d1c6fb836d01fa152431b85dd081a47cc402886b24261c2437286e125f9478632991e0a1df118487752e98c9a18bc974532f81ea055a996c0db041e02bc273532b87b60ab47f653298c6e4c92993c347208d4bf656b844315714b1e07e836ca497207c43c924a9d5f18bc1a38259258e193497e901d0bb606a47575325849e177227fc4ff0da94c8e32f92ac84b3048c12c836ca5bb0d6496e532182564bba925c6eb0ad6492a989c1ad26254c7e97792fb808e070a96ec59325a64c240d68433255249ac81c86cd25f61c74388526b835a164c969843324d64b841a686f925124a64974850500361c7498892dd25de0624389531d875a1c5a98dd0392633029c0f090f2a0730f4481c83cca62f006c00f92dca62b10bc2ee53138da6141494c801b25b94c3e3658564a61318d42c953058c6a49ae329842724d540fe18583ca8b274c144e6930f25a606b481f9309260a10cc2b3931103e6273c4e489bd139612f42c992b4a6234aa40e090f3015202ac7068f8123563c9a987d30513854c3632f86ed0e494c169829278a6170fcc70652b389fa1bfc9595309835a4bf2983c4ad08dd4c160d6903f25a610cc2b392fd24ee4c141ed925d0a9249cc71383d910fe25ac4bc8823234d4c160d69303879a4c0636992ffa48a1592219c1ad0866158a97ec62f0c9a4bee974926b06a60d5487552f9875638aa97bc6370bb94bd638e85e0a577087495d52f38b76177230dc64d0c354bc632685e09bff37fc38452ef837e070c0668090a5db197c34552eb80820a92974d2e11bee176a973c2510bc1428e8518706a5cb1b8c2d8914524254b8e92e89be94531b9c3718a28a07f194c0d692e10c6e40fa58acb150a9e24aa963c5bf0b7a4b1a970c6d10b7e4a6296fd2c30da94b7609592cca5b712b42c152d9a5860f2a96bc22d058202ca702c56b1c09291e37086e70dc6291a96ac1a91bed4b4e2159034a5a316c432e8646a59f) (ReplayFast.packedGroup 6 0x48cc2b384d70b4142764b6854d119940be67a87d125fa49d484e897f87b2272a468c97f0a7e1534468497f92fe151c46747d199ea1f449344e1d8da6400257dc4332552080c2d047d1a07610cc8b48afb0fa13646834819099eb10cc26b8347086636442d0925b19e936461a38433040633d60d690389113260c4c4854111ad122e09889608453122c70e82288cb3286448581311565122e114902f0915169631e8d948917122c2d2822919ea196486f88890a3e1c2c2068863105243ec97e4889a5fa4c4408f870b10c620a487d840d0a321b2c27a888907b6364286fc48b19ea18449884b4d8dc21b945a646598cb208a2526c6e10dce29324fec60d0c2227f267ac5a525fa122c2d289cf19ea272a712c2ad1c49122e1148e1d0915421e0d685648917122c8178228a06f0b7442d502f8db610cc398933b1c81122e2d2848b24d1390621984f7035a4a640118e408e2b080c0da90388cb306b48d4925b2071122e11484330e5e122c36986cd0a321134388448b88661cbc38a843304521cbc8b486590db606b42454e41a35240dc2b24e2588c2192a245c43320724aa4101848a919308242d347278b5a19122d2c229068e4d6a115ca470e0908a6114822b08661b1c398933b205d120e0988d32845708a4363822b0e0610cc39584830cb216943904229919208a421987310dba4cec393422988661cc479b82288e4f06b46fb83cd0e4e0da26e2c30f07e536fe83285929193232411581ad079a0f6c98092fd0c2236468ee92749a834d641b44cf58cbe18446e290f507b6218c91083ca9493197c85090f48917122c0e048c9845606b46fb83cd07a20da418a8a4911920e949854a49835a0f341e8831508661cac8ec857907d240043658a4919ea218c3ff8e2499eb1c2438586e50dce184451a4a49954a2924555422b845636fc67a45a588660d3436981ad200215942bc85770b3611bc0e0930b003a02a4048448b8e42122c2d24cf5868e49a2241c34d068e0d5436386d308660eec0d690010aca15e4235815b25be4b0c1dc92b3004e022c2cd859919ea120c6c98d331a8236447b88e41210540be1a6834706aa1b4c21981ad200215942bc8577261611bc054801d21e649549774dbf88662bee3669086845708ac219872b8aea429a1d7c99b0462280a1d4c829240d08ae1d783a9035a0f444649039086608ac3989353045310cc0d6929900360f341e88315257e08a410491f30b4d08ae56d81ad07a2232481c8e01055a4a641158023079a0f6c55484331b7e08a42b3857708de159427486cb15c62bec3954dbf87a2380494c822b079a37dc36e83690712136c2748ae3205e2bee32d86650cbe2dc457d86070c12437a464c433015e15e4464888c8e4f0e9498d43a9835a10cc6fb83cd25320f4498d822b251236fc95f83a906d10ebe1d78726a4b7069495451418dd64ba4392472795b610cc39387310c9e45049344f378c9e10cc398925a8e4f2b8c21981ad079a4a641e883db055a380418a822b23b202bc2bc83e90cf6400444686cb08c247ac7ee883d10fa4c64393865f1e6e2dc298cc6eb0dda28da92dc1ad24b60f341e88e090aee15e484052c58fd21fd2717c6f50e5e38ba1d7d2c5075e0f9c1f491d8a58b10cc3e89168a3b310cc0d68e09016611a42bb888c8fa34b1421981ad26321f4481c820325650b56305865d05a9441649c8547166510ce1da8433269943962a1934a9c4b1b746fb84db06da13a48724433876a10cc8ec83b50866499c712812720164412712ce2522094d462a789209c4b06b427e8f311c4a4a641e886ff0dba4332882d35722094d2e2a7892ea20b10cc1da910524cd4cce92f917b8a862c02882d105076a10cc557854315424d445675105876a4d2a70ec35506a61b4c28d8519024a383620e8024876b0ed470e83471c1a4cca70ec3b50da63872706ce17069a0d541a986d3235206b42b285811c1a4c2c09280a9004a083c2358091038117062e0917a91134b141e583cd1c02069488243b5876a222493b43b5876a222499a53578db613dc0d6935709b61bfc79843b5a6b622241da8abea6bf06b41e643b591120ed499a4e259c4a3cc21dac3b524f34d841b443b5a4f21b741da888926be04741b69361835a37da9afd35f035a13f479883cd25320f441c490cca6bf4cfc57f8547123d49e61da927914931b840d683cd07a20f6c1568a48a55f1034957527991122b121dac889076a49e44f852e99be214a293cd35b25d148ce30891d72569427632f909ca4430ab44208592a4371ffc92548758dc221d282ac2fb01921eea713ce8f246621ea524c70910c621844208dc31fba389c23085670ac522264448a490dfe415436d84f5035a136a82aca4911124884712d2c5035a13f485383cd253215942c0857f07ce006c011921b08dd29269ab8a4920aa49e40d683cd07b60f6471285430a9225fa712c6e11c4a25ba82ad357149248840d683cd07b6270482a89be91133cc49ab922111113cc60d6935f214d22261da81ad1c3a0f341e890390d8a4aa40f085630452070444484871e6129269ab8a48a4f30ed49109279076a27329afc58120714d5e27b8e1ca4434d6c9748a4926ae48829aecdb90a354d6e093836d258a093411e93591b72107428e5359847a093401253578a924d4637081ad079a37dc1ed836d01fa)) (q (ReplayFast.packedGroup 6 0xb41678321229608caa24c0c10d125122a38c02300364b62974cec91d7d1ca637592e90e5151be27586eb1d1e15ac29e92e8a78300ec9e0546d808a40a2a35d00b00961462a34c65f0c8d002600480c300ba1d3c39c906aa8cf194c2f054658902010c814546381d603bc2b05461874a3e7aa2fc31727a52d165a2894d0a822c8aa2ec30504d1516e56b8a5b07be285a9fbc0b700b91af635e852aa13f427c3474cbb863a19ea652cca502e205946994ca3994605c49fb4ca39976059c651545981ce04eaa2bc0e7033d515686682c2a8a7072c0b28058a8a30f541194ec99d920c82a27c4a3256d51360f6815893131ce442f48d7842a0b3c3d947b199b2334c3d88cd68917235c24589888eeb072c3ba8138a89701cc17b82cf0f75512617b8328a88f1f943ae51258df20eb4892544581a63ee2351c0c70d45510e95e944183be06fa9cec0f1273950fe01e812aa87b034c107543b8956100c22454398bd244543d7881b0c2550de1fe9306a86b128424d858ea3bf16ec8ef54338e3a0bb2a18c65105d950be0bf942d81d2055aa15c1eb02b150a63ff919ea84f052c0cb4f478dc63d1aa12c0c1224e0172a11c04d1e36096aa10c497098d507e3978848a83b1bdc38b47138766093c1b486cd0da21c4c38e85da9c4f150c71351e389d614fc8f18510a837138422f5419824e388a205c6cf0ac215942059306a82f0de41be81d70275505636986cd0a75234e0939024919f50544698549119d262e4c1898b0a96235aa0ac54f0a9a2602444c8d11111504e331860f21b920ae345882b0b9528e653c83df147150466dc8518a0ab12640ed9054a81f20dc43e540d83b60f849f0c0c909321eea41ec5ad105a20f49f085cca81713643278e5121da3b84047842905e608740125209a4121912a04c04d1a0540ce2409032a80f1cbc38853c38a7e4f0c70f451390521ffc2e9835f0a25501615e8432a807032419284c70ff61f129dcc02b01ca02fc0cf93b900b550060ec8525272d4ffe06b8f0f83de3c3a7c9c4771f254ff62c481cf1df11db6015876ca7f7074409d53f98a1a104a9fbc1651a4d4fd607e911ea7e70b3403c473d8dd61cf47475241835a49029f8c3d503454fbe07184f30a514fb613085eca7d70b6c3dd4dfd8a9237f284fd09f0e0d4fa60b0815f196d4f9e1a0873aa7cb0cf439d5075a0ea01729f1c829108241649f0c593045e4f7e15682eca787408443151b385fa46ca9d9c62527853f260478fc89ee707bc7b951578176455a7a0c0b91e8144a632a93b2a21b03a488650bb816e42ea718c05522511f0e02987c285630ac47185147817e451a860c07121814f7601f8e1aa7b7404421953d985a633ca9ebc2750c0d4f562ec929121d54f4e06d8e88a7a30af41e753cf862242c29e6c06d0296065295cc351069e16ec21e90eb25724d8a9e5c0ad015e19ea9e4c14f073d4f1e1ce827f074547ee9b191faa78b050c1cf53c3866219cc3565185a586009408881a90a0246129e0c0cb01210ace05d82b2a77f0e6413e85db277b1b44364839ca77709bc11653b98f1a1d229dbc1ef07e14ed60a48196a6c310d49b053b38b7e090c2ed5217a42e0b2a9d8c67305954ebe05491eca75b07140e080eb21154eae025812aa7534e0c01253a7804a06a49645185828a03ea27fc6ff09fd2d1e8c28b46a74b078481c53a38aea410a3f5c11f2049108e21187eaa743397410751cf8c9a473a6d4cda91b2d4e7e0f783cca51713449454dad894e160a0d5c1150356070a6d4cda90e4636b28f9c1ab23e50b1e18582c6a1ff13f487f539d83ca05527b8c0351ee14e6e10e82c89a3f0d1c1b54d0783ca03c40a94d0387fa009264ecd1f1a0e32740b28d02a73304ec0068824a72f038c09d4d1f996a32a40b58d1e996b057c0b08cb4a72b190c15a5393873e0e6c9c8c1eb02a94e3e0a8839ea71b4b6c2b2538b863a19fa9c4c34521fd4e1e235848ca70714140d59383270b4c1c2b253838ac206ac0125381834e15823a1c6e10e86387a985d30b1a214dfe1eb8a62a6fb1bf49b186d4a6f70fec9b3537994c60abc56e53779f76063a9bac4f70abd4dce6c18d55059e35da9b8c39f26df03d436a536da6c60e6a8fdc6ff23f54dae2ed86d10b7a16fc1b69369822a00929b3c349069600929b0c42326c14d8e1a793628913011c2445365828606429b1c3510049371e3708dc6a2cf1b848b35361824e4d2a910d22125794d6e0b88e34a6af29841ef8a1ca6a706ac2b2534d94c60f544e7534ba1e20db41a480249e6f427479b533d8dfe14041a886d4a67736e401281170a3538ae37f8e2aa637023c2475319823a0dba988c2090b414c2e69b816119854afe52983df141d4aa607680ef0da94a263709318a4e302ac057820ea4ab078c2c1521d840e4872910c1e3037d481e04181c0a3e714142b051d98e0e3a4c3728b478dc62d1a8ebc9a107be26ba87ad1d72275438e99e8368a13b427429f909d0a9a240a3e8d001111a140c23744cf899e1f426dfcdbf208138261048afb82960eac87144cf869a10cc0d68afb1c120f441e684cf24e1437e2a38926a13b2a742a3890095f706b41e8929915f60b048ec502f965a254c2a08b4a9e6f2aa455b8541121d1f4621987d10e6233d699d86c71e6d1f4681d87d1045210cc67a902f25fa4274104927512f2) (q (ReplayFast.packedGroup 6 0x2140368b9d0056017c3a6879b01fa064435f853701fa526a35fcc9127fa30222a8c44b08a231ea1fcc19501fa07121bdc6d90db60ff421b855b25f506562a880fd1dfe2d44036815d010a12c429b819506f6143428585530056017c3a3874f1cce1ce41fc8c7b17d2112c9cb87cd190e027c0498c711eca42cc649906b18ad0fe6015805f0e8e397c7338e8500a21134228828d052e0a6c5f08c751856305c62680e3272e4fec09e87cd01860dcc10982f901322fc41bb8c6920ea09947468f650b6630fc63e86bf20da190c1fc4553973a11345c9437b8f8200ac36d86dd137e01b407e8eff0aa214dc0ca86db08862d440ae87c100be1d343ef85531452021438388610f961d2471e87471cce5244071813d0f9a0deaa48cbe9052e0d7c5ea47cd83ae4e5a1bdc33f06f6038c08747c180da03f477f85510a6e06545a887cd02ba02145ce8b81089a114414682970536038c5c98b9717122e1c5c687c10ee23d9a3e0c0c904260be436c86db0dba1eac3e0826306ea2e447b28b9f0d0e2c644ee82310649154677f806d02ba021436086c50a76060ca488c65171e318c228802b00be317c3a685870fbe1542a48c50d18ca113462e4eff8db63bfc54e50d581b20bca77fc2090dae2ab42a48ab69d63030c75b4b3583220a7c0c9492da9563b923e6c0850f9a0574036863d166a2e74015805f0e8e399c4968eb10166071c0ef939717d13ac60ae871b0e3e0cc4355831706360c746228c35055231c47d3818317d124b60ae808500da18f45ce802b00be1d3c39c8b350f9a1a0438d871f181224b4059833118ae1aac42f831d18e124b607e81910292526a3e6c63d1e09053638d871f0d523ac477f4085925a1b6436b86dd010a110c3bb814d11fa1f34a4848fd8db21b5c36d8b22829b053430484430eee1b1c38d86d70db61c7c6f48eb106621aac32d8317063a0f2ca4f856711fa2aa436b86dd0a9604244f848fd8db21b5c36d86dd1252239c4a6894712ae23f428585ab0dd21c941a090d4a93f136436292450abd053630484430eee4d44a4f8f05294e52ac36280fd0d8e1b6c36e814d0a6e07a407d92b2829b3c14a5394ab0d821b1436d86dd0a7607940a692b2a9571b0436281e303be14eaa53c43f01654d4638d93511fe6080c2bd910aa6a31c6c2d185a70afa372a3bbc6090db24d442a694a71bd21ddc4a194a98c1e2512a53c54d0a92528c3068938a6a3182436c86db293237a4a52860d26a22c32a52cb0f0a9e248a3e6c7cd13ee182c50154a38a92153449d549f8db21b5c36d8b230dae1b743e691b513e11ddea4c86110c1a1ddaa0bc5490a9a24f2591cb1b165a182c59147cd8db21b5ca48810912a6182c4a347778a9a252a042c92d0886021436b877715aa182436c87cd158e28e63088ad28f9b1b1c38d86db0e3e1b746f483310d560c5c18e83cb0f9a29b41ea89da8f9b152455e477781fa24b45a880850dae28e450e86d70dba27340368085279a182c30487cd0eee2e242f48b9f063a529a3bbc15d0056017c3a687df0aa6142c08187768f9b1c6c36b871f282d1dde0368085279a182c304871b0dae1c7c3bb87cd184e505e18d830d0d562b7a3e6c60904ba17a4154831118cd1dde49693cd0b56527c19f86f100da02149e6860b0b560574304871b0dae1c7c42c87cd2946505c3bb8def1c7a1d347b3805f17262e24225830d062609fc7588b8d17160bb45c382cf1335528e1ed806d02ba17a41ba94a50306528c0e694a7173e38d405f8c890eda112c63e54a78d8e1b5c18b83cb2461528e17a8c0b170a0c4402f94a317f5529617a8beb17020c4402f8bdb29471d3c06094a18e720ca2a4fc33f0de21b0436288590f9a0dec096853b0ace0cfc37886d710b221e470c8ae2a79b1b5c36c8acc96a30eac9e64a398c1218343078a390c121b64363871b0db61c7c36e949913b20cc43558317063a0f2c1ea8a6a947303f403686d90d8e1c6c38f850d0a92527c5a88eb10662112c3558c5d062e0c741d58c69079628e45aa549f8e3608240c885370b450216496843f0109526636c86db293252763078611162d526636c86db16432c643068b20a36f1b0436281490a76078c0c84f058e361c7c27291b6810b01b449680fd291a10fc21d81490c1203f40598f0500da117c0598085291f48740e240858db21b6c0238085086d523690e8190925b1b5c4968ab6966b1c6c38f84d509661aa2599c33104e60aa2496c0fd2932153436c892d166601b4a4d86d9293215345998549166a1844104925e966b082459b4b33925e1844499492da93215342a48609293a2ccc6f4892c9667082430486d90d861b04599860d0402081c59a948d09aa523c9eb80b2a93b152407e900d267e01b4a4dc1bf033206441d59068a9331b6c54e4de98e361c7c6f45497a79e1aa26f4c4e11e8a37a480654958a9a24baa49c10912a5524636b86dd129a04244ff548f8ce64f4aa46c71b0e3e3ac435486712439522e38d84e3041a169aa44c6fd0745428e2d8865d0c1e428a470c3d511c1521e04182f287d70c541f554858db61c82a41d023238d520615f83d0a8ff195412a9142a8fb092ca3dc6550bb547ee8fd8024a79f12d49e7547985460a9403683b8a73f07a49cf547792ea2b441578a5a93f7256c4db82af13f551d60e881c9194151ce06082f7042a) (ReplayFast.packedGroup 6 0x32478b544f859e0c929ffc38b19b545660ee8cd0a29f0e1466d4f7580e6453a765ccd71d1a333a439c26910ee397c001915888ff11fca27466b812617a473987af0fae19ac32194c319c119ae1ed86850bd20be47ba866b093612846718ce703de21cc10b8cd7062a3f549ff8cd1192a3b2c7c1826890e71a142f482f910e60992765c7af1cbe206c3a386171d8205c443a4deb8d0a17a4576807300e2003c66b8ccf1bea0f1c18a8eca95db0be402a8deb064e084410b82cd15da335a7e0c5e91afe3f02a61c1c7298212dca63909319a207240e794c2a98f12ac2f4908119ae085c7398df51cbe0b3c3a38cd3248a11fc66f8fd3192a531614a8cdaa98317a405081c719c612ac20194c519ba53048408cd71ce61ebc3fd887108e211baa62c1db03a6530e673855b199d5306671840309560c7c30485e90142071c17c825d1742530466781c903a207546688ccd19ce14dc2ab943b298605540ac801906e24df413487af08161fec2388870a987034c0c182a8a983156c67381d9039e333466880a9243a52fe8ba8cdaa97b334406f81cd29773dfc66e4d7f8006003c6bf54b980ea125c3af54b788e24912a5ac09303ae333429b939d02ba0604a59cec119293b9e66690971dcd52c6a4d8cdaa95f09fc66d54a1a9421d3aa56c28d19b5526e0e3949b19a23cd40c180f102b2333c0e98cdd294f3dbc84a549b8392073c6678ce7292714dc8345491853e336a2fac3d51d4517c62fa85f0a843020c0e253978a9a153c58648dd8ca20cd446e535795761524550531da0ee0f5c4d752fb942a0f7c52c529392be258c1ef897ca45314bc29a8226a42b19dc1554cb19a9232c40b48d1aa41b4d5c57151d587be295a8dbc581270133f60b4816f02e233f28dacc19182e11e45d14e81817e3a024c5c8cf131546969b19014a2db054487c507787b20f544b15075a31a23d268bd0751a2e11dc671507588f211cc6704e458186391481548f982ca04fa471c8f907aa238a836c49b1e7d41ae02684369d5302dc75447c1808e1b6436d87c0a06311cc81586430fea1fa423247c187fa1f02815c47328413c6e36c86db00363c6a7e0c3070ebd3cfe06190769d333a642634f0789024912782c3d103ce0f2a77fc2050b45374691489c29a1b078c1074c858412403263cc1991f82064261fc27705512c9e25e8594964b13ac29f8510963b0e947114b1788563d22587c0c911ad281e32b872093fb058468649f58df24c724f4c4591189253640d87ae928b334c2e48cde923b091c98c48e58ca240aa46fd29321f5124e249848f081a118481848dd848e0bb2468c40f21f522f649f84bd123122ee36b86db0dba280ca498b2c906337448d648138e361c7c78345b39c8604f22aac9fd13e6183c4fa435d8186030462842679de2181a0cac21304cd04161fd843681ff20a42e94085810a1b6438d819501fe143428585b3021215542a4835d020a24e42a8859e820b0d7407f8085032a143428585b3021215542a48813126e1c6c22185510b3e041449d481381fe02140ca850d0a1616cc08488bb0aa90d7607f8085032a143428585b30212155436c856710260d7445d892e86bb1524084850b0a1a0d7441888bb8dc2144c90648318db2110c4a1435d8db20d7449c86d9242a173c4a2481381fe02140ca850d0a1616cc08485550db224dc4a48443020a253a2aac6d7126a1554221894d1026254c36b86d9128e16ac2e588271062454c4ab48138b0a18f44098c090b1a154464348138c7a3c14a55820e8aab1b5c49f85cf0dae1b644a385b312a6144c42786d7126a24fc4ab844326a215544a682f51026198c39c868b0d1a1fc61ec87dd81920c822d9c6d90dae1b748da85b313d227dc4f885cf0886280c4ff8a070b561d1637486630b961d1441345b38dba1b642a688df11ca238a07fc195010a1b6436b86db0dba03fc46e89d513be27642a789d70b9e110c4f089dd0b66276a07fc0ff0dae1b6c3ee854f15511f760ca87358db6240207fc0ff0db62bfc2218b0f010a1b6c36c8b0d0b561b5c58986e323a916d631e83351e7d03fe0ca80850db21b5c36d85cf01fe24744908929124e110c491892b0b6716ac5f88e9281ff065404286c30d821b5c36d871f02c605b40b780ff16120f6446885b3160618ac6328be918122e7410581df05320a2c14a82ed0c0e11043f845b38db21b6c58086d716120214082c35f1e8d03fe2e780850db21b5c36d844301fe2cbc58e8b2526a22cc47a383d9045e261437186db0e3e0cb417682ad21462caa07fc6db0dae2aa4221810501fe173c04286d90e361b6c74988611b862c9c58b8b19117a22ec9028bf10ace16d42d9859f0e6a15443ee8416964f021436d85cf08862a8c7498869106e1b8436d85ab17e217ac8ff8b2697e321a441b915291cf1b04362858102a214ea2e7c63d1bd10d762d586e30e0e45b4431835d1052173a472c6dd0dae239c221910311c928a610986bf85f209922a9cb9d07f30a5c5c7419580da05740ca80fd032206641d583f90d7e0a5c14d8451010a18ac5f8844d1452154c6008c1718f21f7c0e7914697e31c6c2d380fd03221b6c38f86dd0a1a28a43ef8aff13ae46dc21f83d907aa260453482ed010646923efcc070fbe300a514c6c50a6e41a4a1d85648fbf16242c68c848f83121421b46bf82ba))))) (q (q (q (ReplayFast.packedGroup 6 0x26e4a28ce31d4e19fc04d806919a2025466a8055038e0c14052879b1d7a33340f68ce70b164fac0ff4ebd812a33544a28ce31d4e026c0e383051e2909ae0b38ce4813725146718ea7012a3354038809b199e07940f381e9199a33746738f4304d501a64a28ce31d4e19fc04a8cd5038e01a40ee81e1192a333c7798cdc9d4f030c0638ede8cff178c04a8cd5015e02b47538c9508aa33a42f4867f19d53a9e753809519aa0c141308cdd23364fec75e4ea799ca53e47e680032a01398e33e8cea928b25142298c94928b25142288ce8928b025466a8945017e33440ef81dd03c233346678cdd06ea53e47318ea71bde001ca7fc74d00bd4fee7218ec0a33707840f58cd102ca33327e6c09519aa466c7e68ce6928b25146708075012a33548cd8ce729fe3394a7c8fcd9d821d1c3a58e67217a33740f581e7199a333c292907b27f5251604a8cd5233653fc0e3844b29f2337c760802f0e8e1d243a7878b0fb6205c7e08ceb2a020bfc17c8cd719b225147e65501a9f2025466a8055038e39940388ccf03ca079ca804fc1860e3f024a2c4430bc6112c66f8ce5248a11c426b92112a0a08744a2861524be1062a82c1c7015a0b2c1dd81b1199e15840d186d301ce0f340f58ccca9ff025ca7f874729f23b028cdc09519aa071c0f681ef03c633348cd8cdcaa033b9c66e54ff9cbe1e2c73380a3012a3354a7f85e31ce609941348cd704220044a828ccd06ea33740f081ef19a254046735505838e02b40f28ccf1eaf3d5c16554ff9cce025c04a8cd5038e541466e94ff19ce07b40f18ccd2337466c668550583c207ac0f381ef19a2333483d8ce710aa1274290943b19c153fe04b80a3012a33540e38567093a3384a1d8ee703ca410a974d09719290256a8394f9223602548acc0c501823b7e6688fb5192902560568cdb051609fc64a8cd322b21d3c39c92e919ba025466681df19a2464c7378cd7059a541204accdb05164ba466e82fb192a45643a787391dbe09fc669809519d60c841678dcf19ad4ba69748e671dbe071c0f581e7199a41ec04a813b19d653fc84452e98e8e4564a83432985fa0ca28acc06122353b7ea578cd31dbe446a731c1df03ba33347318cce9dbf3aec64a802d06e2030402d87471cce3af466d838b199a3b7c9749159199d3af60f081eb03ce334475e8cccaa13126476653eb99ca53e464a81c71f6a33440b38ccd19b607941458299052a333c66a8cd919a601c402a8305018a4faaa7ccce5212e05c40ef8cd0812b53e40f08cd1012a0594a83cebb192953e675d8c9529f201c466781dd19a2059497454f9992a337418481c729f2059466d8cd1050a09fc0f18cd919a6339c060802d09423b32a7ccc9519ba0c249748cd103ba078c6678ce70942541c0168cd304fa53e40608cd8aa0f078c67384a10612014c0e38e650182446ea818cd8812b3aec0f78ce70942079c6678c95017e025488d52e9aa064ba275ecebd199d4ba60568cd9192a337417d80bf295e334c97482cd059e335ca82c2230589540e1428cda86531a1419454f980e2071c75cd4f91d71025605780a7192a0254181830905fa335c66e8cd921ee07ac0f381ef19a2333483d8ce702ca09f4669802d00b61d1c73395019e86215288dd0c11e871494672466b8166420418c830f19ae335466c8073042e3d0c060866b223515b6183849509621294255866f19ce338c67080c3297215b426454ff8c06148401194fd89661122a7dc1eb02b553e601694dca9ef12f40fd54f58ff61dfaa79c0d91e3953c61fb8464a9df0c6c2598678a9db11546744fb580d23aee1458cda80d301a4672477b81921a24815406980d2113ca768cd501a612cc7da8cd705fe085ca7780b31e3a078c0f081dd199a339c66e8ccf0a4a0dd475d877aa9df53b466a949119d20c4466c80c90d12531410b82ff19be334c4a28039059e513c8a58236a9db113ca488ce919aa33aca7694c5287153b6a488ce90d0a530aa1cccd3128a50e2891c29b19b53ed625980d321ee0c5c66e80b31e3a0c140f181dd199a339c1ba907b1f6a1df471c915529b53ed67da8ce49e8717a47a18cea8cdb0c4c66b8073061a336418d8ceb00a60bd4064849b0d0e1da43b087d70f1a19b433786430e463384673855b199e41ec1df81a284d7075c029837522461d8c73f87a9002209aa891c00d001e448aa75c073042e446a3bdc26b0ef6444a8fcc68723f153a60e581cd072b33341ca8cdca6df03cc9b754e78a424b82776ceed0b0548a65d08497093233846739229287553960ae81651e53054c6664ea385ee0b3c7948ea2a9c703043a387f31d8205c466890930932161c78b54e18a6e339a769c4991da5537e24d8ce287d70f1c1f554dd99b609fc66954dba98a334a9ccc7f70fe61de49cc54d9839a0bec41254d780e60c043b154d380c6534ca6ac18319b54db63d282689def0be417f8cd91dee335a031c06300d3114c6714063830a052c24b849b19c233ac201943b00d21bf4301806326d9534e0cc838b19aa32540a5815d06e2025c24a8ba103320e3c1c1838719ba3b0497087470bc6397ca2e40698932126c6738ceb00d23dfa838cf0920e153465d08ebf00b6334c013821b005e00947848cdea99f336c1c58ccca99b00b4a6354cb893633aaa64c01104c5531e061805ca987336414c8cda9e2f) (ReplayFast.packedGroup 6 0xf4e13592e8877f35fc43b426b9f6a09ac66840f5814a33340298e7101c200841df8311061a0c3c1858ceb19aa337466b81d700e603d43b18ea719c6114467485e90d6238e4229877d192a425c7df43bf814a333473880e100d202cc78580b501b232546688165039604e43e182b99bde000c83f41a3814a33340708021174207640e581d119ce33446678fb50ab203dc64a85ff0892148484b85b31d810676a818cd48283529c67540f58ef21ea40a08f5b0d6103c61ba8262814b008407880a519d653f40528ceb01ea03cc5d08fae814b02940ce8cd906160c3466b8cd503461e9c15c85e31ce50ae6052819d19b20c3466a805508ce03c466780711ce2068ca7c87611d4e338c1878cdd0616335c1df80f307a602c4010844915d611446738ce90e4617a454341a381e2333c052819d19b20c3c66e830b19ae0efc23380e10f1a068a0cec2b919aa181464a805101e2333c052831919ba0c4c66b915901c209d4a7c819c8c0b03c466780a50572335418c8cdd0626335c1df915911ae0a0466942b9a2b2119c0788ccf00e20ae467384a10c0a32543c885e929d91e468ac913929b5181623380f1199e01c473885f39d9a3f040178ce9089a337a15cd1591ce2006400f80690572126ca7c8ce30bc614dc225845308a2337c64a8ce90d0a3f4ca1c87470e9e397c39c881704d20c943098371059a171c0ac8cdb0762096a15cc05522b2119c05280f1199e01c407a80f31ce200843b38739057233742f98c951f6a334442f86850d0e33a422e8ce28be7119c0788ccf00e239c405280b1004214dc22485e30ebd0ae68ac80b1015237ac67494910571119e05280b1015203c466780f501e6008405081d50392074c6738cd119ba3dfc7da8ceb057332540348ba10cd614dc67485f9089102960788ccf01ea03cc01080691742181466a846701661edc67587ed19c2029466880db29e6336415c81d519ce14dc22494c10bf233a215cc06908ce02cc0528cd121261edc67594f319b21a1c24d80b5057233743028cd501e2333c03885f315d902963f68ce10f6e33aca6b80f1199e07242f9806908ce02cc05a860519aa01540388e7101c2007c05287911eea3d5c66b45f38fda33843db8ceb0c0a33540788ccf00e203cc73885e30bd250ec6748aeb089a114422a8ce519ce337c67185f319291fb623080f101ea15923dbc4670572337407a80f317423ebc9c544678c0a33543db91af19ae125415c8cdd00aa03c466780711ce212c425584b319ce338467581d51fb2190c3b487470fda119a3dbcea70f6d46be15c8cdd235e336c1c3949aa35f03c466780711ce212543028cd500aa02943c880e1003e0b2c1dd91af0962339a233c49508ce0fdc66f844f192a4fac76042b9857203d40798ba11f5e008415c80f129fb541482194fcaa0b14dca7e42b980d20ae4a80c0b51d4e02cc3dbc4a519c50ae667580f1199e074c3028cd500aa01c473887b729f2029440882b90ae7148429b857319cd0ae60788ccf00e239c40e9860519aa0154a7c87690fda0ae42f48ce928761144670844d19c6118c66f54f981e603c4250849f19ce3384575943a8f6f178c67582b981e2333c0e983db0c0a33540798e71003e52fc66b8217077e1edc15c864319c23dd4a6bc02100d2125424d846f099a338a3dbc0e10f6e1e440d154bf879a0b2a302d3ff0c0952f60168ecc8c0b03d4079801f174209ec2ffc5ff0c0a1b52a2ec0d71dc939c6a2e8e7119d60bf488d4e71896639c2a53c603067219e2738d45d05ea39c2a2ec2f5003e01a466a830705f20bfc6758cd919ae51741628e510cf5517666a8307096633aa77bc30719d601a42548ef6a7d705740348ce5212e05c466d8cd1070e529c0ac539583b6526c1c38cdca337161c24c87fb10323c5c674844d19be466c2b74815992a161c24c8ea7272a33649f58ce9089a337c75b919b0e8e20542b753eb9d4e3b0425584991d4e1d443fd84c90d021a0c6ed8ceaa72b32542c384991d4e4e5466f844d19d23b047688f16a72b3254028858709323a9c0178eb7272a3cfc3a58cdd23361a0434394d719d6464466b519b8b0e3a9c0ec81d5039e076c6668ccf19a2337407893eb1d6e1d443fd8ebd095642cc66c919b08864e529f5c15d297d4e56255802f0b0e126479f86810d0e3d34675519b80d253540aa45f380a2161c24c8ea700d22e843b188250e961fcc75b8ebd02ba425c20184ab26721484224919b02b217cc00c850526f9466e02885871d4e01a43b193390e96149475b8ccd02ba05523ebc1cf1da515b62f4830704ca1ebc3fd87d70ad941ee24d8f1319c541b60b281cb000a01627e6c49b06121d8a78ac8191de7163476f8ce70932073c4338f170d0e33a467585f7287614842b74edf99be163477984551dbe3254675802f02e21a1c8364ef38b1a3a9c6748689296e132a76fc58d03e63a9c25b831f08aa113464a8cdf02e23adc3a6879b297a07fa75ecea7096e338468b849709893a26259806906223c2a4a2c3111d111dd605f867f82e2016a0e3c3032729026e24d81cb00a63a9c2c686832732132204ac37523025172034cce5012a33544a28ce300d2126467381ef19ba07b4666837503c633440f4907b1d4e16340b3877480d325146718ea700d2334404d8cdd03d6079c0f78ccd20f6339c1358e9b19c9)) (q (ReplayFast.packedGroup 6 0xbc72288710d02398a2f9c1711f8915ce8918ce88ae3456466c8ea719c601a402b8f13028332548ac8cd9061a33541888ceb0bd20c2c66b8e730f5620441878cdd017e33440a094d507d7026c034857302a90506666909722b233641868cd5061e33741ba831119d617a41858cd71ce6397c3a387ab1bde024c7d28138814b01446db867719ae334c0398301005a399204bc4510896337c64a8051013601a466a8ef7012e33840528ceb027a33641548fd30e8e397c1f58cdd02823344a2f8cd71df60dc41ba8f35199905068ac8051013601a40e681411dce339c29b8fc287d701a409e8cd922b2129418e93d3016613346e58cd109ca05046738f770886431a0a0c1cf217d029604b8ce100ea335477b8c950896337c22884a5096e01a424f80a501663c4c05a9093055217cc66881cd039e072c0e48cdd19ce33346678387292502966748cd50bd2127c1fb8075192a01a4054866b19ba029466b830b19b20aa48ac8fd30be61d1c0eb8e5f199a09a41b8949a814b39cc3d387e910b9025e66a8c950896337c0178ce508a233a404d8069014a33ac2f4814101520fac66c830b061e335c66e8e730f56397c40887470eea017402f8cd10126025c0ae90971f2e05541078ce70a421614391857087d733a464a91591fa61d3c39c8328828301a40a040a5880601a40a08c950896337c034813d19b23f4c3a38e5f0e96456418e831719ba335c0398e731df6178c1ba8ccd2a0a339c85e8c95012e112c66f802f00ba1d343cd87471cbe0284051845119ca026c03484a119d604f405294af19aa0aa41f5831d062e337466b8ee71df60dc479a815319a205742d9c58903fd0fae034849d19c205062669244814b04f422884a5054a0c6c30180a5016504f606e894481f344fc66a40f58f321d2c3ba40a589ca19f204dc0a5199a014c7388ba1013604f407a8cd50c0617ec6758ce901f2333c03881d102821d9c39c9503065233620a0c09b01ea335413a80692a0103e607b80f90bfd03d60a08c950136178c07a8371014a33341ba83eb19ba024c0e8812f199e3a3466b8f511ce50fae0528ccd01ea0dd466e8e710136178c09e8141192a0fac1b880690bfa33647898ce31d4e3dd42d98cd68bfb050464a813d0136178c73891591afe1d7a2d9ce8d199e01c43af43eb861e0c5466c8cd722b23dd20a0c0f5014a33341f583d300d2026c09e80a5199a3ed466881cb028251746718ea70bc62e8466d8299052a0a7c66c8cd319d244e46f5807119d6333c30085fd1c2505062f1830f04ea0c5466c8cd519ae4564a75413d827a325407a80a5199a05041f5ccdd06ea0f4e75d8cd4828304f464a849500d201ac059831d19d6114ca6f413d814a425c09e80971d8104f607a8371014a333409e8ce3092e126c24c8ce119d6339c0a08cd506ea0ae67b28cdc827b125407080a1014a33343a38e670276148407a806908a23394674852519ce04f466c82b909c6160a15cc74f0e721d1c72f8097092a026c15c8cd50c060ca467542b98136178c07a80a5199a01a41ba8e7319ba420466b413d814a333403483d28137029466680e1004204f422485210136338c2298c95212e0ae405080970276390c30242b9804204f404d8ce308a632542258cdf005e029484b84490a42333407082b919ce076409d8def29fd0ae604d8ce3027a03d40528ccd00d20ae466c83d39e22037466e8ef106ea335215cc13d0136338c2298c9508a233a40528ccd00d2456415c81cb03ae334466e90931efe19ac675409b827a03d41b880a5199a12dc75383d319ce026c64a90970b6602840e581d703a2334466e8ccf216633641f58cd70f22113466f8eb70ea21fec3db84c70ab6345a3dbc6810d0e3ddc67547af805e39142ad8ce08f2332547538ce91d821d3c39c94488b67008409e8449014a026c64a90971d4e148466680e104d74fec09d409b804204f42248ce50a4202946668e7101c23ed422a844f04d633446748cdf0396163404d813b19d61dfc74487fb103233647798ebc87a73a9c25b8021027a11242808521014a33340298e7101c2159c0ec8499057232547da845504d633446748ce50a761684735939910ce162437b88ad0c1e230a15cc021027a112429080a5199a39c407083d302760ae473543d3814a425a09ec0a5199a39c40708495096212ac2528ce719c2338c0ec80751d4e04f473581a387a6333209ec0a5199a12c47a18ce681eb02946668e7101c203d424a84b1095612946738ce119c6076403a8ea71e8639fa07ac0a5027a37bc3a685b3192a068c66a80f519b2425c358477d9fa6337a358d1591d81181622590971d6e337a0a0c0a5003e126c24c8ceb19ce42241a8855b0aae03ea07ac06901ea0c34778907b0281068e2d98c95027a37bc3a6877d1c7239c423381a319b2025c07a45b3827a1dfc3fd8fb508a6113c6688ce319be33942c68ebd1e2a336407a8e892995068e73881a300b9119e7e881a3800e098a09ec0a5199a00840348ba10b6633742338093014207640e581d119ce33446678fb501ee03e464a81a319aa04f422486051f5e338c8498ceb08a219ac674413d814a33340708521212e04f2302c0f519b239c40108069174211242f18faf04d233ac3d786870ff63bb20d1c0930345119e0528ccd01c2119a2d9c0a5199a03840eb84678272) (q (ReplayFast.packedGroup 6 0x1a1c8408cd705f245641e9874f0e72513c66d829719a5001e099827919c60e540a0809d19aa0be40318c95013601a40ad815506e205741e987471cbe3bec131826919ae001c2f1943b1ec202cc6708cdf062e119467543d380c6325435881408267110c1e98cdd0ae209e4671839500c632540a0809d19aa4564034877d199a07646738f7f19ca425c675866b1d8233a422681328efb0f4c66e852104f2338c1ca809d19aa05048ac8063192a14dc6728ce727d6161c40a875f19c21fdc262867721490f4e2b881d703b60f4a2b8c27919c60e540a0809d19aa0be40318c9522b201a43be8cd70ae2337c017847f1d9a1d3c03a873919c212ac0598317236633aa2b8c77d19ae0e540a0809d19aa0be40318c9522b2014403485710ec601d467084ab01660c5c67587a50bc635fa3d2c09d19aa113445685e919d11df61ca8141013a335417c8063192a456402880730ec615c60318c95028202743af8cd488ff00bca634279872a050404e8cd505f2018c64a915900a201a4252857101660c5c66b807304f21d8c3a5847e84f315c4252806901660c7466e831719ae027466a81db03a6073413c8ce7199e334477d87a5296915ce0e58cd08ae333ac0a0809d19aa018c64a915908a21d7c67487bf06510e560a0809d19aa0be40318c9522b201a424a83950c02425c66e908119ae15c4671857319d6112c66f802f00b611443a38ce91cbe19b62f48e728ae315c46738141013a335417c915900c632541ca860119ba126c7bf8cea8ae715c46738141013a335417c915900c632541ca8601297515c60a0809d19aa0be48ac8063192a0e543008cdd00d21264250849d19c633ac670831d1cd90e560318c950282027466a809b00d20e540a9815506e214dc6738499094212746718ceb19c239b418b8cd71df6397c3a3847f9fa6112c66f43958142018c64a8141013a33548ac809b00d20574a69815b0a6e3394673875f0f32336c0c185b319a104be1b8809b00d205740978f2884f3075c6668371296102761ca831b19d6050423f8ce30d0e126c1898cd700e60c6466e82f522b2018c64a809b00d215c4669821b013a339c05285e3088609e40ad8ccd03ae19b204ec063192a014404d81db2a12209401387f3013915c601682cf1d92017223fc3950626335c18d8ceb028245640318c95295a33a434294af19a639ec3d186430f7e33843a5847f0ef90e561ca8ce300d23b92223c57319b50e560a0831f00d252b467480b3072a018c64a814122b2026c0348603096212ac2238ceb19ce338413b827102b615c43f447a385ee513a2b9d3950ae30764666414199b205042b94465896e345c72283f7298e19743a387d908c915b6a728cd0846f3e3ca63419d842600b4a6382370f461d3a0a0c19d028201a42f48f0119d50fae0168e68828306743d88ceb00c601a42b68ef50166335c0a0830f1ce633743d58e5f10221d1c0318c951d8205741f590968adb0c1c0318c9500d202c42b88f13096212ac6718ce719c21a0ca5c856d03aa076c10b8ccf19ba335c1e390ad0426334a2b8c0630ae232523d8c0691e010f4ea708ccc813b00941fd840319be40ac6704063a986531404e8ceb00c6338c06b8069094a02cc66983d3292233a434282f522b23ed466885e9042609946fa87a9059e1efc66b885f062a337204ed49100c6338c06b8069094a02cc8ac831f01360c6c18b831d19aa335c66e94c519a60a8c3d888d705620dc41ba8ccd030a054a031c3d3292233a43448fb519a2026c034809d199a1fb43fc87c50ff63c5c4338ce70a6e056c03181548ff33ed4668809b10be337466d81851d0d02763f68ce5013a3ed466881cb05f20154a488ce90d1245647698ce700d6113c422849b092e33ac6708f7f1dbe33744c487f8908b0be402a8ddc813b3ed466881cb05f201548ac949119d201d404e800f19c2100c2558ce502ce3c5c3fb93990f5214847ac82648fdb3ed4668858d19c90e5666c868922b212cc2558ceb19c20e5410d822319a6423c66b4395895633842588ce7096633ac8ac809b04f60e543f49506872b07640ed83948fd3014403a82fd092a47e476690a5004e17f61fd8024814b540c258805100d233642fe84490a6e333484b86b10e961fa405280b28fd33a9c18c83130636337466b8ceb03ae01cc7e645fd87f6337c017840319c212c4753805d1c8a1a243438ce919d60c6c2fe47c38f8653a41b88cd922b2026c66d838b071a0e0466694d120da434a3e1c165299d02963e1809b00d2336466d80a502ba3c7c84b40a584fe334c3a787390e8e3a1404d87e919ba1fb4666838b108a02940e68cd08fdb1d1c74287e919ba09fc669874f0e72399c0558ba103ae02941b8838d0702539c09f40a5816a02a4052827b1b6e48a466b9093232633423f4c0a904fe334c034838504f636dc1088ea319ad1f0ea6e802d0f2302d402e475f85f2456404d80690e961ea4760846702ba425c1b881528cef3c5c2268ce88c0b33a42fb8cea8267337c01784b700ae1edc7228ce108be00263a887471cce0be48ac8069287611342908cdf2336339c29b8ccd0c0233743db800902663e0c85c413383a21ebc6674009805e1d1c72f874905f245640288315063a335c67580731df6126c41280090266458a300cccd03ae3b9a2fec7510ff6125c2268cdf214a) (ReplayFast.packedGroup 6 0x14a44d985670356157c9c0846108d211ac393940b0cbe29fa131c13f14e906561ef83430262151c3a1415b87ae0b341da8a5682a714fc92341418dfa284a09fd001210e4e7c96d413983de160a097c4210a3903e632b8432814b195c98d409d8da21b241cd409b8caa092c8ef40998932076c4124097863a41ca034c8e912220f7c47a406386223eca007c481205200749264009818e3e6a003c00719aa540c034400799b6003c1828cdd060e33ac0038ef719c600246668063192a025c66881650146027c05a809919a600b475f874d0ea21e6c3fd809b1eca339c2c5886729ee3a5a04dc00f001233340318c95012e33440b28007016a02646698ebf0e8e397c733830519ba027c0558ba106e20e241bf813f032a14842f192e08133003c17c828f19b1025e00380d900d3336400782fb19ba0bdc66b82fd19d60be466a914f1b9d003e0048007016a018c64a800f013601a48498499093602646738ceb19aa180415c406980c6027400380df19a2025ca6e8009199a018c64a8165013a336404d8007016a02a40348ebf0e8e1d3c7428739014a335c8c9812f19b902963a78739013a336404d80071b6e373c2fd8ceb19d21a1442f8f6f19b9027604d800f014200246668007016a02a40318c9500d2037406c907b19c633446758499013205946738cd51eca44fc66e409b801e0dc404d8cd5014200246668007016a018c64a90970f59026e0038063192a0264671909301ba1f0c668409980c6325424c849b19ce33ac30180a4801f02740048ccd013615cc04d80f9001e335404c8391000e424c0048ccd03b2339c0e88ccf00c632545d080a50ab217fa04cc00701360e343a38e85001233340e88ccf01f2003c66a809902a6336405480691d1a335ca6e812f842a3a8a04dc0f9001e335404c8007016a018c75c8c94813300246668007016a02a40318c9500d201cc03880990006003466b8ccf00b60f1c3a38e6707ea04e2007c063192a01a404d8cd30426001c05a80a901f205043a38e5f04c60dc40078e8502b633647518cd704ca002466683811d1a38c40e88cce801f026c669821302821d1c72f826301f2001c05a8063192a0144097800f1049050604d8cd300c632540168278813700240318c95212e026a007c07300e2003c66b8ccf22ca098a04dc15b19b203e41c08141071a1d1c72f8007001233340e58cd12126076467381d1199e03e40558063192a026c5d08559071e337c3d786890d0e18143db438f809a0fec01282110442099429a85e31ec10e3600380b500c652ca0a0c141000d0e060048ccd000e02d40318c9500e601c404c8cd7199e45943d6415b81f200246668007016a018c64a80d919a2072c3d6837102a601cc0388eca82a70024666800701b233440e58141816a018c64a80511d8d03e60048ccd000e02d40318c9519ba075c0a08cd901b233440b280f92236050600380b500c632540288009199a33740eb81530ec61ea44128747028233541ba8466828305040048ccd19ba075c0318c9500a2001c05a8153104a1d1c0ad8cdf0702009c0168cd30436026c2fe43818012333466e81d700c632540288007016a054c41287470701056e0318c95005e001c05a8063192a026c034847f00b6424c2b641538012337400380b500c632540a9860119a9054e0038cdd02a633448498063192a000c05a8cdb051a33a434494a100b9054e0318c950006002466681651f89050666e814119aa054c0ad8cdf013601cc66b822300ea3384003940919a600341b88009199a075c05a8063192a425c0d1438180c6325413cc791000d068e09c8e431d7d056e0a9800d00060dc40048ccd03ae001c05a8063192a056c66c80d919a20594869805a82b7054c03a8ce100e6335c0068371001233340038063192a056c8498e9d19a1056e00380b519b6056c3a787510e721fec1468ce90d12131c1928471059a11f20adc06308fe32520a9c009199a075c00380b500c6325402888250e8e1e540ad815308fe337a0adc009199a075c0038063192a424c7408cd082a7002466681d700c6325400380b501362e8466d8381071a054ca5e8cd282a7086c83841418012333466e81d7000e02d40318c95227e02760d18009800e018c64a800901b2334404e817119c90276003800901b2334406e8ce3013a018c64a853719ca339c0e78e348013027429b8ce719ca018c64a8cd90282335400380b50ebe1e643fb815319c612642c384c5099219dc78b90a50d0e337c6748ce119d611fc2fb800882a7027429b8ce719ca018c64a8007016a036c6688171039e16ca0a0c09b00d205049ff81528283336404e80070152018c64a80691742052c29985390a6e33941138ce704f642242f185fb19d633a425082fd29c61a143f3866f0e460fcc66e409d813601a40ad815529a605741b88007016a02ac0318c9517420274671909301ba33440cc8cd907160e1c1c7838319aa337497082f9039a178c439409d813601a40ad815529a60dc400380b50156018c64a8ba1013a336406c8cd103320a141c3838f0706335466e92e1060a07342f183be8267150c2a48a9c813b018c25b809b00d20554003831f29aa037a003c571000e12c42238ce6800f018c64a8007212e018c64a8141013a33542b88007199a075c66e839500d207646738f7f19d619ac674827919c6)))) (q (q (ReplayFast.packedGroup 6 0xf4e3ff83d29ddb1c1c4318841158a0b3c323420d8dc6197488880df1e8e2b1443488d70e7e032434540df8dc6428a033c067041a037a17fcdbd16ae2d2c29e8b2c856b0dd473782fb19b61efa10bc21705fe0ad2773c2e328f109ae0b4826a9a9f05a46a749fd93fa32fa772c53f21bd3b7e257846e9db3075c1ba918101e13b4e0388eee9cb301c472c4ecb8a4a3372764c0c1224e3f4a322c4730c8928de9098fe325a106f608881bc944713f429d48ed944628dc479853f11d928de2a0854d146d288e4758a230a8e28ba6d9c49b23f1361e6d986851b0d2d665ba8b7b0c162da2598cb310a962d624cdc3ed258640e24cac9951336182c4c74ec7805602fc0b5805a9d7f01cc17b87629d7b1c744644937928a24da751c6550c5e3a8c89490ea9d771b4c27c84fb26b23fc275cc40f24a6108275bc6cd0da2181a75ac4bd0d1d34060a583ab202915f62be916c9937326c0b48d00992f059c64b4ea787e20c3c91d4ea38bb23fdc12b85e09d3b44a49274d35a6c634d2730c23b23e1357610a82131ab934d637f8e61234934c605f8ffc9a4b34d469285c91a6102560eb80949d37370c85a4d099a124fa46904e8996ae152c5964e87954619945524e8185160e8a180c3050602356a73fc32d1e0539ee318824b25e139c697d8ace88bb1aac22e86ae9cdb03cca7d4e6b8da21b3436990cd1d2a3b643034a7793ca0f5453b4e69a5121bcc5274cdf8392337a3d5c1c90f55399601780f481e30c1407848f9839623e2731c6eb24dd39260f18f969aff007c6bf44cf8b8e133a114c5c704510ace0e982b2950f195c5434e458c0653ba71fc2cd2639018e06e8062923b0ec448e48fda93223f271cc02927ed06060c094449c6b0c3c7244e31894640ca70dc4af2379384e0b194009bfb18f49a14b478e062d1a31cc64f0c7137ee27a946a8e2718d4389496581b625926fac35325ad37ae1a893709bbb126c9a343ef8dea0fba6e7c1e322f135fe00c93829aa70d1c8714d1780323cf265ac163196933ae36e9388968f1b845a34ce98a924cfa673c655247d33961a7929a8c731cb431c4ce3a42a0aa2670c0491c35337e05c81fa99bb0744a2c4cdb8ef21ea4a648fbe99b3079c8404cd782ce3a6a66ac125022e1702669c73124c9334620785492905333e946888c999b047c8094cc789d63fd2658c31f096e1a3a652c56b2241325632894849743281c2194b6d82622db25bbc4eb0dca15243848dfd10c6218443587ff1012208c5928df90a524fbc2c780370396057c08680c70ede3cba5b8cf6108bd2db61ef83430e792bfe07e901895db195c81648e18c162382575c3431c29121e243930688fb18dc23e4ac5a1421c1a543c42714ff18dc8e54a75a75a0bca4d9c88f0ead26261db871893031b6489749658952025a241c5470905231e4638b24928b25145b8866516ed251632f866316d924de5ba8b7b0cba2de2494c1ad25dd170e2e182ca923f109c80e48f79616153449b48e18b564814a0791528753197c1d490fa8713198c1c448c3a92e1aca456c0d9041d21fe37b931290ef06b494c48738c9a176a438cd451a52059465e4845863209ea415c5ab084120561178e8a9023047480747f9868621623f6c0350826511c03d47e98a9e387a3f3c46126e91f4e04e86068f87150c8a847b79aa2354c1ba8d248f630c740f781c1035a0fc23d7c1cb03f51a6e34d86950e411eb60b68f668f5705ac9dc47a58da20d441a790eb22611e4621394668efb43e40a790a88ebf048c08a85c08e870d9c84547238cbe164a07ac0f527f91b7e0b686a31c7e3d9a358c0e50ed919de0248045038519be07792228cd73c649c583ca8c0b3fdc12a815a8c0315e49c045ff87624c622fec6eb24de450482f887f02be44d22d9cff70bb916be25e868a8ae720a43e490fd0b9915c63279010877f048c1df456d8ca2092490f45398246406a23ed3d525223fdc87592e688cb051c1a69202888f43642ee4421881e172a208c5bb0c3a4c521fac3350ca23d121e9c6b70a210f061239460877f094c80d4391a2de0e442a6854f15fd0ed6a5194a4872b12b48574391a2de2ce48b7854b16110e3e1c7893f125214f449a438f871e4cfc48f438f8a92470a1c6ccc719961c8c66143898c1616ac4154381994a32c21bfc34b022a407a1bcc34d027d06ae212851e82b719542ef41418d9637ea09ac6cb0d9a1bec09f81350df6050453a9045024e056a0a0ca57026a050456286cb032a3fbc0d542638ede043a0d5c51b024e238209ac6fb0d9a1b2c09a81ab027e2aec1318a6907ae26041ea947f13ad098e36586cd0df62b140a08263027e14fc70f88611b860de48ea8e1886f3159c365855f026a2aec21e8441242211ba0d5c1350c3a2aea0adc3d513c504d637d813510c62ab436f8709026f14fc54f413582822b1436f87d30ffe056c54f81ab06860f7c131853f09d6065470f87431b8e21644308137026a16b42d787cb06f20c1c1ea8b2527861044086876b1d0a1e2c15a819f07810ae60738eb484c71bec55641ab953e098c0d54279881a11847e4426382821bec36686cb04c614fc275813f14fa16b47fd9047136506ae37d815b153e21043ff86cd0d96098c0a981ab076a25920d5c4eb158a1bec99f8e1f10c220240a086df0d9a1b2c09f8a6511ee023c0988fe714fa) (ReplayFast.packedGroup 6 0x1c7c38d86b282530d141c3815501d20daa08cc129023114b62c181e90ac9137681981c487e31cc4304864f09ba334c46190de866f0134975418f888606f4220818f09c24ecc0f5426991ee14fc2a3892a83d73fcc806418f84d206f40c7833703d60fc44e141eb84ee1bf43048345074a37b41cf81eb07350fc613b860913824b3c1f8433784d22a044e74269831e09a419b852d155e240c5568ab3153a153c3f387e88a5b0cdc0c782690a5a2aec4828abf153e151c7a387e790c6210466a865b22ce1c9c2b387e68a5b182413b854307e10cde21e818f06b21c0c1348aab15ba244455c8acf0b5a0cdc431884119aa37c432d8647055a4d34293c1ad07a10fc670f88611012370c3708e271cc615ac1ed865b1d6e5224096852c84d30fc413483a51382270c7b489ce87e3063c67481bd0dfa09dc2938b331e760fa41f383db07e12cce7fc88a307aa23d2293c91111462ae21f8cdc70cb637f41ccc441016507ae0f58e5307e230fc22993b2831f063c0de4269950206f40c782770c12149c67482770bc61a041b88d69223a0b3419a8d8105f209a46f98322831f10f413b8609075601b45998c3f066a0ce40c783988a4f27044e18527139d063e37e84331c6a0fc40a3839f031e046c9b1511da4ee49cc13b852708663fe61ea8a5487330eac13b83990882449a4c6c1ef016506f64c6844303793cf63068ad2837b06f44c6ca39131910966e5845e837b26343088ab5037a26343088a811396263430884250a8e2432212c4250c2224344518aa6837b3cf44c681bd1473183451c4f698ad62dda293c4eb0ad6150c37e85269be31b4c9b1893d885a3fe2293c5270da202741cf83db025a51ba293c6e10dfa181c32d85271be244ea0ded143037a2a044c686110fa6387c4308dc3127a335432d8ac11cc62ad266ac2770dfa18243038b378d9e335428d493d931a18444e5898d0c221f4c70f88630ffe2b044868ab5223a2a9a3e9c7d3166e151c49e47d38a9e150c49941bd931a18448a18703075618240368c3f04ee1f4c15391830dfa3da421e8e611bbe453c17f8433154e387c4308809075609dc0de8399025a462455a514f823e07128a1c98d0c222b82672ca5f07aa272a4c6cacb19ca110c4c65141883a14627d5cfab0049046608c8024a27f169c2d185791b9544e62a3853f12411f4e37e830f06221f4a7b4c351278926364c68acb19cb183c5634425884a107481a498d931a10f455084258db613dc2128ce5259526364c6854d150227144518aae9e770d3479d83cc931b26344838f3d8756082413b86fd0c1210f40368199032e0a9c08d8111028e4d8c2e080251dfa181c10e831d037a06b47c0498d931a2aea79dd39d07452a0637e83a7068a3cf41d2827707360e7c2219390884b1b6c27b8ce50a3a10b4212841d275117961a086e309d62a04096818f01fa415c3fe8dc327ce179489d4a81a28214a42f28f3a931b2b2c89c860f163a0f04a308f69087a26341eb8433150144e689c8ea4a25f397452c4ea5a25e29620dec2770c1210f40368c3f037a0a9a72ec3d712e506f672e830f1c6a3a9419d9183037a398289cc60f158e44fc1d58277069a44e41ed83cd2912110c9ce513f8c1e2b1c92c83db2273110c89acacf1c4e2aba6f6cded07821b741a686fd04ee0e7c68b8fab1a8144c65649041159d44be1ea89c49bd737ac9c95127828e02ca891c8611b86218c420872326564102890cb0f0d15446e22292a2a1fb06b41a38f8f077e07bc81c50d986964362871c5751445437e39884dd0b4d436610481c522e615c4a3693c126ee47d2855c08f03811cf6098873c84a708bc1294fc18d12367a6a1cd37198605946a54d199faa230a64acc950865094e20690aa848314747e084fb09f2094c1208024995f077c0ac4ca3994632bc6a181691a3132be6518caea1a7191487d4cb199623b82863c271223142e668394428f87049c58e45599fde047c10485a30ab206fa3a0d11d0e821f0a857d173045142b6372853f1fbd42a650384cea14b158c281924ca14708bc86d50a1870e50aa839c61120e5425e08e9060a1271ae4210482f86b6216235bc40f19a21ad435b882f0b95423e93d91c6a1131534839507f845e17fa83dc657011e0bc2839d27b241541c69209086a0db1b4c843505f819e0cea1dfc3bf208b222c80082bf1e01068e06081a2a067048c9b443379b822b8a197c08f15da0cbc19b9061038647442688469014922fe39888bea05b03a40aa502ba6de0552809c4eb0ff1403e0938fc19f823fc27f1c1271fe21b4c28d4fc58a8237e27e1ce5f0e8e3f42562c60f15893f06369851c9f6b091c7f84fb3824e147a562c6e30cba2b127d2c65522d1390e7218cdc9f37047468f4f97839e07ea7c7c34726bd3e0e3a08b249eeb049c28e86d306d53d6e07e8b249eb312dc84f4f578cba1a2a7a8c5ab0c16172a7a3c5471c3d0f2636a83c928a93d0e319842b0e221c7481e4d9d8c664bd431987110d921772322c65d0c8a1a2a6bccda71b3a190c6bc4f3d80422c747b494609e5f1c7c38d86a89b1b1a0c3448d8c9e533a541764f1f8e36167a677c653228513fe037807519dd0e4627f91fa871f0e441c744178a1a00dc20b4f158daa3c062828f009e0708240df4f018a06009277bc1cb0d453bce24d868709913bbe2d381e30b3d)) (q (ReplayFast.packedGroup 6 0x43642ff45dd82121534384899710c617243ff912a8bab170430343f193c62c944eb423f85560e141524119849e0462096c23f025a10ac30483f08b7f1b6487f85bf27510fc628c92a111a908fe09684d107e2183c2ea823f138d0fc609684d107e217544e5423f847e0fc42ee812c8bab1f0c2ea860f047e04b42f289230c1e2a8a491c15d0ba22d1c38488630ffe0f64895919f081a261c402c65514fd17962f287c38baa183c11f83f1025a1f0c2ee8aa28f87175411f860f07e204b430485dd168e24241d58ab10a7e3f7c43d92970caa092c23e855902864efc56883db20822b5a2eed2b10c121bf413b84b319764ae477e89228bab0fc409686090baa1f0c402854d07b20f542ee8ad2900b0fc455347c38baa17960ae823f07e204b436c85bb04ee4ac404d84b30f860d3483b45d587e20f642f285d5154d17961f8812d121a01b44bc8655041204dc23e45d587e208fc5a6812d1b7a2b8430485d50caa51f423e890d075601b40a193bd15822ad41ed85e48a671c742d3423f847e04b429984468ca70d3483345dd8dc61c244308dc310c621043ff81092256265c206822f0bc2177432a86d1133a266483389688a671bfc329847d029e438a223d2451f7908fe09683f1088608fc127824b088e14cc3078804888f04b411f824b07e2110c2ea860f12cd08fe0968443088e2574307823f28c218243c885bd100a19546bf847c900b256c1eb8433136d08fe09684430c122574307823f076a259c32a85e1081a2424551912b100a21ac70f8ad692cf0f641ea843312cd2576a30812d12ba195423e86090f22111c2de8d7e92bb0fc42ea853392ba10cc1eb89b8888f04b436c86090dfe1774217841f26c61b54299844693cf505c588854f124d17561ec83d5086625a2223c12d0c12177436c933d21d609bc37f842f083e4d8c22383a2847f052c1d586ff025a1b6430489e704a208fc0368b51032e19bc29d843b26c634d487f8fd50baa117a4f3c3ab0c1201b415382731b01274e128823f0049265e38488630ffe1f249078360924716ec37e86d90c0e11043e1491f81de4eaa46ac5dd0d9e1462223c42f0c1243ac7fb9129045a10cc71941198c12177422385bd0b7e0462406c6551d391f0e37e93cb197640aca4447a58e6626023c2c6d92021156603683ab05550fc609683f10c9a11f426fc0211afd13461279460826f04449b24133826604dc55643f18c121e9432684272422247c3c884d90d9211f4246845f052a0a049e4943a86833304687816b1a9106f626f84d10165063e4b2819082e7382c954412d825a0fc43e18341037a18241fa9266825b0d041f881bd031e1f0c09686db0ab218344848ab1138e151c1ea90af14b504b60de834107e215643e1860d0db61cc40c786090dfe13d46fd900b1e9215f407e811707ea13842cf900d083a159c2bd81f3041606d46f8933b19c23c3413784db0d5a0a9432d8f7f00ae0e8c0968173132e0f645004173a276235443d878502e51566398855887e306f41a0818f0c120fd41f889e7159e2b1c5508973155e499c1a290ad1592210c43d90671019200e89c9495160117464e98b030a8e248a1f8c3f1037a063c1a089e7190a18343818aa31e6e24245498ab11146103c0a989c710060e941a28369105a08bc2e88ad087e306f41f8834093cf138439885750b3d274e2a6853f126125d627087311ffe3d84258859e91f7271c410c3d514b5207e4e989e7254a276a3f4c97507ae296a1a0c7e9157636a41a087e9037a207c79d9134903f1b6c37f88fa8e530f5452c43418fd22aec3f48acf06821fa46f693331b12241c5508aaf0e8227141d283c10e5244ba406c3d714b10d063f48acf06821fa46f693331b120eac3718aa1155e01b479d85e48e5313ac2b586e31a3e03f482d90568bcb15ac2758729209a414407e812d22650d061d58ded1b121fa45678a5902662a84557806d06820e9c4e2434189d615ac37185e5068207cc2c8881f1042216440690d09bdb1fa455d87e91c6a37b49cb8e5c9bdb36a46c486e30fd22b3c38488611bda452271acda9031e38d40de4f47927239762a489209b531fa452c83d5138a0f0472e4d898fd2063c56347e9831e18343f48ad691f713d464a871d20163d2449e8117083a4cec67084332196433447d47e98c1a063c55e8da90c1a063c3f48aa31b122ac47138f3b87b645226c4c18f0c1a06f437f8d890f86271a6c4c60d09ea1b6c1ec8c9512ea1c7428d8f49127a0cd408b841d2676338486682ec8fd3063c3068d89121236a43f48ab10e82271c1d28d1f01fa4134729c3db1f1d1fa61a687e910c24d7c6f6d0a71b860f6c8044da98c1a063c52d83d5138e0f041eb89749b133624306818f15ad36260de818f1b1238d43068da91bda362271ac34d0756401c21f88c31be71e4c6fe4ded8dc20d34306818f037a2af46f68ab1074e271c2b586e10c1a18241ec8fdf12ea208443d83350b1e49b47314ded957a01b41d586ff0296401c0cb83db03e641442b38a229b532af42a18ab09b1318340c78a5b074e413a6c0c06d0756509c21f921c91f706e417848d591f60f5c46a4ce989fa46da66ad3ab287e117a669c0a7235530fe216845f007a147a599c4d509ca02ca586d02110f12a068bd8b0c91ef0afc176438d871a36a47648d8891870f9c1f480b28fcf) (q (ReplayFast.packedGroup 6 0x946128841091d73b94583854d126521d647785490a9e23aa40fc53f1681203e0968a410c1a29120d3c31b034d1e4e2a4853f13c51ca658c853f1679171632f8b5e89f310ac40244d59e960fc627c851884830664074819683e30afc86341eb825a28b43088a26834f12a433d410583d604140d38127048210b420e82472695069e0f58335034e0414328812d0e0618242b681f114c90e3617c942486a7079c76b41a783d6041436d8609034e0d4c46e8e6b1f6906be0d7933a86a718240f58703034e0cd40828651025a15b46d481f1847636e428d81171cc206be20e9410834f07ac082856d166e069c15f823b04e20d4c11641a7887a4cea082c1eb0c1204140d384d9014a0cd487686ad25163c620d3c10503d61364770841b025a0294304808f066a2bb4356928b047639840d78a80820b07ac304838d03e2069c328812d066a0fd4123856d11ba1ab41798875020a0ab432d8a471e321c2405788631dae21041f88d75159e18342c98b6e87e3465c0dc901a871b07c40d381eb025a182419a824711ba36dc68741f183d618240f884d50ce248da0f8c12d03d618241f8838d07da069c36e8651066a0fd4123891d11ba4ecc67986ad05e639ac165806b06da007c05980fd037206ec68f84430cb64b040ab870903e2218c2b38faf0ffe459c274880f0a222c2a1f8c1a703d618241c68651066a091c2298cf2871b07ac0d3824711ba406c15f8a68835f008400c93a71ede008400c81af03520d544cd83d103c20d5e17181c0834f07ac09687030c1215b410081a709ca01ac6fe8e270f25080619a86510136092c53241a783d615b430483f5066a04b410086ad0cb6069c082838d1aea0d5c500860d13f104163048cbf020a3ffa1c6d045035a12d47b28f19079d069e0f583350c12080435686510ada04b438193b30ce202cc1c68da90476069c78092fe871b08040f583350c121ab4338924507e108060f5860907ea0e3410087290b8a207c30683d514da289240fc3d514d51ca64ed860d13da15244ec45c58c1207ac1fa8201071a32fc381812d0ca20cd4532823b0ada04cc21d918486af1ca43068820840308040f586090e0604b43288335071a299411d856d08764ea2100c1eb0c121c0c0968651066a0e34532823b07ea135425b856d08461c244318f010402207c1ea8a251bfe159c2af91f30b8a0d5c3808f150e361aac32d8d7514c508063048703025a194419a8a650ada0fd4822858303de080240fc7ff025a108c4e489a70c1a207c4f749a793e6269c4f289b513b216c48094201834a04b43818609035e0f3c6f981c3038208048454a65a8f236dc176438d88860e321f8c1b11d390e360f5838d0c120fd4099438d8886182409681eb066a38cc1f683f509aa0b3434083f10166160c17a867308a6112c1c6934c87e304b40f592c10c121c0c32883351b5208bc1fa84b7015a36040d3856703c606fc07e870910c620a43ff8dff14ca0f541f84e3389aa07ac7198e9d866a04b43818609016619cc13a82bd1d6e51e421e83d103523982719c1eb0ada38cc0f790449cbb10f49614e33834a07ac2b6843d259115b6044856c9c4f117c21e84369be736dc7734da99e5251e20d8c1b11b52158c369939e9b5306c42b24d759c4e371a679cf2905492a0619a865105e60bbc11d93b0835f008400c92d925920af40d780b282273a8c12a8cf302260db253dc8170c2524be306892e94d728942a48a6a94f3497c5404a6d8a9229b2512ca790c1a29ea211c6e3084521d63048a2483d707ac326860910e621d2512c24f26d523be477854d144933ce3688349069643ac80e487583d61a9e36c864d27b62d320f5c1eb025a182467984e10e6230fc77788d3169a06b46d441eb83d61a9c567860d15ad1a9e0f5812d0e0618243538cf309c21cc443a87770b3e40347778d751bda1834401857b1fe63c34356938b062e0c6c7f683cb28e251e41dc86d30d9a0d5412d82a9003a4f726bacded0c1a44ba43ac1eb10ea08a470f88611b86218c4208ac7159249f483385671c3921d667984e10e6207ac71388750ace167a679c433225e07ac30687e8997f0ed43068cee8d4f04b471985ff049a07ac6f9806d0762048c71a8091190a10cc9cd8e2707da057465f8d750d4e33ca71ac64f09b2106c9c34e33990a2d42713c12d1ce21834a2d4ded9546153448449dba33a276a6dec34720cd33be9cb8f4683d707ac6774da9a0721b4c8a092c299df33bc4698b509b130f5c52b4a7d824e3dd41b5842d083a4d9a4bed37912f9048e091824d047a29f26c0cb33034e42949c04cef99de07ae27093b3088207aa6a4cb4d0452499a69ad2c326bd347e3818443071e0ec44084d0f88a60a92091c36906de048c9b34a7da0664d9c1b54a69887a40ca532ca6514d229e48c58a7c99df2d44219812d19de4a4c4b8897d1c4e110c4b74cef88660d649bf83d71602295c2218f6914a9330650483d712bd2d462198b4da0ee38fc4ac4b01960225b2581d3d91ae923d646683d711e92c061eb8a5294ff0f5c5284a3392be08c450a49b996661ab24dbc64d10e7093c9b588730da20962211c6e50dce28ca122c12708463f8c28d84fb0489266612785fe930f07a42c149698866259e4bc83d714bd25761278cee92b7159c491c4b726211f0e1af8e2c8bcb0ec436e9047023a) (ReplayFast.packedGroup 6 0x3aec7f88127025e37dc2d9c1a926b107ae0948233002e234c11492c10e0a218c3ff85b30c3e16ec1279325239e406c20680fd1c5a07ac55345b394d603f480d824d125104a61a386fd04ee0e948d0839f07d204a2119c5b3046516de38188d31e6d16ce31283f4846723c41e0824701360b341ac85e311a642742d987b715da1cdc3a0829b003e055c11945b3a582005c38288611b8616cc08285b7122f2a9c8478a968b6f16dc84789248b6f2aac2db8a0e8b67005c960870510c21f2c48b85b3211e2a0c51a8a3e820b041456545b3965616cc515491795f2245c5738a67032a28824d3c90b0a8e2aca492ca9b0b6e2832478c3c121f9021e32b80872371231e18f8f5891473c149434811888a4d9a3dbc24720920d2439bd07b15da0cb4165408188e20b340478cfb006626cc0404233a5820fb400b909d0466103439b4787809610da119cd731b4635646d58213060a00e4119917104c91d061238e95050a3caa39bc3ed002e34ec6b98da306ea39c446f8a0a8e1346f430346bd94fe25aa302d2bf1555177685185fe8b6716cc49244f386861fe427984f08b73169c1c745b78dce1c14434873f10c621049a085ad23ba197c524946907be44822d9ca6f160a10561ef8aea88232a948918aaa86fb04c420a4119956614fc55241059ce244c2081cd8d1b0d005e00b81050c12040c08c8411260104660818017025a1824307811906fa0944208d12928fa2a1c40285bd1afe43aa1bed21101362d345a8820908860664088847d1d7a138c0d690f28233183c0818017020a04b4304870307720464128824b2252201432a8a65065a09ec22782a684a34a5c4e34119813609445a68e5d01360df4979843d02310df604d85bb083e04641be9299035243aa1bec27105460a9c116830b00d60cea08cd2d513a5040e00b8105025a182408c89f3049e26d41b680fd0206096408a85b3154e10345268e2d0a9a2432081c017049e18244da836d01fa27cc08c860f04b204542d9840d020637b4307812d148e1c2443187ff0a2a2a8a081c609002e26d4127836d022a09642d990eb081a3fdc30280fd13e60464096844304e208b408192c1213a1c2443187ff0a2a07ae4308dc3154a2aac729904082070b1c8e0401783d604144d3812d002e04140f58a4d08224c04672837d020608245538443156a14fc38488630ffe4fd4592437d820a07ac208890d088616e455385b706fa228a2dcc12d143624cc4f645b7820a07ac5654411802e204409688d3020a07ac22188eb1596104487e8228882b1af470a4411825a04140f58acb149a286c52f8ad9121a2a9c55a83430b5a3704275914483e34b1c86b41eb8c1e184456381f103d6184400b812d24ce110c55786e50822040c1048aa10a7e1c2443187ff164a03f45004411825a18440f58a15155e1c0c48383b904ba2a847f389c484bb24cc24141f18c223a940f5c60f0c222b1c3088105025a07c448e824711a6110c12e901b01fa104447881eb118e28c2208c61110061b9c38488630ffe29aa12ec611025a28543088803025a29120f8c611025a44bc1a390470886285430888d310061b9c3848aaf10c220244838aa10262462209ac2710821005e00b812d020a286c0968611142a005e0828017134e097400bc135002e04144b486e7123a33940818ac1154e1524384886310d61ffc4118443021603f4512410ba23e405c0f980890b22159c8224103a53e3fbc216841d09f639840f840178e6e17743089267026a2aec221874111562b244548aaf0a864544431886b0ffe208c3f58aa114d613ac6fc80fd0216040c7fd85b90b6e005c3f28415164e07cc88f47418c2227942a1915110c621ac3ff88230fd6276459280fd223e40640f98b2713a11cde2ee86111d49177609a8611123a289a175c1b905d504d60828135134e04d412ec60f0c222b1a09ac135020a1d0412e8acb06fb1b9c4e58aa70bba243212ec105026a1d046728969025a1c0c1dc86e708861cdc38488610f96272c4868ab5067e04c470a837d07b609743db8125087a34d23a0c135025a18243088a271576241c3c38443138a2abc3a08aa094db32bc2414787920e2aec2a784430dce1c24435878710c21f2c43187c90e060ee44e28aaf067e04c41be8e1504ba0f6c3db80fd244e05dc1178057054d1ede85c8cff06be1edc124823b26b904d636e86e7020a29b446989e712d2091c5408347203603f43af870910c61ffc09a8443144904d609a8b1123de1b52540c10514da234c4f386e71596110c52f8ad9156a2a9c6dd85ad09d61fe44314a6d8dce04b43088a27048e28b4677870910c61ffc2218a45203603f4535caaf164a2a82522c6e70e1221843e58a59146b0d0c4838aaf1ce23852516cfb5201e43c41a4842d1c19289e219912e944b2a9c82b8ab48e6f1f4c30890e5220913c63e581311c2a0df4109830504ca1e9c39b85b709e21cea408c3b104122042302d12906fe43ac30241218242402a500d1c520d23c0a0ccc06d041247140cc89f9a0d24c224f9c24f136a0ec41b449ef96ce18345b949ed8e060ee44f1c90d09062ad2451c8eb025a26a44518a3493b746fc4e449b58da20d241a590eb26490b9e1739062823310ac08c49a79e7a2b2a499c157285a13ec28d48ef967a18345a14241832e0904a7d4411857e08b20f8c1f11b71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c14430880910c6108c552865915a22acc56485ab09d61fe42948a5d0ace0efa2f6c01703e21c2c43189c904ba17fa2dbd3410b5a237c26ac22f07bb10342784373849e18dc1a0c6550e810ac604180b284bf18dc6ca4259849e26d47ad836c843319346ec41f1a582005c38288630ffe09740f88a0f11d2284410c8101233e268210cc1f11422097450784eb2582005c38288690e7e20dc50b85b122d6096450d80df0cba2b147ab82190bda0324158866684b3005c0f88a1104ba283c2758a1722d60cf496087050c7a097c1a08a15049e193412c936a868321840f5886284bf18f42db41f1825207c211ac15920d250b4a2041f1a582005c3828869106e0dcc0f88ab1156a16c451841f1868213541b992c1002e1c1443187ff04ba097c1278235154607c448442358c6e093c3c892c10e0a21a439f886310821ffc2d882351202243447f86451bf108d631b824f0b8e0d64960870510d21cfc41b88630ffe0f7411a8d5887bb093c55381f1936a07c212fc0170e0a218c12f8aa3158e13ac2d688df24f61fe42068a9314b6135c77084ce84bf005c38288690e7e20dc43185b1141628ac06f865d158a3d5c2f680c904be0f7455084eb0ff2199e16887b287bb1c1443488370b6219742f680550e7e3d5c56280c901be199c43087cb26820834a2583dd15d528ae00b870510c62a9c56584eb11be49ec3fc840d152e297c26b8ee1045113561b992c1002e1c14434873f068213545588aad156a037c32e8ac5055a0b442d7831f12de2a341238f2a89ab28cc12e834106b20dcc96080170e0a21a439f883710c61ffc26a85c7049e356451a8235154628ac55e42358b6219a406f865d158a3d5c10a8eed01920c848a58234946b093c5538ac11457415c4da92c689ab4b0400b870509aa28ac32e86751b6928ce12e834106e64b0400b870510d220dc31b84d50b6228cc5188ab4946716c431b825d2582005c3828869106e28ac518c65d0bd528ae00b886110c62a9c0f58aca941716c400b8901121a241c2758a0a86830dcc00b87030772365431b834115622abc4e08ab507aa08321a0c0170e060ee46ca825d145611541a04a2b9202236c48684eb067e4b94484434189060564a1681df068127b646d888f87b223321b9c63d002e1c0c6ca83b9136e0dca3a0cdd9085e4daa2f7c37f1d450dce381863d002e09746ca83b925821c1443187ff105213541b9840d21f6241c5578fc515411356430886315462b1c0f58ab086e71c0c00b863d1b5636541dc92c10e0a21a441b866906460dcc55782290e810dce00b863d0e0636541dc8dab25821c1443488370cd20c8c2d8825d287617bc2f58daf0c8635f44f68d3b02620dcc48084eb22d50c8e1ac8681059a091c19a88dd1ab2362c6db8039064635cc3df825f111d097612e80170252135212ec25d0252108c00b870510c620a450b8a19142a426487d840d1f661c144318829142a436c11790fb10d21cfc4208703134228cc2068a1709e228343228a1b144b194419a863d14c90976094801704ba135631b84d4944310cc09749e3881a3eca12ec1290846005c38288690e7e218c42088290e06234c81d893307723654699863d0cb2278c512825d1212241c51088fe944b2ac45578a8d144316c486944d58856135446a82951b29282e3fc820c8ccf16c433385ea8cd316c433493ec940336e415f911893e725bc1ec89c093db055c0ac801f015a0b12478c0b711e126d631b89b48bcb0e9c2f246b78a921ada4f2c0c91de527663728e6893a71b1c735491f816e3d7a28bc517123d0fd631e83f493a30c3c6ef49b381b6392227fc07109fd25761c98e6c925b125c8184929805242ea492c2fd1b6523c601a8f928d6305bc358446785f2119a3dbc0c529b100260e780088ba317445a2476d81b624b230fc16f0ed917fe552890b28522aca2dbc7030772005c6ca450b87b2257a279c229169913c683d8e251f9106563158d948253040400b862b0e060ee46ca4101802e0404094891d032a04bc4cc83a7208e04742ff912f19821b4c19e822f049a16b43738fef21b62c04413873b0a161424315937b1a2904a60808017025206540978999074e17fc8978cc1045e1b9c9a04195a64e0402094c91d0201041e30f92f28203110c040c017010216dc0408129086502060948703048e0204516838e81030f0411992c1048e026c09485e3002e1c1443188610ffe28b40408aaf120e285445588a914d62b245508a59026203f40838101068613c485c8d268103178c12383c1046628b400b92c10e0a218c420882910c202040ca90fb21b63f942d681eb0072294c5078901113a13ca0caca5d121628640ca8adc8103005c1e092c10e0a218c414824706b22acc54e90db24f62a343158737042202020f5c5ad03d508ce123901b068e1d7c09a8a688253005c11981290b6f04bc47885b70f6d23c637e834504ee0e94711839b073e04549c847b7a5821c1443187ff0e8244bc30f85bb049e4c9420693610f6e0f5c5298df914a91ede4b68df912dd1d06960870510c2218c66088df268216b4206822f201e1d041eb8a5303d629523a0c96d12de404c4b141eb89d64f94998412f92ee0f5c52e41298b6e04a4119801703d604bc3a084cf25822a845578907142a1c140988861101246223a0c61f12b904be0f583470466) (ReplayFast.packedGroup 6 0x208c6a4815302163a920a9c6e70e0a21ac41188630ffe20a486d815306be0f5420884f38216294a246c0810222047408d80fd002e1b9c12f81330e0a218c3ff88291a9229ac86d8153045e0f542088135841a10f409a44118e0a218c3ff908f164a2a3209ac025041a294c2e092c30269097e3f58080820b13dc9c2917e81030414485810501021534552825f09ea1464206810508862c5c56891031591097e04085471566041612f810511d1097e040854d0a8e041400b8a11141e110c7a48a47081a10ac9418a14820b097c4888105119a005c749886310c221046e188f507b2236c1a390670202242212fc0810a9a097c0828aab16021b9c00b870710c2370c431884125c60d1c83381011545097e082825f119a0f6446988da84bf097c0408547020a2c5c4b783d911a6270212fc0810a8e041400b88d30dce1c1c431882913e612347a4422b8c5e1e42082c105002e08ac469890112221b9c74988631082097c1b9890684bf16b49418dd3081e103411784f111fd08ae3818081020a234c79b854d0a9e2a7c1158373154108ae37380170e0e2aac1158a5321ba110c743422b8dba45cc2088aa6820b041483a810501021c0c11589011e6e152439589048457041446d833f0dce005c27c850b120d0416040854d045648ac27c822b08461b9c00b825f09e61c1c28588611b860412211c33f084513ce36d917284bf08ac040854f1ba108ae040854f0a9a0b3437380170456227c44e8a9f07ea2a9c55587070cbe21a495690f51b921cfc12f422b8102151c27c86e7002e08ac19f89c509e62702115c7070a162abc7a4822b159d142e38388630b5a4a0c957885889e74a547a443bf89b248921b0c5951bfe073c72643238e0a218c41490fb081a436c11785ad1082245c278897884bb3b8468180a4845721846e188631082110c20e842d158e07c6961906682a727044de8153137d04a66588aec810304a450c812901020c8c08081f104ba08ac395895f1436285c1df8a088457097419181010252005c166822b10d21cfc4308dc3112622541b08a1a84bb04a419181f104ba330419181f104ba04a41148eaf1429097636e917283e304a4260825d03e204a41918101002e091c1b98a1b142e1b8c51b84f3055a41ea12ec129098204a41918101002e17bc523825d142913ce5098a0f142a334450641f183e20c8a260c43319810c8e094832308ad123620690fb24cd115e28589a086470b340948017112622541918a1b0e1621a4430873f1b860d8650f83418cbe29248ee92b504bf41543454129868204a456c88b1115e005c373870510c2370c434873f0102148412f92fd02022b44510858515ba48048e9920525564ab41f083e30192126499c425f868204a456c86e704be0d841b98ac886c304045688247002e1c1443188291ea210347d98aa5211e2a5457688c71dc1097e09480170e060ee44e4836104be2b221b0c1291216005c373870510c61f240408361154a04248479227152a08bc6748fcb1cfe2bb21b0c34102522b6400b86e70e0a218c41480810db613d48058f491bf6045c2068f511d3e2b4437d911a86830d84094834108ae18c44db4457959208a40974361868204a497e43418102110c0948703032a2b2419a80170dce1c14431882915a216ac1a0824715da2a5493d85cb13c62a921a0c703102a2892094c341025202041b0810106e612343958456891b10cc22bc9670fd228dc562897d05a2504c4b143618e060ee400b825f02510d06094864d0c6221cc38181290d4e0656318824b01360d045124129825206541b08973159635240808ac7146e0b445624423868626ba1b0c1290452065400b84f302020d821dfc2af146d0d862d686e70fd2259c3828869106e28c20cac1290dce005c1b08101032a1c1443188611082370c5638acf1b7a44ba0cac19502520d8411481010dce005c382908f10c620a442090fb081a1af432784d9091a11843938fdd12fa1994a3b436182523522191c70307721692094c195010204a41918101158e005c373870510c2370c5678665216a0f6c7c78e708647005c373870510c621043ff87c9120e141c4e2833f02120d843e18ea5045e4a0420690a709fa33a439581ad210e1ae42789307245e4af2094c1290202065400b82470dce096412ec3230e0909662d686e70e0a423c43188691052210441b90fb081a13c454b8a31152504a60948017032a1b9c38288631052436c11790fb081a2104430908f0b5a13c44de8a9323ca0f542748a51210e11848e68a9a832b09640ca8aa104522c020cac017032a040412c825c864721a4123833511ba194431e8db7107a0a8c152865b08a6231212ec2470dce2a8455185ad0e0a218c4348829108220dc39f90fb0cd210342788a8b04ba1914553425d8c7a0c8a12cc19503e33f6c04041959a92005c0f8870307722a84373870510c620a44df90db045e0f540ca820d8e062a8c1068a25154d07c638183b90102005c6ca862b0c7a36547be86e70e0a218c42087c91052402c7a480fd081a115c87d8d93159627145638a9109822b14968922707aa235a040c1f1143207c455985ed077e005c040842303e21c1443187ff04ba096455243bf84ba07c42f6808108460efc55280170e0a218c5688ab3159216ac27587f9045229721dfc25d03e217b404080170846)) (q (ReplayFast.packedGroup 6 0x20456e810b15b21b9c00b83410e0e21a4430873f1b86026c56892ab12b648121a0c00f0102044c70b8aa5152a2b2448e840f001e1b9c00b89c90e0e218c4148323a126144a094c00f002e042c56c80810226385c5528abf0a921b9c382886310d21cfc0ae88af116221ac411820d152a195c0478ff50d7204a456487030f4904a6414902302521732106c4bd0b5e2c9c8d3868f286a0bf40e78e4e8227003c3738081002e2acc0898abf0412083483080fd023e1c1c7c18aa4841b003c5598113157e020400b820d06c22a9456e837f23c508360078a951566044c55f86e70102005c564825f154a14fc8474113801e042c56c88b1115e1b9c040815d002e150c382886910d61cfc4118113152a195c0478cc7154a04d6982808082272c9c25e91a70b5e073c347856905fa393a085c081190a003c040810b1c2e2a9432886e7002e2afc2a4870510c620a40898a95011e0efc7fa8ac90d7233a47e58e5115da08bc2e641138dce003c38180170102042c70b8aa5157e15248478ac902260802085c00f01022acc6428651001e1b9c0408017157e150c382810b152a023c09a8cc7154904d637380170a861c144358823023e418456e81f323cd042e0078017157e22c4457808102ba2b7437385430e0a21ac41188611b8615ac7478e63250a16441f183e1286a12fc726400f801e02044cc810a801f08340858135010204741918209001d0c8e106808102161b9c00b870710c620a42ee8a26841b020448e810a82531034094410b82160c8c040864516a2042e04081350646005c08586e70e0e1cac106410b8e060c8c3d2810a841b3394208934c8217020409a810b002e1b9c1068423068113562d69283084f135486d442389fa421c96f8f3086831b9c38388631082108c75285ad250616dc2848858841b385c1068aa086470c8c08580810b4a2d42191c3230102109c0854323826a042c04080171c2e16946748fcb1ca22bb411786e70e0e218c41487c90ffe210486d9357138a2a847528aff0cb1042e09a808102160c8c1a0857584120474007c1c51f7a15d4007931086830204085832306821916373801724ea4c0420887068683042c64280808647020448e810b026a020400b8341064510464308dc310d21cfc20843418dce321404d870710c621041a044118cbe104498643418e563ef467290ef11f50c8e040810b0c8a0b3437380170cc22a444de889b11322a2c54d8707250616b419f886310d2218442c873f1b86142464283410645198608580810c8a04d400b86e7190a056c5678acb0e0e13ce32f886921ea1cfc208c56712461a2a0add09b11a20832085c15b021604d404084331c2e2c042a484f282b7020448e810b010204d470b8703002e056c37393570e0e16b44318829041a15242108a8e841b16b46e9822f08860832085c081021626642088b5082b7195436c84df02b61c82208c411021517b61ea8a508823137c0f542599ca2521c059415b9d461cca085c081021610442f6810b96a204d404080170c8a0574373870510d6208c434873f04b22aec45588a915422a444e28ea502162b2c2d78b27097a427ca1a815a82171b9c382886b1046218c42087ff0f92196407e810a8cb319449138511045e13a435c8ce9214e421c2bf84611ca24f7c32542598dce1c0c9a0822f088608345128258841b26fc1ea820c8c8b020470b81348bff082484b45ef8b5a374c1179283081a1c1c431884109e1177e104811d038a177c0df4411802e104451345ed923a02022efd3c11b21169610490de840318bc100448d950e2d42213c62f084e13647ff4435999a0202218c79313aa150c4eb437f81fa066212fc11f033107c631e897482a7008c19a8e610ca223da09ac15301021b9c00b870710c621843e487ff1082370c09a81f106fd04a6117812883e3082412f80fd023604740888b251fee27041ec83d5244e25bc52a822f0caa177c8ef841f157207c4558437f86c2082412f811d022207ac971436184123fbc08f81c5037e147c8348435086206446dc93c1166a44a209ac1530102082400b87eb026a097c373870710c621043ff882901fa04745358b250b5a43ec86d840f151a13544f94135802e02040a987eb15421b9c38388631052436c104813504bf06fc83491c4826b08bc08d811d022226fc97183d50269056e33080c506c1054e0a9825f02660dfc54f8aad09d6005c373870510c61ffc6fc8b25081a03f4246815b0a1710cc279cd8912e1123600b89c316a20cfc32a916b21ce2af21bfc15304be020424684f304ab2664040415b84aa0dfc80f86d1069243ac0ad44f3802e1b9c099870510d6208c5a884f30a1627041ea810b14a9142e32a86e70e0a218c3ff8df909d61034873850b09d61b9c382886b1046271c8b5810b0845142e32a90e70dce1c144358823067e0f548b5810b14b513ce4358823137e0f54279448d823a04445a881eb8caa11f20a9c25f02a6005c37381330e0a218c4208829153e2ab455d908f09d616b487d90db151e1fe4206822f14ae13c411441538dce097c0a9801702661c144308863091a10cc5a88a27160207ac52a83d712dd12363828863108216dc047865715422abc275922c82a7123400b825f026602040a9835908222a845578b770ad62b3a208c6e70e0a218c41485dc82a7005c373870510d6) (ReplayFast.packedGroup 6 0x21e123862b07be021c576907b09ae029400d801f04e20cb470d85d50d9618041cc413580d20ecc31582330432091c1d88a2d001e48341f684430dba1ccc1c78da31aaa281c2db8157285a066409a8d3682af003c03483b107660db4688834b02ae34dc126816102be330c6a5806b053249c4a1e84e72796040a0ccd289071e003c90683ed01fa50b42e28d37033212fc2e48515143a1ff40988dc320822d22163c6cf0d963a5438442338466086600780690766086416383ed241a110c1d983b10bc60d9c14a828f04fe4e6c4698f3706c90b1e034821906c637dc21e85b2843301a41d9800f068248341f683b111a6086413882851c0229a41b6834b0886055c79b841a843301a41d883b311a6003c1a0920d07da1014315851306da04542218157058e0a9410c848a858f0db43af82c7045a29a2289c62b1d6e3f1c21e866726ce0194152448b8bde368c69b8d8308b23f04126441ba6e6122c69b4405801e2b321a0c347203610cc38a837f068201ac80d875f068e10f42208453206616849cf8df4868318ac15283411f1d0f5e1eb817102ce329a1ebccb302d234721bfc2751c02228a1b2cd711a22360c6618d7700563f0c739436191d640ba1a0cf6f1f590b7e68381be8593080c73f42a381ba3eb481f833a850339fc152424d8b4a254a09acb4f12ae04c4527412f86820b7c64f4123825e25ea034c6dd00d20b2409191731aa64032091c0690dba0b242b88123049e091c03482c90bca0b642ee939b049a0fb400787310252138453e863d241a04d4151836525de243c1b082810522167c2ad866111da22245818d2a86cb048c126813505b201a409487010dba08f408a83651f550dbe7808560824701a4164836f06d21b4c091900d036a100c2b242c985920dae1a3904924f10b6621d8122859304d403483ed001e19d4094857485470b9c04893c10e0908660978888826b10f4091412f87ae2982034c069068e4124219411d816248d2034c12300d204bc08e8247066a237474a82a2823b01a409781350a26047209ac41f04310476202806900460b242b4843d001e37f409a841b1cea04741f68d7b19f20b644bd4135880a01a40078a7d0ad2008c164843d1c6a0fb41bf811d1b3235ec1b581348ad301a40078513241904be31e8068823b1fa4097866526fe267a034c40500d2008c1ef843d023a0fb438c8d8e826b2ca409a8a70880f19148ff8b1e823b01a4007920d0e26008c1ef843d02390f7e1238736823b39c4a2d929312d20b54097406987da0fec203811d264a10f421d806907be091c347856887bf0fec08e8407264a44bc1f6840707f604749928023087a10ec20286b900d20b24353436b881e1af2034c00f1eea483430283df00d21964a2d8f751ce20dac305896880d3150499080690d9a412a1b5d45b07be1bbc30284eb1ce21b9c07e836f06d608bc19e8e3a823b0fec7ba840507da10f421d863f08a2003c90689371b3236846d285ff0a1a0e3c08e8d128e33259c097865d0fd1196632c90488d4f1c6435389668e3335e409747058152338a373ce710c0a516c2d586e70c16259a373ceb90d791a9e30587e8880b048c35c840508761a9a35cc40302451a9e2af8565096a261a347c63f06d21b3438b4669815202ac33e466187da19846c18cf705a635da333c311067519861f692931b36367c67b847512d51966366932087bf2ae450883df14a9191659791e9165517fe5898b2d097a2b922f7cd551b2e17246d145df96422cb22eecd1702ad15a600786750ad112362468b588b8b2cb45ab8b4b209a2dea2e0c60b12a516de4a9893f126a255c45e89d9194916965258131169515d69068569926e363a289c63b1bc1130605680a7067512fe5a9904d167d12364f7860f0c222d7a223c54d128110d632e85c4884f4e342b044239662255a208ce8912a50efe523870686ff263c1eb8a8486c327f469743419a1205ac0b28d0485bf4fa465542af9ad205a4694425f9a9a33240b28d3a84ab02e4725420d9aa233c416b8d5a84030b7c95d41ff817e07fa081c1031b6a362c3438db083332c240988a2e82b71bac82088790ffe3f1209ac2af130504a631f87188217507c2268f48820b13dc08283fd0ac9020683785c126f9003e0078a190252003c22b81350216020426b92248103042c22380808253095409a40818252042c0078081002e4b0438388630ffe066407e8a0f164a284209ac0170102003c09a8a1502b616b483f8dd2826b005c0078129026a285422b85ef02b71b8450f413588ae285409a8a0d143e1b840ad4135826a218c9608706826b28544148a0d11a2283a094c0810216385c12f410b8216003c040891d0981042e094848d021504a609a800f040204a209ac135021504a6085800f002e1c2c4318841105228545a885ad084e43ea090c22f09e1042e090825502150486090800f025208065098549141d04a60078a13002e003c5a8810b01021c2c435882310d21cfc0ae870311262254506820d0402286a090c4350217003c0408017141a285450986b70fd6283a007c12904aa003c564810b0242133c007810b025d04860078a950252042c3738081002e28840908aa5211e14fc2ba8ab28243042c04081210bbd04a6007810b25f9044e0d6840a8217003c04081130252042c2ff89c908463a7a085c00f0252))) (q (q (ReplayFast.packedGroup 6 0x15d401f804d283615ea2cfc6d90c9a40442bd457d82ce05a465b457b88664e6a2bac21d00d2096a2b8c6c707a115a629e856b09d617f229cc23100d226aa28ac87511e5144e28092c508c5140624b847310dd137606483271dba0b3423893c089b700bc02d8eb1017e351a268d2710cd247b433e44bf993a33f425f8cb502da328225fccfd192e32621ebc3d71a85122e9858c9b02de058c653441b838a106c0e14447a74a0f321c0c0e907010ece36583b2885f007c00c825a884b04b46e4441f885640f220dc1dd11590d4637f835087c30f8491889ba880b50ec9ba43e38c6627d21c8c5d90bb601341c843a98cc62d8a13cc3a904f248221f0c3d513990f7e31e89b886a30d449e443c1927a06ba1d9c6cf0da637aa1d8c63f28390e96501860b13fd0e665868e6286ff15ac470437d93e246ec4ef415382a600921b9c4f7084d0db6024825a86d71b8492843698d42123a1b2c4b50d590d8e15f9470809f02241248065085a0494027408b8116476a163c2c716290d2e07492b286930f341aa92b2868f395c8ba81be868320c48804323a0b23a6c41342eb8e92017a0ccc12d03310b9e31e90e882870dd40a1414182823d0a16cc6f306f90a8e034947884e701a47aa422d818e1f5a0cec3f71259050e1828cda826f20a42078322820f103c2e9406789c6019a07dc0fb0136003c07d861b020e187413b92b11f8e113c33382a481f704dc38180fb0f4a04dc26f8ea2813b0cd46738cf305ce027418b89e8826f03ec091c06916a103ee091800f0e06050c0ce80fb026e3cdc4028655085e18dca3d91290d9e1df42be857b089e39fc6794137833a03ec0a18703001e3cdc40286550db21c8421781eb003e06a428083410efa10fc461859b240d03ee0ce880505aa050c007819d1c1203ec1048069002e10bc1398ff7026e11649888567045909ce16c819c845b2d1c38388611b863394116934c833b01a40ce8b4c845b43d490292b5103e101a0cec2d50286003c03480170e0608b40ce8f37069a1b6437f92f70d9e136c2be81a91fee18dc032845f084a0a8c13982a4845b050c38182eb1e6e10bc007834d0db21bfc11686cf1fee06a426d422d801e1bfc175842f083e0d3403486d923fa4cf49d5931f034a11f4137871d045a0b041e381352216373c1d142eb801e01a400b819d9c122d1c383834d068e49d20a1c143100a050c217863728f6137c7fb414385d6003c034801706922014007801700d20d2416685c703d6007c1a083e907ce372c227844d199236546ac8db1070a06746b940fb841207ac1a681a90222050c6e680fa86930d3493a870b068f21846e1886310824bf48338250813b3a54a3d912912aa02721a1c5831b5a12d435740df855a037a1a0c42f083e4e9a175c06916990b9e31b921685b318dca3d42d58c9a1e12164c1e901650b1e2a48446858b19ac72886ac85771c840e282090e65096636c90ff0b7a16fa127c0832431085e77d8e79042d093602282e6848f194412c41359b96169a043d249163501a609a836b026a01a404386f92641021e09a80690782021a119c4b116e107c62be8dca824710ac31b88d482032c6c2a58b52810f048c08083c1010d0456012866f01d214ea080c10109a2003a080c101010e07c41a28135163a045421d8d4083e3021c09a94190466021c3818247049a07c484e424d874e0e3a123c2330c7a021c09681351b2908f674893b70ac108ce0438135283204d4119823d05b24272122cab90a7e2aaa11ec3a7010d08ce0808087068a04d41b4823d10ee021c1a2813506d208bc096920b1052259c89791ad0fd10866553853f15690666520860f147904d61d2808780d20ecc09a800f02460dcc0434157801e4832043c08703320fd409a80690766055a0ccc135010e01a41d9800f0246237474a82ad048e2b6c1d8890f241a2b3450e8ae314c22b0c376834321921cf432d8665156e15b456a88110c4a1bec1b681150ba904d687e813482b749f433293e310f104d604384330e621b749ed8135068e056c3358693096a167a0adc08708661cc431e84e10d5a167c77784b11e1904d687e80870c4a0d1c36e837f08664f6c39881350ce619c434986951146441c7f482a5058a381c9cf806b1be904d604384330e6213846fe8441276602cc92d9106810f01a41d9800f15be021c03483b3026a0dcc0ab413580d20ec41a38087049e406c00783b315b6243c5718539048a04547fb8aa926521034729815b1e622ada043c0690766003c56f80690766003c5718087001e01a41d98937026a0fb4906867502ae091c6ab83b306b22b6c56a8acd0dd2182c8648da705360a7c6c294731989055e0078122826b003c03483b315be01a41d98087026a0664156800f126e055c2468b7916ea2da452785b10b261bc442188350bd5055e03483b3010e04d41668347001e24dc0ab4199848e406c1a388a307a20cb417541578776003c56d8ad5159a287445a88b70c16055c43c887d1052210439f91ad25a23d5c587868c82af419c8e9920510820f8c1f0884f1eae4f843464135801e2b7c202800f15aa2b6c16a897a810f08cc3158219026a021c1a4834b13a610f4220802501123ea416484dc810f18ac1198219048e0db43af8135010e10f42209245206609c411682bb058e3fcc3008565227e39fc0dc871d05e5) (ReplayFast.packedGroup 6 0x2ac03381ff0da21b340538c2702ba40ac43840ab80ce07fc36886cd014e309c0698cbd0726136c6b180ab015242c46af80a71fae33c40698cbd01ae359c29784751aca0ff442d821f83fe02a416682dd05a635446ad821f009a4b0c161452f9f121d243aa80290ce5136e05580a9014e3f5c67880d3197a035c6b38f95014e034c65e806703fe1b443668c270727057481582ae80cf035c6b3852100ce358c1c9852f197a3ac43a3874d1cce1e6c29b8d691a52136c66e8d611a7e1f340eb8d0b0bee19a60da8d448bef163477c452f8726019c6b180d71ace02d406580d319e2351429b8d691a52163433f875907931e6c3d743938726034c6a28537078b35a40b38d28872732f429b82ae80cf148403380a30142113429b8d691a52113c65e82af1ada07fc36886cd0da6035c6b380b50156029c0548c27197a0e4c6a28fd7216233c46af80290d1209aca1280e7059a0b4c69f83c91ab50e4e65e80d71ace09562c6852f1d8632f2033cd6900ce07fc2278cbd04aa05c4157816f1a8a0e4c7998d0a84ab019c65e8255078a351426d8def0e9a3b0a26dc3c51a8a14840ff88f919ba0dc483e8d3e878b14840ff80ab014e02a47eb8cf11f121d1c73384db1a52337469f83c51d21136e0ff83931edd019e05580a91ac2136c67880671a8a034c8588d5f05f617dc0eb82548bef32f4014806f016a3b32033cd611ad217c465e80d51abe0bec0e684db19e2035c6b3858d00ce059c12ac5371a51019e0378255114a019c44045f1839a136c67880d71ace00a46b4858d0a6b1dd4297c74d0f363be226dc0d71ace032c0668cbd1a8a07349ad8d6883ff035c6b380b50cd235a433e8cbd0d1e33c40668d450b1a05c40ff8d6309b614bc2fb85f10eea35843a681cd1ed914be613849b092e35bc6b2852f0a6a121488445f189b61a3c67881ff1ac6011c6b4867d197a03346a2817101ae359c2c680cf1abe19a405a8c270bee1dd479f87510d021a1c34487fb1ade35b42628f7708e243142f845f7800a136c290868f19e203346a2867d197a35a433480b50a6e34a40e5826a89b707fc6b18d690cfa32f43478cf1019a35140b880d71ace033c6af866907f63e742f1844d1ada1a24030874f0e72205c42f86171ac204b47b741ff9ad219f465e868f19e203346a2817101ae359c2c680cf1abe136c3a687510f361fec2fb80a103fd1a3e33e8cbd1ad219a4053868f02ba0abc0b78d0b0a6e40b2347c691015619a4054868f1a8a42c46af867d197a3aa416682dd05a635447f48d5a8d27125c6b246918cd2035c6b3847108ea11e46b294371ac51a3e33e8cbd005235a433480d71ace16343ba81710e921d343aa879b19be34fc33984750cd519fe06b8f711acd19f60658cf101ae359c2278d6308f235a40698d450b1a03546af80b51ee21d743fd84cb0d1211546b64673816a01ea337cd3f0cd7156c6b245c589361712334c0d71ace000e6b580030b0e35a2001c0d71ace35ac24c80030cd23594201866f19e2032c0678cbd1abe0bf42fb8d6f0fee3b7c3a584850cd519be6b580d71ace126433787570eba1d2c3fd85f71abe036406a867c8cdf35ac00186691aca100c3378cbd01aa034c6af8d4505fa0bdc6b78d5b1dbe11c48ab91611aa2342ca3191f68cdf035c6b384990ce6357c06c866e8ce717dc3fb874b1c7119be6a2866f0e9a1e6c9fe8d688cdf19cc6a2466981ae359c24c86690fee1fd43a587550cde357c06780d901aa33c433ecd45197a19ce01487751ad119be06b8d6705f60bdc6b0866f19e23dc46b18e390ce3113c65e466f9ab6035c6b380cb197a53346a882e315e519ae23f8d628cd3035c6b380b5098a11d42398cf11ac6033c3378d5e8007035c6b38d6b093219ac67880cb019e03346af85f7197a351406b8d67016a191402887f70fe61d2c004800300b517de06b8d67016a13244f28f170d0235bc6b685f70cd119ae06b8d671ad6126405a806f0cd634a402981d90ed220642b785251ad119ae06b8d671ad6126405a80ab015219ac6a280d329e632f46af802900ba3a5c3a884790ff6358c337cf17089a35b2335c06f01ae359c6b584990cde19ac004466f81ae359c05a87470fe6131423c8d631ad2113c65e80290cfd19ae028806b197919862ba8d5a8cb33aa48ab82cd05a635447f58d5a8c8b05c46b440d79ad202d406e80d701a233c406d8d45197a00a43ba86450e921d546af80a9123e01e46ad82cd1fd119163a487551abe3c946a84493979e1c8213cc5ad011e124c25b82788c5f3c049a980248c3b092c07d43a1a6c60e8230dc2bf099d18061a68d008bff1c7404190d5284117f615e82ee899b195c266808b04b917be26680a4883f18bc20f45eb8ad63b54731459780d22722136c03b05d2165a112c26d044a228a2f2c72d0c9a409a1d2c3a513ed17761d5800e8bb71c0c09683b88bb301cc7c345d5817e3ab476145d39ee61ec22e2c683098d16fe3cb878d28ad068e07181a2824b04946dc45b783de4202191c665064516ce00b91c88a2b005c99144238a2a21d4517854b14750b1e163842281ef1b5411080f72811169617c91548b3f3c2467041c5838a0704075943e866f003c37e83368af71a5c3484337a06a003c13b8625166e181c27b8625001e09dc59b86db0af61a6c19b457b87f64df201fc63d0b3e)) (q (ReplayFast.packedGroup 6 0x1a8434c8d5f1ade0bf47648154827701b41c740cb9ad2019c6b180ed01960ffc65e802f027603b406583ff197a1d343cd82af03da077c6b593fd1a890abe00280ed01960ffc03384a5055e33c465e8d63037635147328d6b0a6e160a157c0ed01960ffc0338cbd1ac6359400a88f082f70bd405940cb800a11446b48005019614842298cbd1aca019c6b180ed002a23c467881bb0372065c1c7930f0e2d032e00284531a5235940658cbc827732f400a805e8197019c6b1802f002a23c467881bb0372351469f8e430ee9019e225800581da359c6b480671ac6012c09d858d1a8a0014074817b019500166948d6700ce358c09d8d690b1a351415780051ad612c419b852124a90abe00a849b09720b0c6b78d5f089e32f403087490eaa1964157413b800a35ac0338d631ace03b4613813b068a34a41d9844d089e0b0c1544345809603a40bd8f33221a04ac37f83451f3e14c42cf43b3800a35ac09d83b30a4212c492a43b382760cde0028d6b03c6019c6b18d67002a000c22784b1197a030c05982f521820cda09dc0ed1a8a04ec1ff83c91a5104ee65e8d671a8a00146b58351027633c21a8c0c7002a3e243a4874d0eaa1e6c8468cdf0cdd04ee65e80f59ad2359c0dc8d3f03924d6a002cd691ace03b40028d2907fe32f409d80f51a8904ee00180051a5205ec7dc40f5839e4d6a002cd671ad200540ec8525078a32f41a88e67076604ec6a2800501e90f16033825486a300541a843b3802a399c765833686a3030c79040679ad2359c07683b31ad60d446a280671a520ffc7328cbc80cf031c24c858700ce34fc0738cd680cf06e40338cf086a30cdc1d98d6b1ad2359c1a88d290a4a12642c3801503aa3b2c3bf88190add0d4607683ff06a10ece00183b31a8a078c1e28187041d0f161d98d451ace0d461a88cbc876710346b48d6701da0054613858d078a34a40f683ff197a117c75885370e8e1d343ec8f7b0f36144c1d98d651a7e100ca1d855719be17e4678804326c50ffe074803d02fa032a1e2c3c5197a0f2603681cb1ad2359c076801500d250fc07586a30b7e34fa1e2cd671ad2163406380151d620f243a643b38ab6118c6b24351802a06ec7ca8cf0866f06d469f40eda06a113408f8d6d1ad20d446b38015000640d421583b3089e0f1407683370b1a161c6a28d0d1ad50cde49c893f0c220cdc3e940ed9ada35a400a8b71046603b40578d6b205a149469443c59bc608cc20243b3a83a0d4481d9035085635b46b48d67002a110c1d992451aca11d467881bb1a8a163449c893b0c1a24fa1d9c9131232183448a43a1874252a44a343a18c1a17021a8c44b20690abe0dd8cf082ab114c65e40ed926224bc49a401581da351400a8cbd1ad205bc68581b501da351400a8cbd055e05546b4816f1a1606069d1910c82ab000c0ae80ed1a8a005465e8fb9055d005600a804188a6359a019c24d054d005600a80ed1a8a057461380331ad206ec68581631a52077c0db8181008205640aa83b3004215842cd8721090e1592020c537208500ce00a80ed1a8a00cc0dd8d0a802b010400a8d63055e19c2020c04102ba03b46a2939d221a070a020c0ed1a8a077c00a8d6302ba01047238d0b1ad205bc33841ff823a42ca020c1ff01da3514020843f2165010600a8d6306a2342c1fd83a11ad201040b78cbc87270c442578f1c806700cc65e4351802a358c025835103fe03b46a2815d184e0e4c01183ff080233ac0d793aa8727012c1a886ff03be00941d0830f00d206d428b90cd1f0109562278d628473279c20841ff802a358c22781fe843f02f474c807a83ff00546b1806919e202f40768d4502ba309c65e82a1055200a4a63804d0bae1d243aa8d69055e05bc685910d1e66145c37f93f304e500566788015197a11fc0ff8748802b11546788479006a02f46b6821f052235442e480151ade1a0c2e287f70fc220e420c86190a9a35a200ac0ed1a8a35b40ae821f19e20a446a882550b9201a423c8035096e309c9e783930f421f848bb8419002a141c11c81092086342c7d88cd487271d5c7b842c3893612646b793cf1ad509560768d451ada172423c80351ee21d5c3d087e1036a45dc20c8d0b002a042411c421f9ada33c423c80bd1abe1a2412a8d3f0586087c26342c3892e12646b282b38ab635aa12ac68908f202f40768d450006087c3bd91b1098e35946b784950932025c6b58d61072a0c5c1598d5a843f1fd40ffc7551ee103b607683c483fb11e43f640ed81da342c0b68d6881db191465e815d184e03a4034943f089e035e28c8f4907664cba065c069025502ae02881cf09323afc3a58ec2806705bc6b4400381ae359c019800280cf11e49a48f70806700cc6b181ff00ce02ac6a280ed01ae359c05a821f019633c47b887590f3607f42c68d68843f00cc6b181ff00ce02ac6a280ed197a0b0c0178058806735a412a8cbd043e0fec019421f81ae359c1c980ab1a8a07fc03380ed0d461e5c3aa858d04aa32f40658cf101aa357c05a8f7900f6087c23a83fd1ac903b60e681cb1ac225746944033819633c40ff86cd0da6309c01980311aa2342c07693dc872702ac6a2806703fe1b4436680a7184e05740b3902b1a5109560558d4501ae359c02b82c3072634a40e582551ad1136e3d58d3e872707fc033895d1ac202ac2f88d448587) (q (ReplayFast.packedGroup 6 0x354203bc00d1aca01d40e68309008632f41fb80051a16143401b80150ec61d847ec876f0fc239dc3ca841308e211dc678803b27820b340cd8f671abe004485b81c71ab5010e02880bf10a6010a033cd691ad600346b2800303de019c25390811ab601dc6b183f7012232f402187470fb23dfc42e8d6e8127039469f409188a6019a03bc06701ea0014685802b1ad6019c6b48775012201dc67840918e9238f43a38e85000a342c01581ef0006129c8408d5b001a359400a84891efe3c3c1668d6f10a20bd40e382b700223aaa033cd691ad600346b280051a1600540018d670026031c2c68cf11efe35bc0338cbd0056035c3ba8f3f1ac61d1c3a88687008e3a143fd8d5f0196024485b824d059a356c6a88215038d019e6b380c71ad6000c7bf8d6f03de00346b284b1016642041878d5b1abe1a1c0ce82548067000c34486831abe379c6b7400d806609540068d3f012635ac0ea80051a1603946b480151ece1dac3c5819e8067024c6b5806719e21184086817d0066359a049c06719e2024c04780051a1635a40338cf1012612146b1850d0a3e02dc5804093a86e358c2ab80051a16003469f80e51ad200546138f670ed61e2c0bd8d4509be102c0cf809303a2074c30f8d291ac232f41cb8f2c82f700146858d69001a34fc07280151ece1dbc0fc40b780ce33c46b480051a16068405b850d02f506860338cf1000a342c01b817b868a358a05bc0051a16003469f80e5002a457c1dd80051a16003469f80e50341003615980b71ace019c6788d69000a342c00a8587036e35140e78403018e07ec3cc87791c2634a40f2800d1ac61214921400d818e161c00a81cf03f61e643b7879508c2001468580030f5a002c006826302f600220beccbd0186043205bc0671e0e33c2033c20d1ad6019c2ad8d3e80cf02dc6a2801303f21dbc03340b788c207f405b8d6b02fa32f2106c461016e07f62298012816f32f405b810c806712042288453197a03040198d5e821b35a46b280051a1632f40158015021a359c2c3849900b61d443fd94b7098906060028d0b03be079426d8d44821b32f492280051a1600ac00a8471090203b467840778896004e0fe810d055204346af81fd197a004c03b804d002a175c42d82cd05a61982086c1fd041a0b3465e801300ee01340028d0b021a039469f80e31a52002c07081811ace02f40188015000603b47c484750e963594681855b043a35ac6ad8499066e35141c989d11ade35840ed85d880ef07f403b820d997a005442d407786a232f40028d0b021a038c69480e51a7e07946b380bd006201dc00a8003041a3bd402d87490eaa4234131c4ab1ac904360028d0b006200540fe8cbd021a3e220fec44f00250436086885a8027359c6b18015000a342c6b48f710eae1dbc05e850d1ece004c0fe41819ace02f40028d0b006200546b481811ac614347b881fd0eae004c13141818d02359c0028d0b006206046b28475092e087a0c0cd690d02359c0028d0b006200540c08d6b0b0e126479f8670830335a46b3837d1a8a16340c0867086fb19c40bec0151f12156c0be8d3e86a332f46a88015206e357a1a2c485286d0cde2c5818082fb001468580e50e8e1d243c58755033e000c0ea81d31ad6358425690f7216605f2086c7491c7a0f6408642b9800a3b1c6854067800a342c07280151ad20ae47b38067197907e60028d0b01ca07240fc42c3802a0c440cd8d5e857300143d58d0a83f31e3c0cf419b818a07e20c3c01503da078c69487af1a89035e7588ed10a01010e0178774800b005406b8d63030e359c0218cf1037635140dc8d3f039200142c280c703f61e643a58eb1197a1e5c3c6903528ae0ffc694418781ae358c0218cf1037635140dc8d3f039200142c2801508a632f401780bf1d05035e22580d681eb116465e40d78ce2010c67881bb01ea3512065c471090a1a4c2624043800a16140218cbd0196351406b8d67030302dc00a8f8906a21d346b5879b1f2d035e06b8d3f019635140218cbd000a35a405b8585002a000c7c487490e9a1d543cd81fb27fa07346b58d61094e3364788817d9ab6247c6af40d7819601dc0cd40cb808600140da8d3f0196060469440cb997a074400a8f890e8e1e2ca2b404380860952033c4591ac5010e02180bd016e05546b340439ad2103461380431a52019c0658cbd07fe05f406b40cb9a7e00142c280151f121d343cd8cdf03023512033c1b51a8a00d40028585002a000c033807b0ea61d643ec879b03f602840e781cd1ad63584258855b19b23dfc6b2885129e1019e23c84771ace019c6b24043806a00142c28015008614946b580cb036a35143d787970eaa01ec23b866a819734fc00280350b0a0054065807b0ea61d643c5879b21061ebc6a2820900d24632065c03508f2359c2298599197a514c6a24043806a005402187591ee201ec6b384771aca019c69f81d10571019e2ad81b51ad635147328154808700142c280151bde1e6c66e87af0cd234fa002c015000a019c6b180cb008611c42408cf1006a0554076cf89016e3e42021c0050196128c07680431a8a0b0c0c38069245e11ba161c4a30006139c613913c8087019c6b180050196128c00184e7008607cc2298d69197a39946b5855b03810abe218837c80871a0400280cb0946019c6b18c270086519483c82cd0e42) (ReplayFast.packedGroup 6 0x1a47a4842b081a099c1f08ea504c6440c4e3426784323d24216841d25863cc2131c3e11d4a440c410425f9e9213d436d86f7087e1134227810d0476089c674828084ab009496194808433086411d810c849b0a3c17742199e92107427a893d2016045c012826f09ea3d2410c916d089a10fc227828084333d2410c86ff0a6e0e8c0f7844d087e113c73f823e84330d3c086411984be15f408c421586c610ca106cbc10e4106ae0f18de4826732bca2685a2823f12c47ce862710ad046665581711a410206259918e8033007c00c8e0b23f9005604087eb023214fc5528015023214fc0408017048a08346428aa682330054040801715660464398811f156904665598119155e005404082090b46159c1228c8524662ad208cc01505aa020400b81190432047e1068244802b04cc040811f00d22d4400a81ab0c3a085200ac015002e2acc28f840d06d64a0a00ac5430dca2afc28f840d0029085655d8543155d020684e90350856020410a810511a606b453b854711c5020681a841d204a085408280eb081a012c27b86db134e005c00790fb26c60204416886923b1085681d909c841b13cc749417d82fa2b3456a81998c162b7a0bec1fd00d20034084820d01fa402c126821502fa203c308819882fb402c51c817d11de183c59d417da01607f4096819f02f9093612a8611049a203a12ac255033204c459d42558c1a183c0cc824d826223ba10ac0fd025a0b7c10a80690bb6346a10ac1fd00d20034084820d01fa05b40af816b049a085428f424da01607cc9ce81be842b113c654420d8bbe527459141fd8742252c4a181f98c222b520f4ce8d0381075665c8d4f1a45071e026827280b706b402d41bd9392005c86d41b385ee085484841b1870e425485041a186be236a0cfc069077106760968706833701a483a41938ae6218a0c3c53d243503b601480ec830307340cd40bd817a4232080d397020105f61b88a6c82f700b47e185a482ab04b474940d78496035a086c4f5078103d67a88829109e209c6e1866323a60e24902940d0d19035e31685e48197198c30792ac818f04b400680c715aa04241d040c7825a2c8a062c65f0bd5024604889608173193420f40b7881e16ac30587448153197c4e4409385824a3a03bc09300ee1cc421940a18e421b1c1e5409380ee33d2048c539148501de03b864f01221c84362908681231c6c03b808f012102361799433011a0afc012407780ee155c23584690ab642ac0f18e5115da43b433b82bd25863fcc0de863d058a110c213407780ee06cc2af86c50a0602440468152812306c4327848f06d217f40de407780d24a32033c1ad0cbe1c8c39382ad08c2016e83683d080870af426640418cbe195c13c4037950e1872019c9c9002b005c94140138046007412d400d8aaa0e92005c38f19190016054831104cd000e0018015000a342c0068d65001635140098cbd005600dc6b1844b07f611346b380c300b61d2471e803308e211d46788e75008e06dc69f80e5021e141c21b91290c5d00ce00a8013197a0014685802b006e358c2258d670186016c3a887fb001a359424b844d1ada35a40058d45098a131c2c38d6b03c600ca01bc0051a16004c65e802b002a0bac0028d0b1ad2143400a8013197a00346b283f70056002c6a287db1c7a104c23b8cf1036e024c7b34013889e35a42298d67001a35940028d0b1ac600dc28687b88017002c0208d670b16031c0068d65093a001468580131ac600dc1fb8473098a1fdc3f093f91ad1004e020800b1ace162c0e780051a16113c6b48013197901066b4800d1aca01d40208d63001612740e7806700860552033c15505ea002c03380051a16000c2528d691c2634a40c080b280cf37bc3a682b8808335a400581cf000a342c2c480f5002700ac29a400b9ad600346b2800b093e35bc6b480051a16004c65e802b0eea1d343cd80a1092a000c3d58d3f03d20b0c0594013801a359400584970081002e03b8d6f00ce35840e68d691ad600346b28075000a342c001800b197a00ac05f877501961d243a682fb06021d543cd8d5f108e004c0c381e919e2163469f82e11ace1ac42448d62801701dc6b780671ac235a46b5800d1aca001468580030172002c04882fb0602357c423829103d2354469f80e5016e0a7422c8d6d1ac617241fb87ad082e1f943b940b7800a342c6b580771ade000c0338d610172002c0488301108e07a469f80e5039a35a46b386df04a9002e6b4800d1aca0014685800b08a6359c2278d630a1a11cc05b40b99ad612d46b481f3000a342c00a8c27018e02e40628d6719e2357c01d813d0d3a0a7417481ed1ada0a440c9845904da35442f08d63218617240d5850d1241024603b8d6f00ce35846b481cd001a359403a87610eaa20943ca801319e21d8c3f0801503361a8c6af8d67053a11646b680911ac5004e0e680051a1600540098f4103360b340318d5e81970144065407780ce358418481cd1ad200346b28075000a342c03b8cbd00a200ac05f80cb90a61dd203bc25500ce358418481cd1ad200346b28075000a342c2868043197a01dc00580b708e6010205bc00d1aca0fdc0028d0b006e005420987e30ee2043a03bc00d1aca01d46b480671ac207341848043197a01dc0638040812300346b283f7000a342c2868037082e104c2e48471049a))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc5cf43b98dae0e9456a85e9003609ec19c83bb121e0a9c11783911e9e0dc419a86810a421b0436383a307722e7c5c080631efe12cc5cb8b9b1e1a42cc0f38b851706219ca7a91128773006c36386c104f61b5c1dd83a515aa243c153822f07223d3c1d18339066a1a041dc8beb00c63dfc2598be317ce42cca668bd30ea21fec43343b980361b1c360827b0dae0eec1d28ad5121e0a9c11783911e9e0e8c198871b0e3e05941dc86a91816078478943b980361b1c360827b0dae0eec1d28ad5121e0a9c11783911e9e0e8c19c86c51efe14ea153c3350d821b1c1d982a71e9e0a3c5c38c0d0bd230842598f0d02a22f541d1816503c22fd2153c5210db21b6c36e82a7085e422c14043a580360eec1d283b887770a4c14d83908773005c1d9cc1f051e31921d2c01b04f60ce419886c5045e0e447a7829b06e204b461a8b9d074a05342c0916c874b323434e876d1926302418380bf02e23e8a1c8c63d054d0dfe1cd800e84f709ec19a86d70dba0d960079268864f1b7436b926884f7006c36392f880370a1c18682850672006c1b2827a8037148400d8327087e3c3200dc01f00361b6c36e812b05010d9636386c5087e02cc8b6815103de4052193d4ab27690b7e32f884310f636fa05dc0bb05ba0c82162c0691d490a8e6e88ea5025a48ac35b826d8bda26f2123c06924cd054e31b947c829f468c1b6800681af49c478e409d85aa035c091404781ae092c023809d0c62339c19a8e950545027632a86310496178404e80478c62053c3188047273e026c673833504960af40a983650589054e2538246829f1b44a3e404784da0b7c36c8631225219541a683910b7a1b3c73d833504960bcc0238153029e43e216fc6310136035c6738335049636dc151426d8c6251f413684b304da18c4252923684db1b442dd86c90db24b8207dc19d077d037e03489bf01f62a9c0f580df15520674434873f025a0dc444e83d5155609b4956868b084a43d417d80c90932076c193426d81f62a9c32f8aa481bf037c55181eb0c5227d206fc0fb154e037c3318aaa81bf07ac06f8aa905be0f8c55040df955607ac07d8aa7084a0f6c136834d0796037c5524327864e0f9216fcaab03d603ec553822b224a2aa2115c60b0b562fc40ce41eb84560b7c0f58a8709bd08ae115800f155108ae1158aa31c5e189c37a80692626110c4808aab141e26fc19f8a9f153a15ac2a28b6d0e7a04c452983db046a06b49af90711a720d542569255256508ae5558a0f00d218fc4df833f04562a7437b887f01f62a9c3318aa10c1616ac50786f111c220cc2b384e906b714ec68385608457283c03489bf067e18fc07d8aa70cc62a8430585ab0de214841158901026223844198523046a34ea115c63f13120dfc54f40fb85be03ec11783a504962a8207dc3b315520d6c550822b01f50d6e1ad8aab1d0e2a941d98aa91546003c306911110c621844208dc30b2637241de865314a50e961d2800f15520ece03489bf11ca49721d2c3a524c62aa21d2c35b1d162a8a1adc06906b626fc1ec83f512d90d6e0348aa524564b8c55589bf01362a842d6862115520e943708017001e0d6c383886310b213a42218378874b16cc55443a1959e47745644397a2922d320cec39706d606721cbc19d0dc604b47499354864f1f54193422194e615340cd41c78db608840e3836d0a39006600c84dc872700643db40098032002204cc01901310e0e00c8fcc845b0064116437d803224921b9c0191ca90d9e00c8ecc86c700649f04351803237721a7c01921790d1600c8edc866f0064412432780321d9a184c019064d0c0600c87ba85030a0463042eb896a04e2174c11d02710b7e03492e285af00a41c642c98a3e146c20e8df126ba1b3c9dd42c3842a4e9a15bc2b705ae0b7461c42b7981e0b4c60842b38e861b6c6704281810a2f0212cc1df28bd095e1b8819e80df1d0c1b38f6a808b0114037403182d600c2079c38301e63cd2121c5e300b3005c30b40318062073c02c423983fa08e465f81010c162b520aac30d1b6e228a07cc4a7059103d64018b3e818b12f40624075803203d2039c1d502ce05c4656401981f222cc03a80730032218c42088b90c9222c200cc01902aa003c00c40f98032003c07c82d5115600644588fe5108621940aac155117103e645388b101f2218c4208fe511560acc00c800f08660d3454380fb0486095c12c8f01027d03e600c801701f21c2c4418549002a385c44f40f98032153c6eb870b025a225200cc8b7056e0062038c109153d006600c888700d20f64448406f890240a200cc28100e201bc03982b3035a405c27f81c119da0afc15e801909be03e493892b7206a06b427f807100e601bc67682bf057a00640349017035a13fc0e0807100e601bc67682bf057a137c07c847b245e4c1c16f40f9a43a046c2368024803306b40e090170dae03e4543846908d6487481982c305be49540f18fd501661bdc714910f0886006216fc1ad0382405c8f9856121161b4c17990b307990b0e12f82b9838245fc0f183728567225c1ea806911210a06159872d011e229c44d88b311620a0445c42b38dae0acc39042b780d211ec8b442b380d211ea140c07500de01cc3f78fe084f329541ea827380d22702136c0692455099e03482cd16a1097e221825e84c73acc179425f84be) (ReplayFast.packedGroup 6 0x514c5ee4005814e02c4002829901aa006c06c8b8502424e740734121800a0a6406c80b1170a029c06a801b037e035c073cb8102ce2e6206cc0a70162001406a801b01b2039c06b8bd302d23012073cbb7037e05849ce8bd281b3029c058800501aa006c0b2816b01b206fc9ce8bb481b3029c058800501aa05c40b2801b17ca035e36d86dd273a0d2a06ac2990036030c1d98c09173a002c2c2802d22b6451c5f481c9273a2fca061c6d70123243c0968f4e800b02c436b80a718ca001404880cf171e2ff438d86db0e3e1b740a8816b03ca0d2c106409180361c6c36b86db08a616e463040058dae029c63280b10036024406b80c301aa0a1c00180d915aa048400240d9802e319206bc0a70dae033a048c0b10dae029c632801b0122030c067c017121d024604884411e15030e5fe871b0e3e2e3c0a8816b205a0832058c0d9019e319406b8017000a110406c80cf014e1b5c06b8c65002e001424a80b115aa0484001827d050e304c5c780e71666083c62f8585299a030c768820481cf006c36c871b0dae1c7c36e800d02fa08340dd81b5221a2eac5f78bdd03a2039c71c87470f164fc2090c5e90966319a002c6c30d823c340598ef1000a055206bc6c503c607742b040cf814e1b5c142819f019e036436086c7115a4ebc06b81e10745033e10180cf012211047f940cf8dae079c56a80a7050a080c2c2819f06e20a6414780cf024208dc1158217171217a41de8b9f1e1a376a115cc0d0bd208ac6104217818653343a387511cbe1fec10b4237985e17a4644822b86223b6a090c6d90dae134c270813d1cfe04842464217840a1254051849b1e1a376c8aa8c36840b1b5c56a86d90992182c56640cf87662e74067802d0d023c341988b33092a321c061823683cf006c0f3400b8dae1b6c005420180121d1a053c0a709621b14255855e83cf00540abc0171919029e36086c7014e522c6f4815703ce13047d68ef11dfa003a0f3c157014e01b438d8e7f040a3bfc0f685dd032d055e0538de929161b1c38d86d70dba055c73f82171dfd055e36186c10d8e1b5c260833b1f5a199c7788ef5000a24dc77e83cb241a31ca053c6d70dba029c73f926900361b743628b4d028f0de400740a78d821b1c36280ad014e0eac2328147047a0e72053c06d0d8a029c142828f02ae07bc0f3856082af0574007815700361b1c36b86dd0402085e9cf83e084031b1c36b8c6f173630cc60e920d005a084c1e6805f20d21d1c5f38e5f01e1055e36285672701029e05380ad0d8a055c85891d10ac1055e036801b0402316c36386d7032e07941e68156840301b4120415184022f72048c6c30d8202c4002401b8886054404886d700360a6c33a821682ab1b0436386d7061e0c2c188839b0796483449b8c7282a3006c0488289053605449a886c7001e38ac0a48c6082a31b04363830f06fd052636d86d90dae33bc1da89e7058e08ac00740af8db6099c46740918122006c05780cf8dae19d406740af8122006c36086c502a202bc7a7843f064e39fc0a485810a7502be36b8ad50d8e02bc6e28c5b241a055400185e918ce12cc6ed40af8dae02bc6ed8217926e319a100cb8f02ca2ff20a8c151065a0ccc21f88e70165054636b80910dba49a2090c6dd0db21b5c00686c10d8e2654090830f061a0e6c4a2828f184205361188acc82431c6c6ef8134819f24dc64940b584263e847a940918db6006c36c86dd002e19d46498407012208041858c1f016a018c0078371033a31944318829108220ac09089c904620a1414c8c35173a0c1c8aa87a70eaa212c0678bb2824316ac156871f0dba199432e864b21f6281457e8461081a08c424882e11339018e03186650cba2d9a05ac0170cea324c36c80b501bb03745ad40b5802e0c2c15686db0cea324c203831f0e3e003c0ce88631052210456890fb11a23f7420680b508c21244067c2e120bd024600d86db002e19d46498407063e1b6436e8c450122033c4e48b5b16de2dac1ec86e11d26427c4c88863096e04dc577907b04a63b82067c6d9019e037621a8b5c819f1b6c20380170dba003c0ce88631052234405a80170c82003c0ce88631052173411790fb081a210427884cf13260f644fd40b595ea14545784091802e1b6436e80910cca16c432e8b67140a003c0ce8863105221041ec90fb11a241644ce840d02422bf2048c017188a1b6436e89c900c6003c0ce8863105204dc67480b501223f2c57b866315f102d600780170dba27241ec8371188a0c3410b8c34812302cc04880cf1765024618180b31e1602d406e8b9d0eb6321c01491ad0936087a031c3a916c1006e00d806302a20354198814c80c70a740a8401b82a20a740a8801b053209ec007801b02a20a6413d8291015e1b5c56a83350d021b6436b8c130006319402a85e918ce018c62f809104c20a9c5ee837518b63d948598c63045a2ff2153c5210db60ffc140427b8d821b1c9c7415180361b0436386d704f60eec1d28ad5121e0a9c11783911e9e0ce45ce83b9015e05445f483a302ca42cc60443b986620efa19cc27b00361b5c1dd83a515aa243c153822f07223d3c198833917120ee41dfcf0d1e2612cc79743b98d821b1c057815107462f5c859816517ed0ce613d801b0dae0eec1d28ad5121e0a9c11783911e9e0ce419883b902a20536789814c877b)) (q (ReplayFast.packedGroup 6 0x42fc5d8804518fd00867a5802129f502fe06a8c68812b110c1d589f881232e445cc8387010a14844fc401b802601e4065801b01fa18246158c29012223f42868c3081231b0c36080948037004c07e80790196182436186c101222f7c04a801b17bd0246009807902ba032c30480050122312c5c88c6900c21d1c7338e5f017e23f406ac50d18d902fe07e86c30d82178c3038e73187a31b40c883171c26036c0d58c6e8123004c07e80790196182436186c1012202560c786068123004c03c80cb003723f407e86d70322129406d8097002e2b542f48c8f0a1a31f2009c07902ba032c053800504fe004c06d818903062dfc5df8bbb176a129406080611ffa1d1c5e18e5f012e43dc5e8866d1779004e05386d701961b6400d827f11fa1b74006807902ba08bc0028091012a004c29b8521087602fc6258b9117fe30a46368c6917be0304030884d0a12072c1bb826b0e8e0cfc91380111cbe1f1c35f85e70e7502fe13f81910092057408880d7004a2e245c082111db1004e30486d904fe1b740ae80051e96008400982cd017e05fc06a80d7171a2e245c282b51701035e00280d717b62fec6988c2481af0304030874d0f3606045e98ffd17ed03565c88bff18d22f7c0179452817f47140f68c78812b01e4053801b012a1b14a1d855e812b1b04362853b02fe02545bf4091803601e405386c10d8a02fc5bf817f01aa14ec04840d5814e01e400d80d5019502fe05380cb003601e405f80d583de035436b86d907561b7400686091e9600840098c79002e035c17181e881af1b5c002871f05de06e42b8923081ab07bc03c80a70dae032c1d586dd087614dc0c880491336005c0758e6124d102fe03c80a700361b0436280910a7605fc04acbcb178a2edc7328bcc812301e405380cb0db20eac304871b0dba3d2c2d184a52876004c7e48f6f09cd006e03c815d0196182405380050db21b0c360871b0dae1b6c21e844304fe181c048817f031202545c68c5317b62fec61280bf1ffa312c06b85a30036315204ac079014e032c21e827f012206240bf86c30d82182430384430bc6057436c871b0dae1b6c06a8b9917022e1404a80d70b462e6c00dc2ff003616242928611167102565c48b810d821b1c36b86db07462e441ba809501be14fc50e40d78e360c740f7813505d5035603c80a7019610f413f8091031205fc02486c30d82182430384430bc6057406080610e8e1d343a78e851cbe1e6c39c80d501ae036410e81110049036606080050e3e0bbc6208c2317b22fe406886bf1ffa072c0088c3d04d63dfc2928c4281af0b3417b832081ab03040c4817f0092057436c86d70db61b7412d857504221afc6188bd717ee308c3d782f70b0a0abc16885f481231b0c36086090c0e178c0ae800516fe2efc5e28bbb1fa61d1c3a48e5f0eaa39cc5de8feb000a2efc16682e3000e3aa47e784711dbe2f1a03cc0d50196029c00286d90dae1b6c5cc8c5318ee03040178fd30e921d540488bcb04fe1d0c0378c3101d20b345f280791762067c0dd8371109a3012048c02f0db21b5c0be85e30886035c5f281610121035e0028c5304fe08d461883710161035606580a70dae1b6c25280c301aa2e4c06b8b7f0a1a02142a38aa881af001436c86c10d8e1b5c36d871f04fe1d0c03780e901d62e041278167170a06ec17790f70746067a06ac0c3000a1b6436d816901ae09fc3a1806f01d20b345ed8bd705f2035206bc0c302e205bc0b486d70db61b145e28bb5176e09fc06d81b11776035c1c7939d0b32158206bc1df01ae1b6436386d70db61b742218239001a23f456a84d70bd22ba45e883d5081e09641e58a8481af04b43bb844302b1035606a87bf0e9601847e9816917c1035606086c10d8e1b5c1928685033e04b41d1890f02d205c45f5896517a5032e05380050db21c6c36d871f08a215445ce8c57191a00bc06080cb092609fc61a82f91fa21d1c3a4874f0eaa1ce406a8eeb00dd03567338e5f01aa001462b817f17d209fc61a8189181221341b880c102ba3ff463881cb05f2014406b8cdd17e606e47468bb3123e311206bc5210a4a50ec6488c811eca3f6464940d5800a315c0bf8be904fe30d40c48c09109a0dc4060815d1ffa31c417c86c30d82178c3038265002221542928f651921032e2288551191a029c36d850d01960eac0f540cb88a232345ce816f0aa2143439a40a7814e112c62e40b589520c6c33c40b185f24db47e840a7814e001436c871b0db61c7c36e8c49171e319c17e802f08a20aa4632821b0d0a509416691a306da2eac10682d3094a30ec63083130a1a05bca478926814f001422881a70551021e017802d182d006e53c8086800b00141498289014e01b414d80b10d8a065c00d81ed03ca158200dc01b232a0dc45fe8003171e304c63080bf016a027c1838c67027a4d6c62f40b1814e0574002801b0d821b1c36b86db053618f4036862b05120a4c5c780031826084c016805f0e8e397c0588c5b1dfa03c45ee910d20d2318414083cd0c0a14fc90640b183fe0dc48aa8675060e319a053c0a7000a006c18f86d70db60a7414d863d0c562e3c63080b106c2174448780cb04d102c638d871f02d205bc5ee910d0419029e002829b053a0a4c5c78c13005a2e3c5fe801b0e361c7c058820d01ae029a058cbfd003603f40df939d014f) (q (ReplayFast.packedGroup 6 0x2f6c071810f00f60014629407b8a7e0212030c005177e01849ce8521010a314a030c00518922efc3c58bed037e039406681df0362312c18281d301323e141c18c551872211c62c404580621d243aa8005008a2efc0b78c52808b057400286d90db61b749178045175200a47b8807b189a11c43c3404582ba1b6c36e800524d606ec0748bfb02ca2f6a018c0050db21b6c36e847f189a3d4c71c805d1d8230445d4802b02ba2efc624806f245e023c3c3401b801a004c0028b97185e314460c835d07d628a2006c03100261b6436b86dd00360184643800d002e021c0a68005002601141ae80310db21b5c00d8061190e02540438f530e9e1ce413f8c510db61c7c36e80b505e60bb46db823f0756031c6358bc91cde06ec60140958026006c62f4061851a317a00dc005008a00c4363871b0e3e0254053828d01420b3400d8db71baa0dc411f83ab07160f340308c57183e31c45f482dd03ae2ecc0dc81b7092604bc0d14061800a1b6436b86db0dba005c06381fd00c22f6c5df8165036a2fea00dc28d000a1b5c05d80170036030c608401b802e006a05dc00518ae307c1678c448143029c1468095000a011401886d90dae1b6c38f86dd014236dc11f83ab071602ec00b80b5018e07f417980bf01871a2456f40bf800a2efc5ed81bb02ca2fea05dc00500260d740288c57183e31c45f4802d05f6075c1a88c932322320424b83668143029c146800500621c7c04a82ed016a028402240b58db21b5c00b89948143001462b8c1f014219d464940a7812a001402280311892304c050867518cd006e36c86d70dba006c5664095800a09fc624827f0506319400b80618d121b5c56f4045808a09fc5c74045806202545ce80170dae1b640028b8d00262e5c3448b6511961b7400680c90e3e0aac5c380a7075e08c417982ed0f8236dc5ca823f0716125c5c88b8105f6075c1844031808a00c400980610bf6180c6438c930142307c13f8c64814300b434382fd05b65092030c0310141011601880050c56315a018c045000a00c413f8c48808b01140028031171a004c62885e3182253343a78277102e02d2022c0050062004c62886830c063162018c01300621a143448603191100c601885e3002609dc02282fd00c209fc05a800506ba206c3a88f530c063082030c04505fa180c63340458bc600c4009827104ee1b744e5800506ba182436c8045010e018415582431072206c3df8751064a531c71c82cd0056053a030c6d700c202d6007861680c3206c3a8806102ba067a043cc1904fe317a022c02d1fa250943a7823114f500c60098b970d122e64009871b0dae1b6c221844106c20bfc777948b04ea02ca009c0050db21b5c36d8013008a18242258031171a2e6405382a5010e180c2218b9f0d0a1ca45b24087802600140228609089600c45c680a7054a1b6436b801716ca1a1405a8b9e806301142258013000a1b6436b8031182231342e48017159900c60228609002600141528013089600c4060804500ba1d3c40b80870bc6180c1218685184231f42e480170c29021e009844b00620304022805d0e9e1ce41948045002e1b5c36c80870c12004c00286db0d8a02ec05f83131b6e156411c81f106c102fe36b86d916ca001438f86dd05da0ebc7228c208177011400986d7017e02ec05a8c20817f182c0fc40bb808a1b5c36c86dd001a0f5402286090026001436b86d90556021c2258031018201743a38e85094a1b1c36d81b301760c4c6db812d070a15641c58a850472030c1e684e302d205c48e88bd2817702d462340878026112c01880c1008a01743a788170e72306c63b85c9010e02ec05f86851c8a323a05fc6d90dae2d943d1812d1b6e310205dc5e30c06184c3428c8e814f2e1c2e48b928123001415b8ba917460b3c5d34087808a18240098090808b129402284511919011604380a7008a004c00284510896315c60f8031018201743a387491cce397c3aa8a29186a02fc62287b51c8a02ec6498643190102fe18c8c1f000a315c05f80d11e4a2eca05fcf0f1f3243dc66c8c9117d204647658bf2817700142288c57248a3c1c23891571765021e009844b0062029c228800518ae030402e87490f3e1d1c74285e3008a307c0028c57047e0a946db8845188a08441678086814f11445ce40a1973a02561468b8e808b01140098451000a2e7460f8c71191a00b415285f304ea180c6048fd50129011602286750026114404ac005173a315c60f8c711922324c060802d05f6076c2508366812300141524087a8a206ca022c4a700260014225803108a231ec5ce8c57183e030402280db0b32139c238805d0e921d543ed9157176638c464083f708261c6c38f8c8d0a1a01e60dd8492808b00142288c57173a004c60f80c1089600c4604805d0e9e1ce4152800518ae31c417d86c7232639bc05d8c45059a2ecc1898dd501a203e41e64031810e2e4c01c8b86804306ec5d1401b84622732009c44b0196005c0658609094a01e405383ab0042006c00980fd0dae00c456a93cd0dae0662018c3db0d861b04363871b0dae1c7c2218607241a02841e6831720d25232010c27f014d006e053827f002601e40ae80cb0c12029c00d81830122025447e83ab017e0084290843b0a6e05140428e611916301461881cf000a314c060802b00aa017c3a382f90062) (ReplayFast.packedGroup 6 0x29d404591b500522a441a08a9880372fd402883471eee2f5460e82011d89002e36b8027185d002600180010062003400986d7001230bc00d8bc9001606ec60c8929175d006e00d8031002600340048c2f0006000436c86d702fa321c14b8027806a306200dc013001a00246178003000200c42f1801b001601345e4400b800a0d7436c86db00de06ec166807f175d00260018021000200c400680050d861b0438d871f0d12009c2f184430c56181c220800b054a30d402684930416025c004404d8dae00ac12b80b0804f00c401086870d12000c002801300020d7400686d7004e19d461b80351841012636b803584ae05ea013c71b0e3e0a5c61a8c93004e1d1c71c805d176600ac03c402785f20a5c02880271922126404c8ed3066e31c45f981d922ea2fa2013ce5f052e12d47a783711df6463c62240098d821b1c36b86db0dba422c07493c7033d000e0108005002600041ae8031001a1b6436086c70db61b7415082a90c5600d462f80030d0e0be463380270e8e1d247338755001201346318f770736012484581bb085e2eac1668f5c80931c6c38f820d00aa0124657404d8932013202ac0030d821b1c5ee839f01c605847df8c5b03c23b5a004c0270e9e1ce43a38013001a00c40008021000a0a84154862b006a317c3438c6700060be41ae80510db21b0436386db0dba2ff41908009059a318c2178f772116316c1cd8fbb22ba2f72013c013001a00c4000800505420aa4315803506ba1c6c36d871f0dba38e402e8ec11756009c015820d025606ec1c0404d80a23b4c19b8bef03b206d45ee939d009314841404035800a0d740ae8ec10e9e1ce4117800506ba1b6436b86dd00060be419082cd00520f644e68e8b138900a636e825080430014009800106ba00c4006802105420aa4117862b0006012436e86d713961b6c56f80df121a2b4c2a681090dc6265a010c03100260034000802100521b5c36e89cb0db21b6c01a8f4f06e205ec56f80df15962434096819d0212064a024c2f902ba3b043a7873900aa0c9201ac005002600041ae8031001a008401482f9009100a6002835d185e2fdc01a802f005200b46158ba502ba1f047608c31185a1d442c684971f1900d602e874f0ea21ce43fd885f10ce30a4619803507563d948d98c36806b3d3c1c38bd702ca2432016c6d90db61b74013802b005e00a40168bbb18562e94606812b037201bc8558f2280430014009800106ba00c401a8055004201743a78739065500860158029005a00845dc4035806a003436c86db052e01f461a804d059a021c7a7806f025a22ec5dd4087802600346178035052e0014000835d0db21b5c36d86dd02ba06247608bbb1862117c3a8808528461fec290847105fe1614265404d806a0a5c006807d186a004c617800500020d7401886d90db6021c0ae81891d822eec22f8751005601341fd87fb284a10dc0518f62810f3d3c09688bb177606ec5d2807f80523b3a03ec035000a004c000835d00620be402a83250f7e1d2c3d48ec108ce057404340558dba25fa01ac005002600041ae8031001a0a8400182f9006a01260ae94a11d8100d636e89cb0e361c7c01a820d00560f641c640358db21b6c36e8049025610bc0dd82cd05ae2eaa000c00100fe2dfc03e8013172e1c6c36b88c9171e06241d58b99170a16340078b56800301fc5bf807d00022e4c018800d17120be402a8013172e032436d86dd006a2e6c0538b9f093602542398479172a2df42ad926b03762e0c07080e928ea3962053c013172e00345c4805500620be40008b9300fa01fc5bf86db006a2e6c5c786c10d8e1b5c5cc845f06c218ac29b8f7700c102565c7807f16fe01f4018800d17120be40098b9701921b6436d9403098e0b343fb806f0f522e1c2d2808786e23d3a01ac499045a2e140dd8b7d08f200d410f407f80fa00045c986d70db62e642868085165a148400a407d80262e5c0188689173a18ac3438675173d01861d18f4e8003004c5cb803100021a2404a8b9c800300c4030804d010e2df4053800d17120be40098b9701921b6436d83250f7a1d5403f823b000211c423a8f2328122e52000c0050e3e021c0098b97006203240308b7d009a029c0068b8905f20c943de87550f8a1fec03f82ef280601f48d8849700022e7c5ca85e3232101fe36e86d90db6508c238807e814f1b6416682d30aea2e2a043c0610aa6021c0098b970f822e5424b8061006200345c482f90db21b6c344940308e20fec835409587f20182043c061009a00c436c82cd0aea0b445c54061801a001422682a4808b211c1764031802600146288b8d06ba00c43a6879b001a1c6c36b871f0dba01140308c49010e243c04a82a50c56314c0a485a703760bcc4f640958dae243c36e800518920a5c2ed8c56810f00140bf818918a62f6c77b8bfa80c3004c0028c51171a0034612835d008a01840028ba900621d243aa874b0db21b6c0e1885b1f2a03b405e82cd189a11c462783fd1e360dec8358c55056e12641a78e03189501860028bbf002631445c6800d184a0d740308087002600146288b8d06ba011438d88c90dae2b0c0028c49005600c43a48e3d012a2f6c071810f18a6028629e8084812b00140c18c530b1a2fea043c00f000a0eac6244061808a1b5c4878005177e00ac01887491c7a1d1c3a5805100c2)))) (q (q (ReplayFast.packedGroup 6 0x1b146478c5317ca322c64182fd0942014c0ec86870192157ca5b8344800f000414f8c60800700040048295000e000c00080050db21c6c36b86db0e3e1b740088013010a14842298455089e307c63d850d13be2c6c118813b130601ac78f8eef0089004e00880210011004600380030002114c227800b00261824002871b0e3e1acc36b86db0a1a00445968c110d123062009c0850a421824002871b0e3e1acc00180010dae1b6c6268c750d1204ec46488ba80231b6436b86db0a1a172458d400b8c12001438d871f0d661b6436b8c530016306a003c0030002001436c871b0dae1c7c003800d18a6306c6468453089e1acc005cc8318ee1a242e48b64800f0024000829f0002001436b86db0e3e1b74005801105e6001c0e2806b00260e3c44482030122517c4238f1e8027000436e86db00d60024145943f01d2007c917803d0d821b1c08a8f7f00c1001e38f800500220bcc00580030db21c6c36b86db0926001c4c588891e8a110c4ca40118dae000c005890f000a1b6436d871f0036004c01380111772172458d81010a823d1407a84430ce90046000803b0d821c6c36b86db0dba48bc0dd943f07fe007c00881150b460e3a013c0010e361b6c38f849303760ffc604816717d1004e00086db178a06ec1ff8c0102ce2f82003c00517722efc16e8006800700240018012804300840004003804e00ac004800100060a540c680050dae1b6c38f838f015e52ac17982ed09660c5c7eb402b8002114c78f40278cb6159c0138029802e43d2013c0050e3e00240008003052a034c0f1884705da063436d86dd004e176c014829f017500a646c854d1309009e00480138002000c0c686dd053e176c646400380120004001801301fa009c00581bf00224e7414f8521010a3232013c009000204b40368f4e80430a7c646401380120004009818503164712009c0030002002438d86db0e3e00447a7829f025a0ffc24940118012000436086c70ba63a047a740038012000c36d80010dba1b1400581c5004206e42b0400381fa004436d865b000a1b6436e80030026009c6298c051916320c06481cf0932301c54f89c3021207ec3ca879d0ff6131420788c116aa0e4c6e340278db614343ef8a9e8043000438d871f0dba176c22a849280271b6c00987df153e006c03d8bc48037113c0004013800231dc22d815680231c6c2d14009801200040368c61001a319400080050db21b5c36d838f0886114c3f38238801b1154000400b80da0002004c001001211546324009800a31240018c5f0d12173c36b801715bd000e2298001800218f40028003171a002425880010d021b04363871b0dae1b6c38f86b30d563d14272800d00562e645c08b91004e2e241d183750846057415481430f7e217c5c281e328be06240058b8a8007002425880010d02001438d871f0026000c272844b08a21aac00d802b002231a46268be1018205a47fe8ec118561d3c18d87391a32217c60040118026000c2258451003600140108bdb02d20024258800109ca1c7c38d86ab0056312c017805f0e8e399c72f8029184a3efc00880f0805300a40014027800a000438f871b004d008600484b10002000c27280050e3e1c6c22886ab004200ae18e898c8043004c001844b08a2006c01080298002001438f871b08a2009e77486aa8043000427086810d821b1c36b83a3004230d461482fb1d920b3401340218d8e1b041d1802f00021a041c6802102ba05a47a78bdc804303040108be91ffa31c2010c001059a1b1c36083a309c21b5c01080278866005c9064021859a000426c8005054a51b45d682d3007e30f200dc001000a1c7c38d86ab09ca00243408c7718a62f947e980c10e9e3dfc39c8c6d10be30147ea89b3063605747fe8c30802700040028813001b002429b81ed0002001438d871f09c20d0a005cfa716fd0026000949f0007000400288128003000c004800b0312004c38d86d70db6037c0008bc91906028403d88c91585000600980030012002c000800506ba0574760874f0e720084018800d0d1206241d5871b0dae1b74464801b004e0be43ee82cd06c9009e61a82971819006e36b86db0dba0b6c19082f505f248745dd8c31087e0d7c157400b8006002400983ab02ba0004018800d001e00141ae8327059a3b043a787390642027c17c85d517ed00260018021000a004c000835d0062003436e8009001600ac02e874f0e72006c15286090c56009c6018c1902d60682013c00506ba00ac02e874f0e721b5c0138bf7006a2fd2013c6870db21b5c0b5890f01f6218c4148027129246646e440278db61b5c48786dd11b600141ec8e6f1b9224ac4a788d910562bb448d401b8dba0a5c00d8689181230d40b582f90fe2236a00dc6d71806321c0b580ce801700240018021000a004c000835d0062003436c86db0dba002c14b801b18062f24845806f275a03a407582e317c615c40b2819a80371b6438d86db0e3e1b7434486871812124c61a8c93211601bc9d680e905c6020c5f48c4522ba05940558c711efe3242005c00900060084002801300020d74018800d0db61b7415286090c56002c5fb802d181a2eec02e87490eaa3c945d2926b01d2514c5eb400b85f2002c34380050db21b0436386d70db61c7c36e804917ea30845dc801b1e9e30541d181cd01d24d6c935812b2756) (ReplayFast.packedGroup 6 0x14cc1784017802a001427c8069001a3a94002801504be13dc0a34015801a01a493392d3000b00a401b8015001a241c015854d000a00a400683f500de06b400b800f222e0f6c1d08aca80570034550400580be01a4007802b000a00c41514005802e003400a8cef1c3e21ac41188690e7e00a41668acb15762a444548004806300a42b6800f002a01a4024402b802a00a40348657011e00ac19a90ed15da29d49d780771cb500ae01486570e061ccc0104015805200dc00a83d500d2003400b8a59159e2b24007834d0dc23a4c1d5886310c221046e19067158e49641ed914d2082159c6678aca8053048c01486e100ce0b5400a8069002e3a4c43488610e7e370c1ec930124ae22140184029a4e6005600a806100d200dc93a401580d2018401b92e300c201a401589cb002a159c4e4865f0051005603489cb139201e400a854d09fa236c801800e80f3387c4308dc30dc200dc034904107b60e5c007406f801a0b12030c069001a2712015c0610e6200ac006806105aa091a030c069001a01844e2406780d20034933406180d200dc5a8405f801a2b3a018d2b52082145403392ec801b003427b800f001a24f40068519025a06744318829081a172c2d490fb2206003420e8030806713dc09f400d801e0034030819d01be00cc432806904da0d3454a8a9700be1b8416f4033833a218c414812d08421ad4019405f80c2037c096800d15c22a6c8399089048a017c4884033833a218c096840f026e01a4019406785f6076c1b14061825a0674431882900c208bc0068067020e04b40ce88631052436c54a4067825a0674431882900c208bc86d8aa480c3018402283f500c200342b680690b8e0a8c024c34d09be04ac966403180622b42022c33507560b9a006c06f001e0674431812d00c2195c381808f001a0124117804509b23b8420680fe8093023c32b832f00890036030903b00ce003c0ce886307aa01bc42087ff025a1c0c07e8111023615cc006800900921ccc04781c10cae135c2d0855b091d0126117907b055a2bb4047865709b2012412e84610c363f7452e400d801a010459280de80df019c007819d10c604b4030806f203203f42b9822f20f62bb415e81ad222e42ac1f490b308d217ba021c1a50352023c32b90ed04c6010a03ac10901bd01be007819d10c62104096806100ce0f54414806f0dc2135452e406f80ce003c0ce886300c20f540cd903b108220a40968a73044204241e984d51511019e007819d10c620a403481bd045e21044e480610b5a04b41ee90fa80c301a4007801700c249d437092e3169a0674431882904524bf426785ad21f6234486d89bd0a1220ba030c069169a40ec09187eb00c227cc033834d1c81019e030870300d2115c0cf8933090627b2030c0690e562d3202fcafb001b003c70b8207074e018402f8549245610fc0064061887e08241d38207001a374202fc12d03e644dc2b3814b0dfe288a02ec001287d01560d691f323524aca020c0550082239402e404180d20104508912500a901060308aad1572017c5578ab500ba0b340208a8d00aa2284717863f280e2ac4365860b00ea1034207851901bd01864e083d514aa017c5578ab30b5a2ad403082ad1572019c71b88430ace4d3c41f4061835a161402d888b079e12b409c405f80ba010402a82790c66137c089880c8083010402ec96f07b209ca020c041150e2aba020cab900aa01a44e083d507b229544b78657011e4a748b48ab515660104304860b156206b489286f503824c4c938844724aa387202acab700aa218c0ce800e80ab2adc02a890300be4a7c206805d155e005c41490fb1565017e55b805d155e005c03489c101be2ae41b583d91d2625bc4318829108204dc54684d51565017603489c100ba2ada02ac15d0e06003c02f8aaf00aa037c79b8ab904f20674431812d24f62a3403b8ab500062aca02ac05f00aa2aba02fc069138201761ec803712dd0156381805504e500168d385af1d6a128417e800480ab2adc007801715660674431882907b243ec86d896f081a08bc28c851f009e04941ea826f14022952000c00102e5014600080f6809b00042bd404980020da2022c001057500fe0008408807b0004854403b800242ba01ac001174100c6000937c805f000487f402d80024aa2015c00120b9009e000917c80430004390401b8002089a00cc0010d3d004e000859c802312c4296400d91861802002d1a7164e00140e783008017061c95240098002281a003c45f16e210e421b4005819207dc2ca40038082133a000c00108a6000403680070e361b5c36d800d0006110c22080130b723fcc1c740038002003400180050e361c7c357806d0036001c36c86d70012316463e8c891926319c3448777052a2d942e48c208013001c36d8001001a01b400180050e361c7c35786d7126e101c3bb854d18ae2544643400780060004002871b0e3e117400380090006000436c86c30d821b5c36d8c8d00da0ffc6308bcb0516181c0be400980060004002871b0e3e11740038009002230140f1800101a61b5c64680570db2113c25884530166004c47e806d02fa07f46308179052a1e0c3c4800b07a621b2009c0030d861b049eb40118006323c0028c53191a1a145f2805305fa00040e5844f08a631dc641849b06fa11e400c8bb0801300042298003000a)) (q (ReplayFast.packedGroup 6 0x96024806f023a003481a841d085a018c36784fb004a00c465d80a080df40d420e842d00e20b0a02dc063117e1384930806f00b5026e02488e8811f1994047859681270214020408f87b219943318ad9012625da015c54b00550046159801080e750bc008406f918a0042033c28b00210166039801080a301bc008404b85320042021c28f002100de14a8010805b0074016403581462d32016c01100b200dc812806700ee01c401b81bb24e22cdc9d780350e3a01e433d843d005900de008803500d2019c03b8071009202b493893af0e3a01e401b81bb036a3b8c917867b005a1b4422394bf049a3a82016c01100ce00b43038e61050a0bca01bc06700ee00d40248071015a02cc01b9271087a11bc033807700e24ebc9388035009202b40598037008617fc8e8820f03c6158a021c01101360a541248e26806f01c49d78067011e3b8405283fd006e106c0e18aed21da010c2ae85c300a100de0348071009602ac01b907a81670044033807700e201240569271275e00d438e8079265a036c81d808f23a2070c0348ee3245e02ac179907b050a00dc2148fc91c363adca5f4037a45e01c40338037025502ae0088067051e092473090ed006f0b0c2e1802c806b004401b80350166049c05540b3a04a00d2055c079006a02c4033807700e202b4938903b265a30fc0d780ab169900d603492e300ce01dc03880b1009201a401a80b2815f01c4057403593da115c0569271169a00442a581ad079a1b4c07980350886495489680408167019c03b80710a1502c602c8010808b14f4022409f869606fa048c6eb09d615ac70740618b56018c020890501be13ac8f08859081e492c32788fe808b40146fc4011813e001c03086cb008a0244a1d80110abd02be79990b8815b3dbc7db40ab842a51c41608ff2814f475c4e740a3807a499a006c00d08923d841f8409d8a96037a002c09d000902861f78004813f0ec400240999f4a001204bcd9d000902568428004812723940024091a54e0012046d4070009022ea0f8004810f38bc00240859c220012041c639000901fe8b4800480fb2124002407b9e72001203cc621000901de388800480e71c3c00240718e5e0012037c70d000901b637b800480cf1bd400240638e5a0012030c7170009016e0028849046501661db800480ab06b41f6404f835a0f3a026d1f3256501268928004802b334c0d68015069101160948004807f001427b8519083a003479c811f080900de1d68004806b159c8004015802a41c2017c635000900ae03889c2804317a488a894d00b1007e2a28541153d00763148004803718ec00240078c7e00160038005005d00561ca80ad1c41004e0078564801b01a4006825f0055003680586f7262e384412f806902821bdc00984f5210a042c221843f038e3d24226844f021a433c00d82a5098237146ed88ad1c8e51c400a819b023201141eb8ca3001a516c305823113b5005694983d70335004e0349125043200aa007d3070ac100160d68013000a49144464005800a003c0e0801d0416005200ec3cf079a0af43698ff30aee1582007c0050112020c00e8577003e15e4007401f811200740418014803b47cc2b0850304a9005600280130aee16dc01b4013800a01a40094005806a06b400a8005260500560d68733004200541e79197079a0af417286d306aa07040e185650ac24c1c256801d243a495412f812a802b06b400a83db006e0afc17283c30382070c22381e1003e22342b28f270a061414026401f803e11848f580490dfa00fc983846f23e60136938811b004900d601a80770e65011e2c0857f0165004e004808f0cae06b40e190ab0412166c00985610a2e3b82022c07303aa34f40b28cca8063088c01840338a7a0e62018c26f044900a629e85ea804716b428790e110020cf416f40198ace429a00bd46920ca4102003c0690055001603b8037066a01a41e3800506ae15b415f83c7000e07bc1b740078ca20bcc0418315000a0fcc1ef80451efe0152002c335000e001473e8018800f00140f080070066036c1fa820e800f078439893a0800b011c00281e10ca20fd4034800705de0bcc00f8017078e08bc026804f00ee008c95e8029006203f42a59344809b00641d5805a800f016c1f383f5003201a402381e101063f5c044808f041e005c0c68b33087e001c02683de80b707841f9831521da00de922805a80330064017c069006d001e7138006803300641ed802f063a0c541f386ad28620654304822f000a1894024801f06460052017c3f503c201841079271019a194417783c31ede01dc3e88cd3022600ba030cf9b03c2081c030888d1efe0f7a030c395251900661fa81e101b6083c036806106320064154406183c22cca019c6511d4d005e00b8077006d005e01b8c9504be00cc00f80b9000a005400b804100c2097c26f81ad23521fac08282b905d23e2c027819f079e04c41718d2480c30104014856b0ca21824352815b0c460122019c03704be0d34019405f8cae398473f808c800b0014566404f800a243a024c00515a900de00283e080630014554402b800a49a2014c0051585008e0028a98803f001456d4017800a287200ac00515c5003e9e880b2801b018c06e4005800a01a4006801509f2013c00b800f1d4a06bc00f802304760afc0498255247a0b246e581b50372) (q (ReplayFast.packedGroup 6 0x942007c007158e003c00e8000801f001c03c8ac68013018c02c8000800f001c0008093001e002400380010162004c2a0853d002e2412007c011001e001c0048015001a000403180950de20cfc058891100c2005e1fa888e802b001c0008063012a003c0048013002a0102008c00d001e001c0008063000a02c400480950022241c02080df002b1bc42758131002d004600a8906801f01240028a15001a037c003800100c6012400785b508ad003e00483d9001e006420780070002023c03180950092257c02083f50066284a007c0491419002600489c3139e01c400289c50162236c0248007010e02540008027002a016c270927f00763d94a2691d71a6d00260068005138a02c446d80df0012103c00389bd0002020c042865b139e15a40204009800602c446d89cf010a003406f854b0082009c0484005800a00bc0004003800e00060588003000201a4488890d001219540cd801106e2242c03f8905001e00e2008c0010135003e006865f01be14f40198029018a103425b8ee111fd0026000806913d9000e000806913da00040cd80090002241c00789111216000c3058909005a06b4855400f8002002400680df1222241c47f840f001e241425e8389008a24242218040801f003406f80b7010e2422004c90d000301a4006800900ea0002004c00f00120124053800107b6022c07e815d217206b41e692212829003e0078013139601044e189cf015215a2007c00f00120dc405383db011a1b349af40098022002400ac00d0062037a004c00f0022272c1b88009005a005408e81ff1e9a05741b88caf003e009c69d401f82ba0dc4657801f0262270200fcd2d0d0a34f200ac15d0012003c1b88011195e009c69b4011801200b40ae800f06e2000407e808b00fa02b426880af091610ec229804b006e019c03282c30022368c0818da51aaa00846b84011808e270a004c15d001e0dc400080fd0012022c008816d02c606fc85c80551a390046004808b001e000422189cf02ba03f41b890b9037e00440af89c71a6e023c1a98d3c8023352c88f83ec8013000400889c300120034015801f13a9002600680df139e00240204011801e0dc400080fd02ba01c40088133097d00460388764801f01244d04009a8de057c8294001801a0044012804900d22724000808b0012005496e800f1352268c4d293372081003e0068001011601a40248011004a2724004801525ba003c4ee89d50cbe410443c887b10821f3c20a8e1513621aec19e8647055a149a007c001011601a40248011004a002400780010116010200ac9ad13d600344f0800f8a82435c3fe87cb10120b62004c9c9139e01c4053800900264b744e58041137a1504275898100462712000c011000200940348049014e0f6c0ae800e8027003406f400f801a0052000c00d002201a44e18049004a057400083ed01be00fc4e74001801a0574034804d245e0094000800f005a49c4224400f801a0124026802500d20004039815d245e0f5c0258037287e2bb407780eb0025000600680690092057403e871d001e0004683809e80030034036806902ba0f5ca1f84430002113c402400f801a01a47718049275e06ec0078ea10596010c177404d801a004403489c3013a3442023c00d0a9648aa018c5410081009e0348049134204c4020402580d200940458b50804b003493a815d0092004496e80df1342256402084eb0a8204c486b8e3f0ffa201c0d688090f1214a40ba856703e60132008c049001a0094013808b00821bac06f854109d601c4008835914360f5422b8a090012286404c8a0d142a008e2078022804f0094008802700620034024835902ba0f54504804707b600569af86d32002003c00a4047801a037c1ac803fa09a00e60078040806300441ac804908ad009e00880491425009600880198092287a008c00d01be004402081310de613ac2a08017a852202c2954011802e022c0ae835906e20f545319273001f003404a84fd002206b42bf85812442159481c922f06aa017c0074017801a037c1b8835902ba005c3c087c70ffa2074913822f21ae0104036808b0032152c03b80110afe16040124019801a037c86b8041244e0d641b88511225613bc276840d00720034045806d045e057404a8011012e159c2bf8581004a163c2c88019096e07cc672844308be017488f40258e3a374499a8e7f28660bcca0282b08033159c2c78591096e130c25d81f50886117c02b804b00ce01ac0bb8103008e014c04082f51aba0dca008c4fd0021005e00686ed01be202400b801901160104098918680330d645a8800d01be0094702804106b2057400c8ce52472370c1b8930d09fa159c0084019801a037c0128e05008200646e186ed1c321c941ed8031011e009c5694031a61a48145688027805a11141618089035a0702012cac1157e0f5452b8359266a20ec6e186ed20820f6c012824b15761c8c156804e804b4cd441d804f055a51a439185a928f62aea00bc00d1076370c37680df06b215042a58041011601f4560871d1ba24cd400b8abb157e1c8c82082ad07b6013a00bc83b1b8611f40a983550b52005c55f401180da0d6a006c03f2076003481a841d085a02c403480510e3a13dc812801301d606e499d8011219e0bc45a6400da06a1074216804900a201bc08e800d004a146c9618117004d) (ReplayFast.packedGroup 2 0x69000a0024001800f007a001c00e80090002000c01a80090b69001e00388fa8007002c34080028017001c0058001003a2b4a005c00d00120214020801b001e004406f80070026194400a8a93157a002c56b4015801201ea009cb510023001c0438ad307ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35186 : (runProg 6 (evenMask 217) (s35186,get4 s35186 0) p35186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h96 h99 h100 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z785 78),(R Z5411 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1695 65),Z6318,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u99 Z2656 99)⟩,⟨⟨(R Z272 u14 14),(R (R Z3997 u32 32) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z999 84),Z5572,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,Z2878⟩,⟨⟨Z444,(R (R Z4828 u32 32) u96 96),Z444,Z444⟩,⟨(R u7 Z1143 7),Z5755,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z7044,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3069 u127 127)⟩,⟨⟨Z577,Z5270,Z577,Z577⟩,⟨Z1369,Z5962,Z1369,Z1369⟩,⟨(R u109 Z2440 109),(R (R Z7693 u28 28) u108 108),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5460 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z6398,Z1743,Z1743⟩,Z2697⟩,⟨⟨(R u7 Z315 7),(R (R Z4433 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R (R Z5611 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1997 7),Z6749,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2920⟩,⟨⟨Z482,Z4862,Z482,Z482⟩,⟨(R (R Z1203 u20 20) u32 32),Z5780,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2189,Z7200,Z2189,Z2189⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R (R Z5314 u32 32) u96 96),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨Z1392,Z6030,Z1392,Z1392⟩,⟨(R (R Z2502 u108 108) u110 110),Z7790,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z5496,Z895,Z895⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z6478 u108 108),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,Z2732⟩,⟨⟨(R u7 Z340 7),Z4649,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1060,(R (R Z5635 u32 32) u96 96),Z1060,Z1060⟩,⟨Z2046,(R (R Z6844 u28 28) u108 108),Z2046,Z2046⟩,(R u121 Z2949 121)⟩,⟨⟨Z519,(R Z4888 u127 127),Z519,Z519⟩,⟨(R u57 Z1242 57),(R Z5807 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,(R (R Z7358 u28 28) u108 108),Z2246,Z2246⟩,Z3337⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z5343 u32 32) u96 96),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1473 u61 61),(R Z6130 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 Z2547 121),Z3548⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3858,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z935,(R (R Z5519 u32 32) u96 96),Z935,Z935⟩,⟨Z1871,(R (R Z6554 u28 28) u108 108),Z1871,Z1871⟩,Z2829⟩,⟨⟨Z387,Z4792,Z387,Z387⟩,⟨Z1105,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1105,Z1105⟩,⟨(R u100 Z2073 100),Z6895,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z3019 57)⟩,⟨⟨Z548,Z5220,Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5857 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7588 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3384⟩,⟨⟨(R u71 Z739 71),(R Z5381 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1571,Z6202,Z1571,Z1571⟩,Z2612,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z797 78),(R (R Z5418 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1703 65),Z6342,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666⟩,⟨⟨(R u78 Z290 78),Z4215,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1003 84),(R (R Z5583 u117 117) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1963,Z6686,Z1963,Z1963⟩,Z2897⟩,⟨⟨Z456,(R (R Z4833 u32 32) u96 96),Z456,Z456⟩,⟨(R u7 Z1149 7),Z5759,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,Z7080,Z2138,Z2138⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z584,Z5283,Z584,Z584⟩,⟨Z1374,Z5978,Z1374,Z1374⟩,⟨Z2461,(R Z7727 u108 108),Z2461,Z2461⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5468,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1751 100),Z6414,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z321 71),(R (R Z4445 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1021 84),(R (R Z5615 u32 32) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2013 71),(R Z6760 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2925⟩,⟨⟨Z486,Z4866,Z486,Z486⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5784 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2212,(R Z7217 u28 28),Z2212,Z2212⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z631 78),Z5324,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1424,Z6058,Z1424,Z1424⟩,⟨Z2507,(R Z7812 u108 108),Z2507,Z2507⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z5505 u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6494 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z344 7),(R Z4711 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5639 u32 32) u96 96) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2055 u36 36),(R Z6879 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨Z526,(R Z4893 u127 127),Z526,Z526⟩,⟨(R u121 Z1270 121),(R Z5812 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R (R Z7449 u28 28) u108 108),Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,Z6150,Z1490,Z1490⟩,Z2576,Z3564⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3862,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z942 u20 20),Z5544,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1899 109),Z6570,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2838⟩,⟨⟨(R u65 Z415 65),(R (R Z4800 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,Z5738,Z1118,Z1118⟩,⟨Z2083,Z6899,Z2083,Z2083⟩,(R u57 Z3029 57)⟩,⟨⟨Z555,Z5232,Z555,Z555⟩,⟨(R Z1336 u94 94),(R Z5862 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2406,(R (R Z7593 u28 28) u108 108),Z2406,Z2406⟩,Z3390⟩,⟨⟨(R u71 Z746 71),Z5388,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z6226,Z1591,Z1591⟩,Z2620,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R Z5434 u32 32) u96 96),Z811,Z811⟩,⟨Z1732,Z6358,Z1732,Z1732⟩,Z2677⟩,⟨⟨(R Z296 u69 69),(R (R Z4263 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1008 84),(R (R Z5602 u32 32) u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),Z6702,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2905⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1165 71),Z5771,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7141 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z594 u108 108),(R Z5303 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1378,Z5994,Z1378,Z1378⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7744 u28 28) u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5475,Z882,Z882⟩,⟨Z1755,(R Z6434 u108 108),Z1755,Z1755⟩,(R u84 Z2705 84)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1038,(R (R Z5620 u32 32) u96 96),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6783 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z2929⟩,⟨⟨Z503,Z4871,Z503,Z503⟩,⟨(R u84 Z1215 84),(R Z5788 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2228,(R Z7249 u28 28),Z2228,Z2228⟩,(R u126 Z3304 126)⟩,⟨⟨(R u109 Z641 109),Z5330,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u84 Z1434 84),(R Z6086 u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2518 57),(R Z7844 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3828,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5510 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z6514,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z364 71),Z4775,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1078 30),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2059,Z6886,Z2059,Z2059⟩,(R u121 Z2962 121)⟩,⟨⟨Z538,(R Z4898 u117 117),Z538,Z538⟩,⟨(R u121 Z1277 121),Z5840,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u36 36),(R Z7491 u28 28),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3359⟩,⟨⟨(R u7 Z716 7),Z5367,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6166,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2585 u54 54) u58 58),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5549,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6594,Z1924,Z1924⟩,Z2857⟩,⟨⟨(R u65 Z424 65),Z4807,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1127 u94 94),Z5744,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2097 57),(R Z6961 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z564,(R (R Z5240 u32 32) u96 96),Z564,Z564⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,⟨Z2426,(R Z7601 u108 108),Z2426,Z2426⟩,Z3417⟩,⟨⟨Z754,Z5401,Z754,Z754⟩,⟨(R (R Z1603 u96 96) u127 127),Z6262,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2640,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1738 u36 36),Z6382,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u7 Z308 7),(R (R Z4425 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1013 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),Z6733,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2912⟩,⟨⟨Z476,Z4857,Z476,Z476⟩,⟨(R u71 Z1172 71),Z5776,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7188,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z598 u108 108),(R Z5307 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1388,(R Z6014 u108 108),Z1388,Z1388⟩,⟨Z2489,Z7775,Z2489,Z2489⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),Z5488,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z6450,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,(R u100 Z2709 100)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1049,Z1049⟩,⟨Z2032,Z6792,Z2032,Z2032⟩,(R u57 Z2945 57)⟩,⟨⟨Z514,Z4883,Z514,Z514⟩,⟨(R u84 Z1227 84),Z5800,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u99 Z2235 99),(R Z7287 u108 108),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3326⟩,⟨⟨(R u78 Z683 78),Z5337,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1443 u96 96),Z6114,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u57 Z2525 57),Z3524⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3835,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,(R (R Z5515 u32 32) u96 96),Z910,Z910⟩,⟨(R u100 Z1857 100),Z6530,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 Z368 71),(R Z4783 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1084 30),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2068 100),Z6890,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z544 u67 67),(R (R Z5195 u32 32) u96 96),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1288,(R Z5852 u127 127),Z1288,Z1288⟩,⟨(R u109 Z2334 109),(R Z7562 u108 108),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3376⟩,⟨⟨(R u7 Z723 7),Z5376,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6186,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2607,Z3620⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z961,Z5566,Z961,Z961⟩,⟨Z1937,Z6618,Z1937,Z1937⟩,(R Z2874 u117 117)⟩,⟨⟨(R u65 Z431 65),Z4820,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7008,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z572 u28 28),(R (R Z5244 u32 32) u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z5871 u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u109 Z2431 109),Z7658,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3425⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5407 u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1680 u35 35),Z6302,(R Z1680 u35 35),(R Z1680 u35 35)⟩,(R u99 Z2647 99),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z788 78),Z5415,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6330,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u99 Z2658 99)⟩,⟨⟨(R u78 Z287 78),(R (R Z3999 u32 32) u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1000 84),(R Z5573 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1956,(R Z6674 u108 108),Z1956,Z1956⟩,Z2884⟩,⟨⟨Z450,(R (R Z4829 u32 32) u96 96),Z450,Z450⟩,⟨(R u7 Z1145 7),Z5756,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7049 u108 108),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3071⟩,⟨⟨Z578,Z5275,Z578,Z578⟩,⟨Z1370,Z5966,Z1370,Z1370⟩,⟨(R Z2452 u127 127),(R Z7701 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5464,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6402,Z1746,Z1746⟩,(R u100 Z2698 100)⟩,⟨⟨(R u7 Z316 7),(R (R Z4435 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1018 84),(R (R Z5612 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2921⟩,⟨⟨(R u78 Z483 78),Z4863,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5781,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2190,Z7201,Z2190,Z2190⟩,Z3231⟩,⟨⟨(R Z625 u45 45),Z5317,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1393,Z6046,Z1393,Z1393⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7792 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5497,Z897,Z897⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6482,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,Z2735⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1070 u69 69),(R (R Z5636 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2050,(R Z6852 u108 108),Z2050,Z2050⟩,(R u121 Z2951 121)⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨(R u57 Z1248 57),Z5808,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z7407 u108 108),Z2248,Z2248⟩,Z3339⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5345 u32 32) u96 96),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1484,Z6134,Z1484,Z1484⟩,(R u121 Z2548 121),Z3550⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3859,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z938 u20 20),(R (R (R Z5520 u32 32) u96 96) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1893 u45 45),(R Z6558 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2830⟩,⟨⟨(R u1 Z389 1),Z4793,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1108,Z1108⟩,⟨(R u100 Z2074 100),Z6896,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z550,(R (R Z5222 u32 32) u96 96),Z550,Z550⟩,⟨Z1316,(R (R Z5859 u117 117) u127 127),Z1316,Z1316⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7589 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z740 71),Z5383,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1572,Z6214,Z1572,Z1572⟩,Z2613,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z799 78),(R Z5427 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1704 65),Z6346,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2667⟩,⟨⟨(R u78 Z291 78),Z4231,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1004 84),(R (R Z5598 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1966,(R Z6690 u108 108),Z1966,Z1966⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z460,(R (R (R Z4834 u32 32) u96 96) u117 117),Z460,Z460⟩,⟨(R u71 Z1158 71),(R Z5760 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z7097 u28 28),Z2140,Z2140⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z586,Z5296,Z586,Z586⟩,⟨Z1375,Z5982,Z1375,Z1375⟩,⟨Z2463,(R Z7728 u108 108),Z2463,Z2463⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z5469 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1752 100),Z6418,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨(R u71 Z322 71),(R (R Z4447 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1022 84),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6762,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z2926⟩,⟨⟨Z490,(R Z4867 u127 127),Z490,Z490⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5785 u117 117) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2213 u35 35),(R Z7238 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z5325,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R u84 Z1428 84),(R Z6062 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),(R Z7813 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),Z5506,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z6498,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z361 71),Z4721,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5640 u32 32) u96 96),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2056 u36 36),(R Z6880 u108 108),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u121 Z2956 121)⟩,⟨⟨Z529,Z4895,Z529,Z529⟩,⟨(R u121 Z1271 121),Z5814,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,(R Z7457 u108 108),Z2255,Z2255⟩,Z3353⟩,⟨⟨(R u7 Z710 7),(R (R Z5349 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6154 u108 108),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2581 u54 54) u58 58),Z3572⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3863,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z943,Z5545,Z943,Z943⟩,⟨(R u109 Z1902 109),Z6582,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2847⟩,⟨⟨(R u65 Z418 65),Z4803,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),Z5740,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3030 57)⟩,⟨⟨Z557,(R (R Z5236 u32 32) u96 96),Z557,Z557⟩,⟨(R Z1337 u94 94),(R Z5863 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2407,(R Z7594 u28 28),Z2407,Z2407⟩,Z3412⟩,⟨⟨(R u71 Z748 71),(R Z5389 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u96 96),Z6230,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2634 u35 35),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R Z5436 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u36 36),(R Z6362 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z304 7),(R (R Z4317 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1009 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1976 u110 110),Z6710,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2907⟩,⟨⟨Z469,Z4853,Z469,Z469⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7144,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3119⟩,⟨⟨(R Z595 u108 108),Z5304,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1379,Z5998,Z1379,Z1379⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7759 u28 28) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z5476,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z6438,Z1757,Z1757⟩,(R u100 Z2706 100)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4459 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1044,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6784,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z2930⟩,⟨⟨Z505,Z4873,Z505,Z505⟩,⟨(R u84 Z1220 84),Z5796,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2230 99),(R (R Z7253 u28 28) u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u109 Z644 109),Z5333,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u84 Z1435 84),Z6094,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2521 57),(R Z7845 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R (R Z5511 u32 32) u96 96),Z907,Z907⟩,⟨(R u100 (R u99 Z1851 99) 100),(R Z6518 u108 108),(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z365 71),Z4777,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R (R Z5644 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u100 Z2061 100),Z6887,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z540 u67 67),Z4901,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u121 Z1279 121),Z5841,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u36 36),(R Z7522 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3372⟩,⟨⟨(R u7 Z719 7),Z5368,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z6174,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2586 u54 54) u58 58),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R Z5550 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1925,Z6598,Z1925,Z1925⟩,Z2858⟩,⟨⟨(R u65 Z427 65),Z4811,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1128 u94 94),Z5745,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2099 57),(R Z6992 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z567 u28 28),(R (R Z5241 u32 32) u96 96),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1355,(R Z5867 u127 127),Z1355,Z1355⟩,⟨(R Z2427 u45 45),(R Z7628 u108 108),(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3420⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨(R (R Z1604 u96 96) u127 127),Z6286,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u99 Z2642 99),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z5440 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1739 100),(R Z6386 u108 108),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2693⟩,⟨⟨(R u7 Z309 7),(R (R Z4427 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1014 84),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1987 7),Z6739,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2913⟩,⟨⟨(R u78 Z477 78),(R Z4858 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1174 71),Z5777,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7192 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨Z599,Z5310,Z599,Z599⟩,⟨Z1389,Z6018,Z1389,Z1389⟩,⟨Z2490,(R Z7783 u108 108),Z2490,Z2490⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5492,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z6454 u28 28),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,(R u84 Z2710 84)⟩,⟨⟨(R u7 Z337 7),Z4565,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1050,(R (R Z5632 u32 32) u96 96),Z1050,Z1050⟩,⟨Z2038,(R Z6802 u108 108),Z2038,Z2038⟩,(R u57 Z2946 57)⟩,⟨⟨Z515,Z4884,Z515,Z515⟩,⟨(R Z1232 u96 96),Z5802,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2238 u108 108),(R Z7288 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3327⟩,⟨⟨(R u78 Z689 78),Z5338,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,(R u121 Z2535 121),Z3545⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3837,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z915,(R (R Z5516 u32 32) u96 96),Z915,Z915⟩,⟨(R u100 Z1860 100),(R Z6534 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2825⟩,⟨⟨(R u71 Z369 71),(R (R Z4786 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2069 100),(R Z6891 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z545 u67 67),Z5203,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u30 Z1293 30),(R Z5853 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u109 Z2336 109),(R Z7568 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3378⟩,⟨⟨(R u7 Z725 7),Z5377,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z6190,Z1553,Z1553⟩,Z2608,Z3629⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3883,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z969 u67 67),Z5567,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6622,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨Z436,Z4821,Z436,Z436⟩,⟨(R u7 Z1137 7),Z5750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z7032 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z573,(R (R Z5245 u32 32) u96 96),Z573,Z573⟩,⟨(R Z1364 u28 28),(R Z5872 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2432,Z7659,Z2432,Z2432⟩,Z3427⟩,⟨⟨(R Z780 u14 14),(R Z5408 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6306,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u99 Z2649 99),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R Z5416 u127 127),Z791,Z791⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6334 u108 108),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2659 99)⟩,⟨⟨(R u78 Z288 78),(R (R Z4201 u32 32) u96 96),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1001 84),Z5575,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1957,Z6678,Z1957,Z1957⟩,Z2885⟩,⟨⟨Z454,(R (R Z4831 u32 32) u96 96),Z454,Z454⟩,⟨(R u7 Z1146 7),(R Z5757 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7051,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z580,(R Z5276 u127 127),Z580,Z580⟩,⟨Z1372,Z5970,Z1372,Z1372⟩,⟨Z2454,Z7704,Z2454,Z2454⟩,Z3434⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3763,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z851 65),Z5466,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z6406,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u84 Z2699 84)⟩,⟨⟨(R u7 Z317 7),(R (R Z4441 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6754 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z2922⟩,⟨⟨(R u78 Z484 78),(R Z4864 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1205 u20 20),(R Z5782 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,(R Z7205 u28 28),Z2196,Z2196⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z628 78),Z5318,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1422 84),Z6050,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u110 110),(R Z7793 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z5500,Z899,Z899⟩,⟨(R u99 Z1805 99),Z6486,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z342 7),Z4683,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5637 u32 32) u96 96) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2052 u36 36),Z6855,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z2952 121)⟩,⟨⟨Z523,Z4891,Z523,Z523⟩,⟨(R u121 Z1265 121),Z5809,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2249,(R Z7413 u28 28),Z2249,Z2249⟩,Z3341⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z5346 u32 32) u96 96),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1485,Z6138,Z1485,Z1485⟩,(R Z2556 u117 117),Z3551⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3860,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z940 u20 20),Z5535,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,(R Z6562 u28 28),Z1894,Z1894⟩,Z2836⟩,⟨⟨(R u1 Z392 1),Z4794,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1112,Z5715,Z1112,Z1112⟩,⟨(R u100 Z2075 100),(R Z6897 u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z551,Z5228,Z551,Z551⟩,⟨Z1322,Z5860,Z1322,Z1322⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7591 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R u71 Z742 71),Z5384,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1574 u32 32),(R Z6218 u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2614,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z802,(R (R Z5432 u32 32) u96 96),Z802,Z802⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,Z2668⟩,⟨⟨Z292,(R Z4239 u117 117),Z292,Z292⟩,⟨(R u84 Z1005 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1971 u110 110),(R Z6694 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z4835 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1161 71),Z5768,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z7128 u28 28),Z2151,Z2151⟩,Z3104⟩,⟨⟨Z589,Z5298,Z589,Z589⟩,⟨Z1376,Z5986,Z1376,Z1376⟩,⟨Z2472,(R Z7729 u108 108),Z2472,Z2472⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z5470,Z859,Z859⟩,⟨(R u100 Z1753 100),Z6426,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2703⟩,⟨⟨(R u71 Z330 71),(R (R Z4451 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R (R Z5618 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6763,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2927⟩,⟨⟨Z493,Z4869,Z493,Z493⟩,⟨(R u84 Z1209 84),Z5786,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2214 u35 35),(R Z7244 u108 108),(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R Z5326 u127 127),(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u84 Z1429 84),Z6066,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R Z7814 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z5507 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 (R u99 Z1847 99) 100),Z6502,(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4771 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,(R (R Z5641 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u100 Z2057 100),Z6884,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z532,Z4896,Z532,Z532⟩,⟨(R u121 Z1274 121),(R Z5815 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,(R Z7484 u108 108),Z2258,Z2258⟩,Z3355⟩,⟨⟨(R u7 Z713 7),(R (R Z5350 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6158,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2582 u54 54) u58 58),Z3574⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3864,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z944 84),Z5546,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u109 Z1908 109),(R Z6586 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2848⟩,⟨⟨(R u65 Z421 65),Z4804,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u94 94),Z5741,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2091 57),Z6920,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3031 57)⟩,⟨⟨Z559,(R (R Z5237 u32 32) u96 96),Z559,Z559⟩,⟨(R Z1339 u94 94),(R Z5864 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2411,(R Z7595 u28 28),Z2411,Z2411⟩,Z3413⟩,⟨⟨(R u71 Z749 71),Z5397,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6250,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2635,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z5437 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u36 36),Z6366,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u7 Z305 7),(R (R Z4319 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,Z2908⟩,⟨⟨(R u78 Z472 78),Z4854,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1169 71),(R Z5773 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7150,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z596 u108 108),Z5305,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1384,Z6006,Z1384,Z1384⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7764 u28 28) u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z886 u20 20),Z5478,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1758,Z6442,Z1758,Z1758⟩,(R u84 Z2707 84)⟩,⟨⟨Z334,(R (R Z4461 u32 32) u96 96),Z334,Z334⟩,⟨Z1046,(R (R Z5622 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z6789 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z509,Z4874,Z509,Z509⟩,⟨(R u84 Z1221 84),Z5797,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 Z2232 99),(R Z7255 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3317⟩,⟨⟨(R u78 Z679 78),Z5334,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1436,Z6102,Z1436,Z1436⟩,⟨(R u57 Z2522 57),(R Z7851 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R (R Z5512 u32 32) u96 96),Z908,Z908⟩,⟨(R u100 (R u99 Z1854 99) 100),Z6522,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z366 71),Z4779,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),(R (R Z5645 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2062 100),Z6888,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z541 u67 67),(R Z4902 u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1280 121),(R Z5842 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2267 u36 36),(R Z7535 u108 108),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3373⟩,⟨⟨(R u7 Z720 7),Z5373,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6178,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2596,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5552,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z6610,Z1928,Z1928⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z4813 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1129,(R Z5746 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z569 u28 28),(R (R Z5242 u32 32) u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1358,(R Z5868 u127 127),Z1358,Z1358⟩,⟨(R u109 Z2428 109),(R Z7643 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3422⟩,⟨⟨Z765,Z5405,Z765,Z765⟩,⟨(R Z1605 u127 127),Z6294,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2644,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z5441 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1740 100),Z6390,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u100 Z2695 100)⟩,⟨⟨(R u7 Z310 7),(R (R Z4429 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1015 84),(R (R Z5608 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1992 7),(R Z6744 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2914⟩,⟨⟨(R u78 Z478 78),Z4859,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1175 71),(R Z5778 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z7193,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z620 u14 14),(R Z5311 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1390,Z6022,Z1390,Z1390⟩,⟨Z2500,Z7785,Z2500,Z2500⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z5494,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 (R u99 Z1794 99) 100),Z6458,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,(R u100 (R u84 Z2711 84) 100)⟩,⟨⟨(R u7 Z338 7),Z4567,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,(R (R Z5633 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2044,(R Z6808 u28 28),Z2044,Z2044⟩,(R u57 Z2947 57)⟩,⟨⟨Z517,Z4886,Z517,Z517⟩,⟨Z1235,Z5804,Z1235,Z1235⟩,⟨Z2243,(R Z7289 u108 108),Z2243,Z2243⟩,Z3333⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5341 u32 32) u96 96),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u30 Z1449 30),Z6122,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u121 Z2541 121),Z3546⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3840,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z917,(R (R (R Z5517 u32 32) u96 96) u117 117),Z917,Z917⟩,⟨(R u100 Z1863 100),(R Z6538 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2826⟩,⟨⟨(R u71 Z370 71),Z4789,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1088,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1088,Z1088⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z546,Z5205,Z546,Z546⟩,⟨Z1296,Z5854,Z1296,Z1296⟩,⟨(R u109 Z2339 109),(R Z7574 u108 108),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3380⟩,⟨⟨(R u71 Z733 71),Z5379,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1565,(R Z6194 u28 28),Z1565,Z1565⟩,Z2610,Z3632⟩⟩,⟨⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u84 Z997 84),(R Z5568 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6626,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R Z2876 u127 127)⟩,⟨⟨Z440,Z4824,Z440,Z440⟩,⟨(R u7 Z1139 7),(R Z5751 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7038,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z574,(R (R (R Z5246 u32 32) u96 96) u127 127),Z574,Z574⟩,⟨(R Z1365 u28 28),Z5954,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2434,(R Z7683 u108 108),Z2434,Z2434⟩,Z3428⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5409,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u65 Z1692 65),(R Z6310 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u99 Z2651 99),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z795 78),(R Z5417 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6338,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2661⟩,⟨⟨Z289,(R (R Z4203 u32 32) u96 96),Z289,Z289⟩,⟨(R u84 Z1002 84),(R Z5580 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1960,Z6682,Z1960,Z1960⟩,Z2888⟩,⟨⟨Z455,(R (R Z4832 u32 32) u96 96),Z455,Z455⟩,⟨(R u7 Z1148 7),Z5758,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z7078 u108 108),Z2136,Z2136⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z583,Z5280,Z583,Z583⟩,⟨Z1373,Z5974,Z1373,Z1373⟩,⟨Z2459,(R Z7723 u108 108),Z2459,Z2459⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u65 Z853 65),Z5467,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1750 100),(R Z6410 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2700 100)⟩,⟨⟨(R u71 Z320 71),(R (R Z4443 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1020 84),(R (R Z5614 u32 32) u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2012 71),Z6755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2924⟩,⟨⟨(R u78 Z485 78),Z4865,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1206 u32 32),(R Z5783 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2210 u35 35),(R Z7211 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u109 (R u78 Z629 78) 109),Z5321,(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1423,Z6054,Z1423,Z1423⟩,⟨(R (R Z2506 u108 108) u110 110),Z7796,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z5502 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1808 99),Z6490,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z343 7),(R Z4691 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5638 u32 32) u96 96),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2053 u36 36),(R Z6878 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z2953 121)⟩,⟨⟨Z525,Z4892,Z525,Z525⟩,⟨(R u121 Z1268 121),(R Z5810 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2252,Z7418,Z2252,Z2252⟩,Z3351⟩,⟨⟨Z705,(R (R Z5347 u32 32) u96 96),Z705,Z705⟩,⟨Z1487,Z6146,Z1487,Z1487⟩,Z2560,Z3563⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3861,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),(R Z5538 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1897 u45 45),(R Z6566 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2837⟩,⟨⟨(R u1 Z398 1),Z4797,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,(R Z5721 u117 117),Z1114,Z1114⟩,⟨Z2080,Z6898,Z2080,Z2080⟩,(R u57 Z3022 57)⟩,⟨⟨Z553,Z5230,Z553,Z553⟩,⟨Z1328,(R Z5861 u127 127),Z1328,Z1328⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3388⟩,⟨⟨(R u71 Z745 71),Z5385,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,Z6222,Z1590,Z1590⟩,Z2617,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R (R Z5433 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1729,Z6354,Z1729,Z1729⟩,Z2671⟩,⟨⟨(R u78 Z293 78),Z4243,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1007 84),(R (R Z5601 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1974 u110 110),(R Z6698 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z4836 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1163 71),Z5769,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7133 u28 28) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3115⟩,⟨⟨Z593,Z5301,Z593,Z593⟩,⟨Z1377,(R Z5990 u28 28),Z1377,Z1377⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7740 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z5471,Z864,Z864⟩,⟨(R u100 Z1754 100),Z6430,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u100 Z2704 100)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1032,(R (R Z5619 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z6779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2928⟩,⟨⟨Z499,Z4870,Z499,Z499⟩,⟨Z1212,(R Z5787 u127 127),Z1212,Z1212⟩,⟨(R u99 Z2226 99),(R Z7248 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u126 Z3302 126)⟩,⟨⟨Z637,(R (R Z5327 u32 32) u96 96),Z637,Z637⟩,⟨Z1430,Z6082,Z1430,Z1430⟩,⟨(R u57 Z2516 57),(R Z7838 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨(R u84 Z905 84),(R Z5508 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6510,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z363 71),Z4774,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1077,Z1077⟩,⟨Z2058,Z6885,Z2058,Z2058⟩,(R u121 Z2961 121)⟩,⟨⟨Z535,(R Z4897 u127 127),Z535,Z535⟩,⟨(R u121 Z1276 121),(R Z5816 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,(R Z7485 u108 108),Z2261,Z2261⟩,Z3357⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6162,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2584 u58 58),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5547 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6590,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2850⟩,⟨⟨(R u65 Z422 65),Z4806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1126 u94 94),(R Z5743 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z6926,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z561,(R (R Z5238 u32 32) u96 96),Z561,Z561⟩,⟨(R Z1340 u94 94),(R (R Z5865 u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2423 u45 45),(R Z7596 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3415⟩,⟨⟨(R u71 Z751 71),Z5398,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6254 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R Z2637 u35 35),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5438 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1736 u36 36),Z6370,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z306 7),(R (R Z4371 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1011 84),(R (R Z5605 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1981 7),Z6731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2909⟩,⟨⟨(R u78 Z473 78),(R Z4855 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1171 71),Z5774,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z7158,Z2171,Z2171⟩,(R Z3121 u108 108)⟩,⟨⟨(R Z597 u108 108),(R Z5306 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1386,Z6010,Z1386,Z1386⟩,⟨Z2488,(R Z7772 u108 108),Z2488,Z2488⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z5479,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,Z6446,Z1763,Z1763⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R u7 Z335 7),(R (R Z4463 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1047,(R (R Z5623 u32 32) u96 96),Z1047,Z1047⟩,⟨Z2030,Z6791,Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨Z512,(R Z4875 u127 127),Z512,Z512⟩,⟨Z1224,Z5799,Z1224,Z1224⟩,⟨(R u99 Z2233 99),(R Z7261 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3319⟩,⟨⟨(R u78 Z680 78),Z5335,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1440 84),Z6110,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u57 Z2524 57),Z3522⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨Z909,(R (R Z5514 u32 32) u96 96),Z909,Z909⟩,⟨(R u100 Z1856 100),Z6526,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z367 71),Z4782,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z6889,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z543 u67 67),(R Z4903 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1282,Z5850,Z1282,Z1282⟩,⟨(R u109 Z2332 109),Z7538,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3375⟩,⟨⟨(R u7 Z722 7),Z5375,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6182,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2602,Z3613⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R u84 Z952 84),Z5553,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1931,(R Z6614 u108 108),Z1931,Z1931⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u65 Z430 65),Z4819,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),(R Z5747 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7005 u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5243 u32 32) u96 96) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1361,(R Z5869 u117 117),Z1361,Z1361⟩,⟨(R u109 Z2429 109),(R Z7656 u108 108),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3424⟩,⟨⟨Z776,Z5406,Z776,Z776⟩,⟨(R u1 Z1666 1),Z6298,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2645 99),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1741 100),Z6394,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u7 Z314 7),(R (R Z4431 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1016 84),(R (R Z5610 u32 32) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1993 7),Z6746,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2916⟩,⟨⟨(R u78 Z479 78),Z4861,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1182,(R Z5779 u117 117),Z1182,Z1182⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7198 u108 108),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5312 u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1391,Z6026,Z1391,Z1391⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7787 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R Z5495 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6462,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨(R u7 Z339 7),Z4579,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1054,Z1054⟩,⟨Z2045,(R Z6839 u28 28),Z2045,Z2045⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z518,Z4887,Z518,Z518⟩,⟨(R u57 Z1239 57),Z5805,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R Z7322 u28 28),Z2245,Z2245⟩,Z3335⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z5342 u32 32) u96 96),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1461,Z6126,Z1461,Z1461⟩,(R u121 Z2542 121),Z3547⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3854,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z932,(R (R Z5518 u32 32) u96 96),Z932,Z932⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z6550 u28 28),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,Z2827⟩,⟨⟨Z386,Z4790,Z386,Z386⟩,⟨Z1103,(R (R Z5650 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2072,Z6893,Z2072,Z2072⟩,Z3018⟩,⟨⟨Z547,(R (R Z5209 u32 32) u96 96),Z547,Z547⟩,⟨(R u30 Z1305 30),(R Z5856 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7578 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3382⟩,⟨⟨(R u71 Z736 71),Z5380,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,Z6198,Z1566,Z1566⟩,Z2611,Z3633⟩⟩,⟨⟨⟨(R Z271 u14 14),Z3885,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z998 84),Z5569,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1951,(R Z6658 u108 108),Z1951,Z1951⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z443,(R (R Z4827 u32 32) u96 96),Z443,Z443⟩,⟨(R u7 Z1141 7),Z5754,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z7043 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z575,Z5268,Z575,Z575⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨(R u109 Z2438 109),(R Z7688 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3430⟩,⟨⟨(R Z783 u32 32),Z5410,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),Z6314,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u99 Z2655 99),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35186 ok35186)
