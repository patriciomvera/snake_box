import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s17184 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6863008545114027376684) (lf 286725) (lf 286725)) (node (lf 4228243495) (lf 131949449314376) (lf 4228243495) (lf 4228243495)) (lf 8120901717) (lf 3252619)) (node (node (lf 1302667) (lf 1080962874132201524) (lf 1302667) (lf 1302667)) (node (lf 1107989974220062870) (lf 127554355683364) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 132506789404841) (lf 9060319304)) (node (node (lf 12550627475) (lf 100062269603894) (lf 12550627475) (lf 12550627475)) (node (lf 9371806279240076607646) (lf 675616915825278988) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2023603) (lf 100060390408220)) (node (node (lf 88859811084653856798556166) (lf 9371999934020294885434) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 127556637098054) (lf 5436465223) (lf 5436465223)) (lf 3162407) (lf 8486313014205142695976))) (node (node (node (lf 7158066364012550996100) (lf 864785694508711980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91882494649641645491191848) (lf 128649974775892) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 17114587351) (lf 3359103)) (node (node (lf 11879456909) (lf 1144013269855010868) (lf 11879456909) (lf 11879456909)) (node (lf 8120705065) (lf 7453115184498247565320) (lf 8120705065) (lf 8120705065)) (lf 62129856929895) (lf 126452897726560)) (node (node (lf 10671579287) (lf 1053942375477149750) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 127553281654804) (lf 13624729795) (lf 13624729795)) (lf 8523800631) (lf 105557948629020)) (node (node (lf 92919941079177) (lf 963875879816708160) (lf 92919941079177) (lf 92919941079177)) (lf 1712209) (lf 3506485) (lf 864783492264230952))) (node (node (node (lf 581639) (lf 8633895980591412068404) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1035945570093285462) (lf 1466419) (lf 1466419)) (lf 15504007331) (lf 837768490630152203)) (node (node (lf 14161207443) (lf 1035926878395613236) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 7453367386077380771848) (lf 4094124077) (lf 4094124077)) (lf 140203773452495) (lf 92364614205468)) (node (node (lf 2617548835) (lf 8633941019886220738618) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 765702102512386084) (lf 127008023044291) (lf 127008023044291)) (lf 2089087) (lf 8053653532)) (node (node (lf 90067113590792198824411146) (lf 6711509064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134419) (lf 3178833) (lf 92364614500392))) (node (node (node (lf 1269899) (lf 864790089602433076) (lf 1269899) (lf 1269899)) (node (lf 12148162724) (lf 666609718516678668) (lf 12148162724) (lf 12148162724)) (lf 135805726957799) (lf 837769595577647158)) (node (node (lf 963870385950048390) (lf 837769594302578742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 140200686117051) (lf 6124985642184786214924) (lf 140200686117051) (lf 140200686117051)) (lf 132507124760752) (lf 819754091852234780)) (node (node (lf 95119098552483) (lf 1144016568389828666) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 127554758049834) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 6641602578033813061672)) (node (node (lf 26941055082509) (lf 1035945568885194824) (lf 26941055082509) (lf 26941055082509)) (lf 1108003719927611542) (lf 3539301) (lf 9371999924124690235432)))) (node (node (node (node (lf 1138821) (lf 8855256905078282829868) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 8053751884) (lf 12819243183) (lf 12819243183)) (lf 8120901705) (lf 3449251)) (node (node (lf 1695879) (lf 98962489573428) (lf 1695879) (lf 1695879)) (node (lf 4362526761) (lf 107760394633284) (lf 4362526761) (lf 4362526761)) (lf 1925227) (lf 9060483144)) (node (node (lf 10478020867438799962124) (lf 100061195894838) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362477601) (lf 765688908372852748) (lf 4362477601) (lf 4362477601)) (lf 135255098540210) (lf 1053942375476805660)) (node (node (lf 8486285992611741450374) (lf 105558754000960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731147) (lf 1071971067906162768) (lf 7449731147) (lf 7449731147)) (lf 3309863) (lf 9371756729744811786280))) (node (node (node (lf 9463472261) (lf 94566053740588) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783081) (lf 8053882964) (lf 106114751783081) (lf 106114751783081)) (lf 140202699579551) (lf 94567328481308)) (node (node (lf 14026940553) (lf 1035926877187604532) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 5903624711100845686792) (lf 34638576050203) (lf 34638576050203)) (lf 110620845065368920025317422) (lf 9329115236)) (node (node (lf 14966841503) (lf 1144014369366769718) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 765694405930991638) (lf 46734412161093) (lf 46734412161093)) (lf 17114783959) (lf 105559559241756)) (node (node (lf 97318121808009) (lf 105561170116672) (lf 97318121808009) (lf 97318121808009)) (lf 62128917192777) (lf 3522875) (lf 864783494143279144))) (node (node (node (lf 1630343) (lf 837768491569725492) (lf 1630343) (lf 1630343)) (node (lf 12550840499) (lf 128650914381920) (lf 12550840499) (lf 12550840499)) (lf 1603345245797105732) (lf 98961684070407)) (node (node (lf 5704491029) (lf 9371999930721760002100) (lf 5704491029) (lf 5704491029)) (node (lf 4362575901) (lf 7674737322161552801800) (lf 4362575901) (lf 4362575901)) (lf 9372026984762365821102) (lf 810742494416699420)) (node (node (lf 11476967587) (lf 963872580610621498) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 7674728330355460833316) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140204310388927) (lf 6443139100)) (node (node (lf 129205167038635) (lf 8053686344) (lf 129205167038635) (lf 129205167038635)) (lf 12544308436063486623812) (lf 3424597) (lf 92365688307752))) (node (node (node (lf 42334217805837) (lf 8486367063997741006900) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 76974069055500) (lf 1499191) (lf 1499191)) (lf 128108608413863) (lf 100064618610742)) (node (node (lf 270359) (lf 7896071254737473241142) (lf 270359) (lf 270359)) (node (lf 140200686117023) (lf 7231790286609372577804) (lf 140200686117023) (lf 140200686117023)) (lf 1007735) (lf 98961147199516)) (node (node (lf 95119098552453) (lf 1144016568389894202) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328513094792527882) (lf 127555160703024) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3195149) (lf 774711501327269928)) (node (node (lf 97318390292645) (lf 126450683084872) (lf 97318390292645) (lf 97318390292645)) (lf 48934106603593) (lf 3359083) (lf 7084360466799689891884)))) (node (node (node (node (lf 1204359) (lf 837764094328520748) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 126451891093580) (lf 16040452267) (lf 16040452267)) (lf 14966939803) (lf 3219847)) (node (node (lf 7600842271574581133446) (lf 98964100186164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8120623145) (lf 114357464399952) (lf 8120623145) (lf 8120623145)) (lf 131407411962059) (lf 9060679752)) (node (node (lf 4228112411) (lf 100062001266742) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 7674728317161321299980) (lf 12953567392) (lf 12953567392)) (lf 958517) (lf 102259682131996)) (node (node (lf 2751782949) (lf 1053947873035092032) (lf 2751782949) (lf 2751782949)) (lf 14966989007) (lf 3457325) (lf 819747497601056808))) (node (node (node (lf 10000375941) (lf 1144008871808630828) (lf 10000375941) (lf 10000375941)) (node (lf 132503030833321) (lf 1144040757645852756) (lf 132503030833321) (lf 132503030833321)) (lf 53332689952801) (lf 92363808899083)) (node (node (lf 1812111379) (lf 1144013269855109172) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 720650713075810312) (lf 105015911276699) (lf 105015911276699)) (lf 132507192090831) (lf 139647305891960)) (node (node (lf 4362346525) (lf 1080963974181027894) (lf 4362346525) (lf 4362346525)) (node (lf 1614018) (lf 7674728322658879438870) (lf 1614018) (lf 1614018)) (lf 16577650871) (lf 1144019866924613660)) (node (node (lf 792726454291169416) (lf 1035933475465379904) (lf 792726454291169416) (lf 792726454291169416)) (lf 16107839694) (lf 3211591) (lf 92364614467624))) (node (node (node (lf 756683911430455428) (lf 837768493180338228) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388643) (lf 1080990361923141732) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 98965375451188)) (node (node (lf 12080816274) (lf 837769591081353270) (lf 12080816274) (lf 12080816274)) (node (lf 1564735) (lf 936823495189987336) (lf 1564735) (lf 1564735)) (lf 62129856716849) (lf 94562832187420)) (node (node (lf 12013887651) (lf 1053944574500208698) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 7674728331454972461094) (lf 40136939708425) (lf 40136939708425)) (lf 140204243140798) (lf 117654187327516)) (node (node (lf 8633859947400709554314) (lf 6711574600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 48934106488855) (lf 3440993) (lf 1035920280117837864))) (node (node (node (lf 94567664820362) (lf 9371810779537410097204) (lf 94567664820362) (lf 94567664820362)) (node (lf 34638307581975) (lf 82471224541206) (lf 34638307581975) (lf 34638307581975)) (lf 131407143297191) (lf 100063611633675)) (node (node (lf 172041) (lf 8633941017687197483062) (lf 172041) (lf 172041)) (node (lf 140200551866527) (lf 666609716570521612) (lf 140200551866527) (lf 140200551866527)) (lf 1007715) (lf 98962757812252)) (node (node (lf 774711505958748292) (lf 1035930175722520634) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921925) (lf 7674737355146901635140) (lf 44535388921925) (lf 44535388921925)) (lf 3277079) (lf 6715425583125804515368)) (node (node (lf 95119165653132) (lf 139646433230920) (lf 95119165653132) (lf 95119165653132)) (lf 6510288983) (lf 3408241) (lf 7896017206044386557996)))) (node (node (node (node (lf 1597579) (lf 864785691555921964) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 117654455763028) (lf 1450033) (lf 1450033)) (lf 69825498701911) (lf 3441021)) (node (node (lf 3288604689) (lf 1035926877187506228) (lf 3288604689) (lf 3288604689)) (node (lf 434217) (lf 15570264152) (lf 434217) (lf 434217)) (lf 130857655943338) (lf 117656804573268)) (node (node (lf 10805829787) (lf 100063611879478) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 720657310145576980) (lf 5033730115) (lf 5033730115)) (lf 8121147479) (lf 1053944574500093980)) (node (node (lf 2751782921) (lf 105559827841088) (lf 2751782921) (lf 2751782921)) (lf 16040714443) (lf 3309873) (lf 7084387486198430908456))) (node (node (node (lf 13221798021) (lf 819754093328646196) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607913) (lf 139646433427540) (lf 132504104607913) (lf 132504104607913)) (lf 6913040483) (lf 810742500255236140)) (node (node (lf 12013707411) (lf 98964100382772) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 765686709349597192) (lf 104466155389082) (lf 104466155389082)) (lf 140203907735727) (lf 837761893560287260)) (node (node (lf 6510092321) (lf 864793388137316410) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 792721501253402656) (lf 56630687899719) (lf 56630687899719)) (lf 1007723) (lf 6443040796)) (node (node (lf 1044931881915957384) (lf 1144019866925072448) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1728595) (lf 3342667) (lf 1035920280117641256))) (node (node (node (lf 221195) (lf 8855274923874838855732) (lf 221195) (lf 221195)) (node (lf 4094074917) (lf 1144042956669141092) (lf 4094074917) (lf 4094074917)) (lf 13208400242012121219110) (lf 1053941278180196404)) (node (node (lf 84023517546408279781031942) (lf 837769592691966006) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 5534689831825006821388) (lf 69823216705591) (lf 69823216705591)) (lf 132507192074417) (lf 1053936877918584860)) (node (node (lf 55528357437477) (lf 102260219150394) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 792726998811541546) (lf 48933703852101) (lf 48933703852101)) (lf 3318163) (lf 8053882908)) (node (node (lf 1417261) (lf 8053751880) (lf 1417261) (lf 1417261)) (lf 122609976533143) (lf 3391845) (lf 92367030616104))) (node (node (node (lf 1187975) (lf 98962489540660) (lf 1187975) (lf 1187975)) (node (lf 855784546461073558) (lf 891800695404544032) (lf 855784546461073558) (lf 855784546461073558)) (lf 8781695141208057757862) (lf 102263910498362)) (node (node (lf 729097) (lf 100060658991158) (lf 729097) (lf 729097)) (node (lf 9371810785588751548590) (lf 5903633720499123699724) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 679987) (lf 98964099989532)) (node (node (lf 1368103) (lf 1144016568390025274) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104460) (lf 1044949475913236548) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3391773) (lf 810740297004122152)) (node (node (lf 4228259887) (lf 8053882952) (lf 4228259887) (lf 4228259887)) (lf 66526963769429) (lf 3506545) (lf 8633886968994110799916))))) (node (node (node (node (node (lf 548869) (lf 7084369473998944649260) (lf 548869) (lf 548869)) (node (lf 7449468967) (lf 139646433427528) (lf 7449468967) (lf 7449468967)) (lf 66526963769417) (lf 3375481)) (node (node (lf 1433739) (lf 98964100153396) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 91267720216614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16108036326) (lf 9060384840)) (node (node (lf 837756402512576650) (lf 1035927976699035702) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 720652912099065868) (lf 1581121) (lf 1581121)) (lf 1859795) (lf 100060658843676)) (node (node (lf 127005338443943) (lf 1080966173204283450) (lf 127005338443943) (lf 127005338443943)) (node (lf 6376005711) (lf 936859779073704010) (lf 6376005711) (lf 6376005711)) (lf 3211559) (lf 8633886966795087544360))) (node (node (node (lf 2483101701) (lf 94563637723180) (lf 2483101701) (lf 2483101701)) (node (lf 91882494582086001678942224) (lf 131948912312404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 17114587343) (lf 3383707)) (node (node (lf 14026940557) (lf 963869282746941492) (lf 14026940557) (lf 14026940557)) (node (lf 991297) (lf 7674476113383164837896) (lf 991297) (lf 991297)) (lf 69826572574827) (lf 9060679776)) (node (node (lf 12819095707) (lf 100063611977782) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 720658409657204758) (lf 14161600707) (lf 14161600707)) (lf 7986798647) (lf 105558217064476)) (node (node (lf 128104447402149) (lf 8486466149786613104704) (lf 128104447402149) (lf 128104447402149)) (lf 53331750395977) (lf 3522869) (lf 864783492532666408))) (node (node (node (lf 1122439) (lf 8855256909476329340980) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 1053959968602800214) (lf 3959857203) (lf 3959857203)) (lf 15772442819) (lf 864790093830291508)) (node (node (lf 12013756563) (lf 9371981916323250487348) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 7674728314962298044424) (lf 4094124061) (lf 4094124061)) (lf 9372026984762366017742) (lf 92365419511836)) (node (node (lf 2885984291) (lf 864793391090106426) (lf 2885984291) (lf 2885984291)) (node (lf 963883583311200390) (lf 1044928583044513828) (lf 963883583311200390) (lf 963883583311200390)) (lf 14093884496544902529118) (lf 139646433034268)) (node (node (lf 90068884478223274941366282) (lf 126450682921032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728707) (lf 3342673) (lf 92365419806760))) (node (node (node (lf 1400971) (lf 864790090139303988) (lf 1400971) (lf 1400971)) (node (lf 12148162708) (lf 666609718919331852) (lf 12148162708) (lf 12148162708)) (lf 131407277777095) (lf 100064618414134)) (node (node (lf 963870386419851398) (lf 864791188845625398) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691372703) (lf 6272559594774731063308) (lf 106115691372703) (lf 106115691372703)) (lf 1085498367650955440) (lf 837768490630152220)) (node (node (lf 99517145063587) (lf 102261024522298) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175202411205714526218) (lf 855780692129726512) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3227913) (lf 6715389554328785485864)) (node (node (lf 11068316686594672508964) (lf 1053959967663112264) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1108007568553853078) (lf 3359079) (lf 1144006672785539112)))) (node (node (node (node (lf 1204357) (lf 819749698234925100) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 117655797940300) (lf 16040468655) (lf 16040468655)) (lf 1827019) (lf 3473785)) (node (node (lf 1433759) (lf 98962758008884) (lf 1433759) (lf 1433759)) (node (lf 532535) (lf 127556503167044) (lf 532535) (lf 532535)) (lf 61030076604459) (lf 9060515912)) (node (node (lf 10478020867438799912972) (lf 100062001201206) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691323553) (lf 1044928581433901068) (lf 106115691323553) (lf 106115691323553)) (lf 991349) (lf 100063611633692)) (node (node (lf 8486322024707295297670) (lf 963875879145504832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 130857453863000) (lf 7449731143) (lf 7449731143)) (lf 3162411) (lf 7084369471799921393704))) (node (node (node (lf 10000343173) (lf 94564711661612) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607919) (lf 139646433263700) (lf 132504104607919) (lf 132504104607919)) (lf 1144036915261587614) (lf 98959536390151)) (node (node (lf 11879587985) (lf 1053941275965521972) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 666607517547266056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 110621361578709332567638062) (lf 126453166309478)) (node (node (lf 1318945) (lf 1035927977907241014) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 792716003695263766) (lf 55530505183301) (lf 55530505183301)) (lf 17114783927) (lf 105559827677212)) (node (node (lf 128104984289445) (lf 1035933474257403968) (lf 128104984289445) (lf 128104984289445)) (lf 101553310987325458780586000) (lf 3350935) (lf 864783495485456424))) (node (node (node (lf 79791760605864921497911300) (lf 837768491838160948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170915) (lf 131949449314400) (lf 12148170915) (lf 12148170915)) (lf 1603345245797105700) (lf 98965375320116)) (node (node (lf 5704687637) (lf 9372026952319524274228) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 891787498916200456) (lf 4094074925) (lf 4094074925)) (lf 9372026984762097385646) (lf 819749693805658140)) (node (node (lf 11476983971) (lf 102261024423994) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 127554355396644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140203773386943) (lf 126450682986524)) (node (node (lf 129205167055019) (lf 139646433067080) (lf 129205167055019) (lf 129205167055019)) (lf 12544308436063486623764) (lf 3490133) (lf 92367030485032))) (node (node (node (lf 81000834017446539126980612) (lf 8633941016587685855284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309031) (lf 127552745070604) (lf 4228309031) (lf 4228309031)) (lf 131407143526599) (lf 100064887046198)) (node (node (lf 188425) (lf 864791190456238134) (lf 188425) (lf 188425)) (node (lf 105015911309471) (lf 7305577262904345001996) (lf 105015911309471) (lf 105015911309471)) (lf 974947) (lf 98961684070428)) (node (node (lf 99517145063557) (lf 102261293056058) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772278987) (lf 882809986475393086) (lf 15772278987) (lf 15772278987)) (lf 3162383) (lf 774711501595705384)) (node (node (lf 792728653582860428) (lf 128649974775880) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 3457387) (lf 810742495758942252)))) (node (node (node (node (lf 1597575) (lf 837764095402262572) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 128650914381900) (lf 12819226791) (lf 12819226791)) (lf 122059885199514) (lf 3375485)) (node (node (lf 1187857) (lf 1144013269854945332) (lf 1187857) (lf 1187857)) (node (lf 991287) (lf 999913474740699216) (lf 991287) (lf 991287)) (lf 131407411765419) (lf 9329115208)) (node (node (lf 6375596059) (lf 100062269702198) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 882782498684698636) (lf 106115624206496) (lf 106115624206496)) (lf 2023543) (lf 102260219002908)) (node (node (lf 22542605918217) (lf 105561169920064) (lf 22542605918217) (lf 22542605918217)) (lf 16040730831) (lf 3522861) (lf 819747497869492264))) (node (node (node (lf 11074117765) (lf 6863008549512073887796) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 128650914381908) (lf 132504104607917) (lf 132504104607917)) (lf 1585320401457315920) (lf 92368305487912)) (node (node (lf 1812127763) (lf 1035926877187637300) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 7231871349203642138632) (lf 105015911211163) (lf 105015911211163)) (lf 132507192090799) (lf 774711497837576220)) (node (node (lf 6509830173) (lf 9372026953419035902006) (lf 6509830173) (lf 6509830173)) (node (lf 13222035588) (lf 7674755344256643710998) (lf 13222035588) (lf 13222035588)) (lf 8121147481) (lf 5100863516)) (node (node (lf 1044931881915957412) (lf 9371981922920320254016) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14027440272) (lf 3227975) (lf 963862685005971496))) (node (node (node (lf 92368171745412) (lf 837768493448773684) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388627) (lf 126451891093604) (lf 12282388627) (lf 12282388627)) (lf 65428391780423) (lf 1053941275965161479)) (node (node (lf 98966046916740) (lf 837769591349788726) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356244535) (lf 1044949471886704648) (lf 35738356244535) (lf 35738356244535)) (lf 202317723713616) (lf 94563100622876)) (node (node (lf 15235113123) (lf 1080966172667084858) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 882796792335859750) (lf 48933703852103) (lf 48933703852103)) (lf 140203706269886) (lf 117655797940252)) (node (node (lf 8633913991695816810634) (lf 126450682986568) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 52232641470487) (lf 3490145) (lf 1053934678895755304))) (node (node (node (lf 94567463469188) (lf 98961147363380) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015642841255) (lf 82471627194390) (lf 105015642841255) (lf 105015642841255)) (lf 135805189808295) (lf 100064887242806)) (node (node (lf 729109) (lf 8855301946572114755638) (lf 729109) (lf 729109)) (node (lf 140200551833775) (lf 8191020978444014092300) (lf 140200551833775) (lf 140200551833775)) (lf 1007699) (lf 1035926877187244060)) (node (node (lf 810740302977712260) (lf 1053944574500438074) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388921869) (lf 891820484265033796) (lf 44535388921869) (lf 44535388921869)) (lf 3195163) (lf 6862999535715749363752)) (node (node (lf 96768634421388) (lf 126450683117640) (lf 96768634421388) (lf 96768634421388)) (lf 66526426882121) (lf 3441009) (lf 810742497369554988)))) (node (node (node (node (lf 1335443) (lf 864785692092792876) (lf 1335443) (lf 1335443)) (node (lf 62125695672361) (lf 1035945568885194836) (lf 62125695672361) (lf 62125695672361)) (lf 53332690001951) (lf 3473789)) (node (node (lf 5436219409) (lf 1053941275965423668) (lf 5436219409) (lf 5436219409)) (node (lf 8120606761) (lf 130850138996824) (lf 8120606761) (lf 8120606761)) (lf 129207784521898) (lf 9329115220)) (node (node (lf 10805829783) (lf 1144014369366638646) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 765693306419363860) (lf 5033746499) (lf 5033746499)) (lf 8121147447) (lf 1080966172666970140)) (node (node (lf 3288670245) (lf 1035933474257272896) (lf 3288670245) (lf 3288670245)) (lf 14966972615) (lf 3375413) (lf 837761894499958824))) (node (node (node (lf 73735) (lf 819754094670823476) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 117655798022230) (lf 132504104607889) (lf 132504104607889)) (lf 7181475939) (lf 819749699509993516)) (node (node (lf 14161191059) (lf 1144013269855141940) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 792708307113869320) (lf 102816283967642) (lf 102816283967642)) (lf 140203773485287) (lf 864783491727163420)) (node (node (lf 10805821584) (lf 864793388674187322) (lf 10805821584) (lf 10805821584)) (node (lf 98530627489893313900199942) (lf 855771896036704288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1007675) (lf 6711476252)) (node (node (lf 1044931881915941000) (lf 5637767240) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5839167571) (lf 3391821) (lf 1053934678895558696))) (node (node (node (lf 352267) (lf 837768494790950964) (lf 352267) (lf 352267)) (node (lf 4094074901) (lf 139646433427556) (lf 4094074901) (lf 4094074901)) (lf 131407277777123) (lf 98965375615028)) (node (node (lf 118209782145171) (lf 837769592960401462) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405495) (lf 5682263784414951669772) (lf 106115691405495) (lf 106115691405495)) (lf 132507191877809) (lf 1080958476085461020)) (node (node (lf 55528894308389) (lf 102261292892218) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 1044931881982099498) (lf 44535120437257) (lf 44535120437257)) (lf 3416479) (lf 128650914381852)) (node (node (lf 26941055131685) (lf 139646433132616) (lf 26941055131685) (lf 26941055131685)) (lf 1108007568553951430) (lf 3424613) (lf 1144006672785375272))) (node (node (node (lf 1302673) (lf 98962757976116) (lf 1302673) (lf 1302673)) (node (lf 1107989974220161190) (lf 87969185333280) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9076843046387410583718) (lf 105562176749632)) (node (node (lf 1269787) (lf 100061195862070) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 7231799293808627335180) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 111830139851395718072385586) (lf 1144013269854748700)) (node (node (lf 56628540153895) (lf 8634112156672061128762) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 127556502880324) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3490077) (lf 810740297540993064)) (node (node (lf 7449485359) (lf 139646433263688) (lf 7449485359) (lf 7449485359)) (lf 6510288981) (lf 3359091) (lf 8855247897879028072492))))) (node (node (node (node (node (lf 548899) (lf 819749695013699628) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 6443139148) (lf 11879702699) (lf 11879702699)) (lf 6510288969) (lf 3408249)) (node (node (lf 1695883) (lf 1144013269854912564) (lf 1695883) (lf 1695883)) (node (lf 450613) (lf 127555160989744) (lf 450613) (lf 450613)) (lf 15638249640) (lf 9328820296)) (node (node (lf 18143888187405) (lf 100063611781174) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 738667310608580620) (lf 4362592305) (lf 4362592305)) (lf 1859763) (lf 100062001020956)) (node (node (lf 127005875314855) (lf 1144016568390189114) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449747535) (lf 127556905533514) (lf 7449747535) (lf 7449747535)) (lf 3227943) (lf 8855247895680004816936))) (node (node (node (lf 4630618117) (lf 94564711465004) (lf 4630618117) (lf 4630618117)) (node (lf 91882494649641645491159056) (lf 8053850196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 17114587295) (lf 3408255)) (node (node (lf 10805715081) (lf 8634040095779488186420) (lf 10805715081) (lf 10805715081)) (node (lf 991273) (lf 630578720528236552) (lf 991273) (lf 991273)) (lf 69826572574823) (lf 9329115232)) (node (node (lf 12819095703) (lf 1080963973644058678) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1044923084546768918) (lf 15235342531) (lf 15235342531)) (lf 7986667575) (lf 105558753935388)) (node (node (lf 128104984289447) (lf 963875881427320896) (lf 128104984289447) (lf 128104984289447)) (lf 62127843418185) (lf 3359035) (lf 864783493069537320))) (node (node (node (lf 1237127) (lf 819754096281436212) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 8053882976) (lf 3959873587) (lf 3959873587)) (lf 15772442787) (lf 98961147199499)) (node (node (lf 1220629) (lf 8855491096656953032756) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 882780299661443080) (lf 4362575925) (lf 4362575925)) (lf 9372026984762366017710) (lf 92365687947292)) (node (node (lf 2886000675) (lf 102259682246714) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 792723700276658212) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 14093884496544902529086) (lf 8053686300)) (node (node (lf 90068884532267569981440010) (lf 128649974612040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1728659) (lf 3375445) (lf 92365688242216))) (node (node (node (lf 1663115) (lf 864790090944610356) (lf 1663115) (lf 1663115)) (node (lf 99517749035156) (lf 720652914045222924) (lf 99517749035156) (lf 99517749035156)) (lf 131407277777063) (lf 100064886849590)) (node (node (lf 7896026205551422750854) (lf 864791189114060854) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 140200686117047) (lf 6493920523659648335884) (lf 140200686117047) (lf 140200686117047)) (lf 132506722107568) (lf 864790088797028380)) (node (node (lf 99517413499043) (lf 1053944574500307002) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291179273090748661770) (lf 7674728336952530599984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3293449) (lf 7084324435803647606824)) (node (node (lf 11068316684945203691532) (lf 117655797940296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9076798001593970114710) (lf 3424615) (lf 6715425585324827770924)))) (node (node (node (node (lf 1335429) (lf 7084387488397454164012) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 8053850188) (lf 11745452199) (lf 11745452199)) (lf 1826971) (lf 3506553)) (node (node (lf 1695903) (lf 1035926877187440692) (lf 1695903) (lf 1695903)) (node (lf 8120705079) (lf 108859906261062) (lf 8120705079) (lf 8120705079)) (lf 13355992209000575549514) (lf 9328951368)) (node (node (lf 6375612447) (lf 100062269636662) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 792710506137124876) (lf 106115624206496) (lf 106115624206496)) (lf 958565) (lf 1144014369366392860)) (node (node (lf 1384489) (lf 105559559307328) (lf 1384489) (lf 1384489)) (lf 7449862223) (lf 3195179) (lf 819747495990444072))) (node (node (node (lf 11074084997) (lf 1035922479141126188) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766697) (lf 1053968763756265556) (lf 106114751766697) (lf 106114751766697)) (lf 53332690018385) (lf 98965375057948)) (node (node (lf 14027071633) (lf 1080962874132398132) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 5903633718300100444168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132507192090855) (lf 128652189565034)) (node (node (lf 53328528793629) (lf 8855491097756464660534) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 855766398478565398) (lf 55531042054213) (lf 55531042054213)) (lf 16577781975) (lf 1053947873035026460)) (node (node (lf 128104447385737) (lf 105561170149440) (lf 128104447385737) (lf 128104447385737)) (lf 101553901283135817486237712) (lf 3547567) (lf 9371810772940340330536))) (node (node (node (lf 756683911430455428) (lf 837768492375031860) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12148170899) (lf 139646433427552) (lf 12148170899) (lf 12148170899)) (lf 13134604253569890156580) (lf 98965106982964)) (node (node (lf 46732801187861) (lf 1144013269855305780) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 1044943974328483848) (lf 4094074909) (lf 4094074909)) (lf 9372022478413690945710) (lf 837764092583575580)) (node (node (lf 12013854883) (lf 102261292859450) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 792724799788285990) (lf 44535120453701) (lf 44535120453701)) (lf 140204243271902) (lf 8053751836)) (node (node (lf 129205167022243) (lf 117653516222536) (lf 129205167022243) (lf 129205167022243)) (lf 12544308436063486509076) (lf 3318163) (lf 963862687287787560))) (node (node (node (lf 774698310208405636) (lf 8855301945472603127860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228309015) (lf 81372115566612) (lf 4228309015) (lf 4228309015)) (lf 127008828350631) (lf 100064887078966)) (node (node (lf 729111) (lf 864791190724673590) (lf 729111) (lf 729111)) (node (lf 140200551866551) (lf 7453151215494289850380) (lf 140200551866551) (lf 140200551866551)) (lf 974931) (lf 963869282075574300)) (node (node (lf 99517413499013) (lf 1053944574500405306) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246211) (lf 936853182003937342) (lf 15772246211) (lf 15772246211)) (lf 3244303) (lf 774711502937882664)) (node (node (lf 96768634470564) (lf 131948912312392) (lf 96768634470564) (lf 96768634470564)) (lf 5973401685) (lf 3162479) (lf 810742496027377708)))) (node (node (node (node (lf 1204363) (lf 8633913990591875072044) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 131949449314380) (lf 16040452263) (lf 16040452263)) (lf 1826911) (lf 3391869)) (node (node (lf 5435957261) (lf 98962489638964) (lf 5435957261) (lf 5435957261)) (node (lf 532533) (lf 127557308473424) (lf 532533) (lf 532533)) (lf 130857656139978) (lf 139647305891912)) (node (node (lf 6375596055) (lf 1053942375477051446) (lf 6375596055) (lf 6375596055)) (node (lf 12953452704) (lf 5903633724897170210836) (lf 12953452704) (lf 12953452704)) (lf 8523817079) (lf 102261024309276)) (node (node (lf 3288670247) (lf 105561169952832) (lf 3288670247) (lf 3288670247)) (lf 13893198023) (lf 3178801) (lf 819747499211669544))) (node (node (node (lf 11074183301) (lf 7084369478396991160372) (lf 11074183301) (lf 11074183301)) (node (lf 132503030833297) (lf 1144042956669141076) (lf 132503030833297) (lf 132503030833297)) (lf 1585320401457315872) (lf 92368305684520)) (node (node (lf 10134659219) (lf 1053941275965554740) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 7674593206973476683784) (lf 104466155454634) (lf 104466155454634)) (lf 140203907735783) (lf 810740295393411100)) (node (node (lf 53330676293661) (lf 1144014369366933558) (lf 53330676293661) (lf 53330676293661)) (node (lf 13222035588) (lf 127553415872534) (lf 13222035588) (lf 13222035588)) (lf 1693419988264583256) (lf 5637734428)) (node (node (lf 8560081976655523119240) (lf 1053947873974894656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 131955422773392) (lf 3293511) (lf 92365419773992))) (node (node (node (lf 92368641532038) (lf 8486340042399976734772) (lf 92368641532038) (lf 92368641532038)) (node (lf 12550824083) (lf 1144040757645852772) (lf 12550824083) (lf 12550824083)) (lf 61029808136231) (lf 1053941277911760948)) (node (node (lf 12080816260) (lf 837769591886659638) (lf 12080816260) (lf 12080816260)) (node (lf 69823350956091) (lf 999873890375893000) (lf 69823350956091) (lf 69823350956091)) (lf 202317723713584) (lf 94563637493788)) (node (node (lf 1351717) (lf 102262635036730) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 936839987864404006) (lf 44535120453641) (lf 44535120453641)) (lf 1148553160883421374) (lf 128649974775836)) (node (node (lf 8633913990596238000266) (lf 128649974677576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 52232641372183) (lf 3514795) (lf 92367030583336))) (node (node (node (lf 81605370723245044590002182) (lf 98961684234292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 84670650449946) (lf 105015642742935) (lf 105015642742935)) (lf 9076870068535266394310) (lf 102263910105146)) (node (node (lf 270345) (lf 864791192066850870) (lf 270345) (lf 270345)) (node (lf 140200551833759) (lf 1044916486805815308) (lf 140200551833759) (lf 140200551833759)) (lf 811091) (lf 1053941275965161500)) (node (node (lf 810742502000967812) (lf 1080966172667314234) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 1044943978355015748) (lf 42336231399437) (lf 42336231399437)) (lf 3326235) (lf 7084360464600666636328)) (node (node (lf 3288719403) (lf 128649974808648) (lf 3288719403) (lf 3288719403)) (lf 8120901719) (lf 3457393) (lf 810742497637990444)))) (node (node (node (node (lf 1597587) (lf 864785693166534700) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 1053959967663112276) (lf 62126769446957) (lf 62126769446957)) (lf 69825498701903) (lf 3506557)) (node (node (lf 9731940489) (lf 1080962874132299828) (lf 9731940489) (lf 9731940489)) (node (lf 991285) (lf 5460866824533992112136) (lf 991285) (lf 991285)) (lf 1071985919098699946) (lf 117656804655190)) (node (node (lf 12819112095) (lf 963870383869182006) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 792714904183635988) (lf 13356277955) (lf 13356277955)) (lf 8523800679) (lf 102262634922012)) (node (node (lf 3288670217) (lf 105561170018368) (lf 3288670217) (lf 3288670217)) (lf 16040714439) (lf 3424565) (lf 8633913988392851816488))) (node (node (node (lf 188423) (lf 819754094939258932) (lf 188423) (lf 188423)) (node (lf 7084346957107568115856) (lf 1035945568885309526) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15772475619) (lf 94567329103916)) (node (node (lf 10403111059) (lf 8634112153373526245428) (lf 10403111059) (lf 10403111059)) (node (lf 4362575931) (lf 855758701897170952) (lf 4362575931) (lf 4362575931)) (lf 131407411994831) (lf 92363808899100)) (node (node (lf 12886220958) (lf 864793389479493690) (lf 12886220958) (lf 12886220958)) (node (lf 98531217785703672605851654) (lf 882793493800976416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007677) (lf 126450682888220)) (node (node (lf 1400875) (lf 117653516157000) (lf 1400875) (lf 1400875)) (lf 1761491) (lf 3457357) (lf 1080956277062434856))) (node (node (node (lf 614411) (lf 9371783757939645825076) (lf 614411) (lf 614411)) (node (lf 93091568025196665124454420) (lf 1080992561483350122) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 128108608643271) (lf 1144013269854748679)) (node (node (lf 819742003734659206) (lf 8633913996089433210934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405487) (lf 5903624713299868942348) (lf 106115691405487) (lf 106115691405487)) (lf 132507124957392) (lf 94566053412892)) (node (node (lf 55528894341157) (lf 1053944574500241466) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 7674728333653995716650) (lf 48933166948361) (lf 48933166948361)) (lf 3482023) (lf 1144042956669141020)) (node (node (lf 26941055131661) (lf 117654187327560) (lf 26941055131661) (lf 26941055131661)) (lf 999917328870719638) (lf 3457381) (lf 9371981909726180720680))) (node (node (node (lf 1433745) (lf 1035926877187407924) (lf 1433745) (lf 1433745)) (node (lf 1107989974220161174) (lf 127554087247904) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9076870068535266164902) (lf 105562445217856)) (node (node (lf 10404224882845061103626) (lf 963870381587365942) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9371810785588751483038) (lf 7453160222693544607756) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2023651) (lf 837769590141796380)) (node (node (lf 56628540203047) (lf 8855491099955487916090) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920055308) (lf 936857580050448454) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3522845) (lf 810740298346299432)) (node (node (lf 3154468903) (lf 126451891093576) (lf 3154468903) (lf 3154468903)) (lf 66526426865737) (lf 3391859) (lf 810742498980167724))))) (node (node (node (node (node (lf 1106053) (lf 819749695819005996) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 128649974677580) (lf 11879702695) (lf 11879702695)) (lf 8120967257) (lf 3424633)) (node (node (lf 1302663) (lf 98961684267060) (lf 1302663) (lf 1302663)) (node (lf 8120623157) (lf 104461859749950) (lf 8120623157) (lf 8120623157)) (lf 16108036264) (lf 117656804573256)) (node (node (lf 10478020867438799962132) (lf 1144014369366540342) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592289) (lf 1044925282898968588) (lf 4362592289) (lf 4362592289)) (lf 1728691) (lf 100062269456412)) (node (node (lf 6715398561535624495238) (lf 105558217130048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302214727) (lf 127557308186704) (lf 5302214727) (lf 5302214727)) (lf 3260711) (lf 810740299956912168))) (node (node (node (lf 4630814725) (lf 94566053642284) (lf 4630814725) (lf 4630814725)) (node (lf 132503030849709) (lf 139646433230932) (lf 132503030849709) (lf 132503030849709)) (lf 140202699579599) (lf 3441023)) (node (node (lf 11879456905) (lf 98962758172724) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399019) (lf 5534689829625983565832) (lf 34638710399019) (lf 34638710399019)) (lf 69826572574799) (lf 139647037456480)) (node (node (lf 14966579351) (lf 100063612010550) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 747680007421476886) (lf 15235375299) (lf 15235375299)) (lf 17114783975) (lf 963875879145439260)) (node (node (lf 128104447402121) (lf 1053947873035288640) (lf 128104447402121) (lf 128104447402121)) (lf 62128917192781) (lf 3391803) (lf 864783493874843688))) (node (node (node (lf 1368199) (lf 9371765743541136310324) (lf 1368199) (lf 1368199)) (node (lf 12282405043) (lf 1144040757645852768) (lf 12282405043) (lf 12282405043)) (lf 1053968771877191842) (lf 98965375254580)) (node (node (lf 3557007381) (lf 1053941276905127988) (lf 3557007381) (lf 3557007381)) (node (lf 4362575917) (lf 1044942874816839688) (lf 4362575917) (lf 4362575917)) (lf 8855513644349823500462) (lf 92367030124572)) (node (node (lf 11208532131) (lf 102260219117626) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 1044931881579446308) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 14093884496544902398014) (lf 117653516222492)) (node (node (lf 129204361732267) (lf 131948912148552) (lf 129204361732267) (lf 129204361732267)) (lf 46734814781461) (lf 3391829) (lf 1144006672785178664))) (node (node (node (lf 1155085) (lf 864790091213045812) (lf 1155085) (lf 1155085)) (node (lf 12148048020) (lf 720652914447876108) (lf 12148048020) (lf 12148048020)) (lf 135805324288199) (lf 100064886947894)) (node (node (lf 188437) (lf 864791189650931766) (lf 188437) (lf 188437)) (node (lf 140200686117039) (lf 7010429357724455305228) (lf 140200686117039) (lf 140200686117039)) (lf 974965) (lf 98960878764060)) (node (node (lf 99517413531813) (lf 1080966172667183162) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175328511995280900106) (lf 936845485422542896) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3326217) (lf 774711499716657192)) (node (node (lf 11068316686594672459788) (lf 6711672904) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 53332287348821) (lf 3457383) (lf 6862999537914772619308)))) (node (node (node (node (lf 1597573) (lf 837764093791649836) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 8053882956) (lf 12819226795) (lf 12819226795)) (lf 1663131) (lf 3187075)) (node (node (lf 1695919) (lf 1080962874132234292) (lf 1695919) (lf 1695919)) (node (lf 450601) (lf 111058929516618) (lf 450601) (lf 450601)) (lf 13355992209000575549482) (lf 128652189450312)) (node (node (lf 2080595991) (lf 100063611813942) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 1044931879968833548) (lf 12953567408) (lf 12953567408)) (lf 958549) (lf 864793387331960860)) (node (node (lf 26940786663461) (lf 105559827742784) (lf 26940786663461) (lf 26940786663461)) (lf 14027448519) (lf 3244331) (lf 819747496258879528))) (node (node (node (lf 13221568645) (lf 94566053871660) (lf 13221568645) (lf 13221568645)) (node (lf 97318390276241) (lf 126451891093588) (lf 97318390276241) (lf 97318390276241)) (lf 53332690018337) (lf 92363808899079)) (node (node (lf 14027202705) (lf 98964100350004) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 675614716802023432) (lf 105015911276715) (lf 105015911276715)) (lf 140203907735787) (lf 131950724448368)) (node (node (lf 6509830175) (lf 1053942376416755766) (lf 6509830175) (lf 6509830175)) (node (lf 55531042086981) (lf 7453367393773962166294) (lf 55531042086981) (lf 55531042086981)) (lf 16577781943) (lf 105561169854492)) (node (node (lf 128104984289417) (lf 1144019866924908608) (lf 128104984289417) (lf 128104984289417)) (lf 101553901350691461298454544) (lf 3162439) (lf 92364077596712))) (node (node (node (lf 79174032212100) (lf 7896044232040197341236) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550856883) (lf 1053968763756265572) (lf 12550856883) (lf 12550856883)) (lf 1603345245796859940) (lf 98965375418420)) (node (node (lf 10000416900) (lf 7084387493895012302902) (lf 10000416900) (lf 10000416900)) (node (lf 4094009373) (lf 7674755336560062316552) (lf 4094009373) (lf 4094009373)) (lf 1974385) (lf 864785690750451740)) (node (node (lf 15235080355) (lf 1035930175722291258) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 855775194571587622) (lf 48933166964805) (lf 48933166964805)) (lf 140204243271870) (lf 139646433132572)) (node (node (lf 6862972516324592599178) (lf 6443139144) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1761367) (lf 3408225) (lf 92365688406056))) (node (node (node (lf 79174300680324) (lf 864790092555223092) (lf 79174300680324) (lf 79174300680324)) (node (lf 3691307031) (lf 720658412006014998) (lf 3691307031) (lf 3691307031)) (lf 135805726941383) (lf 100063611633671)) (node (node (lf 270357) (lf 8486367065097252634678) (lf 270357) (lf 270357)) (node (lf 140200551866543) (lf 7674512144379207122956) (lf 140200551866543) (lf 140200551866543)) (lf 974899) (lf 98962489376796)) (node (node (lf 810742502202319010) (lf 1080966172667281466) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1053955576127045770) (lf 127556100227134) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3293455) (lf 9371720700947792756776)) (node (node (lf 96768634470540) (lf 8053850184) (lf 96768634470540) (lf 96768634470540)) (lf 66526963769431) (lf 3285391) (lf 810742496564248620)))) (node (node (node (node (lf 1335435) (lf 864785691287486508) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 117654187327572) (lf 16040583343) (lf 16040583343)) (lf 53332690001999) (lf 3416479)) (node (node (lf 3288473609) (lf 98962758074420) (lf 3288473609) (lf 3288473609)) (node (lf 8120705077) (lf 122054045843544) (lf 8120705077) (lf 8120705077)) (lf 130857656139946) (lf 9329115212)) (node (node (lf 6375858207) (lf 1080963973643927606) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 675621313871790100) (lf 4765294659) (lf 4765294659)) (lf 8121147495) (lf 102261292744732)) (node (node (lf 26940786663433) (lf 105559559405632) (lf 26940786663433) (lf 26940786663433)) (lf 14966972619) (lf 3244337) (lf 9371765736944066543656))) (node (node (node (lf 13221666949) (lf 819754093060210740) (lf 13221666949) (lf 13221666949)) (node (lf 106114751733905) (lf 131949449314388) (lf 106114751733905) (lf 106114751733905)) (lf 1585320401054597152) (lf 92368305848360)) (node (node (lf 10403094675) (lf 1080962874132430900) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 747672310840082440) (lf 104466155454618) (lf 104466155454618)) (lf 140203907735759) (lf 819747494782369820)) (node (node (lf 6509830161) (lf 864793387868880954) (lf 6509830161) (lf 6509830161)) (node (lf 1613956) (lf 127553684307994) (lf 1613956) (lf 1613956)) (lf 1040507) (lf 117653516124188)) (node (node (lf 1044928033423917192) (lf 1080969471739166784) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16107839632) (lf 3195211) (lf 92365688209448))) (node (node (node (lf 106507) (lf 8633913994989921583156) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 128650914381924) (lf 1482805) (lf 1482805)) (lf 13208400242012121219142) (lf 1053941275965161483)) (node (node (lf 5838921751) (lf 7896044233139708969014) (lf 5838921751) (lf 5838921751)) (node (lf 69823350956087) (lf 127552476348424) (lf 69823350956087) (lf 69823350956087)) (lf 202317723467824) (lf 94564711235612)) (node (node (lf 29140078370853) (lf 1144016568389795898) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 127554489614374) (lf 48933166964745) (lf 48933166964745)) (lf 3187075) (lf 8053850140)) (node (node (lf 8633913991695749628042) (lf 131948912214088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 118211661586583) (lf 3375461) (lf 1144006672785342504))) (node (node (node (lf 1187979) (lf 963869282075738164) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 747685507328426016) (lf 135802505322663) (lf 135802505322663)) (lf 9076870068535266394278) (lf 102263641866298)) (node (node (lf 729121) (lf 9371810780636921724982) (lf 729121) (lf 729121)) (node (lf 7084410014100092207262) (lf 8781316788803793485836) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 811059) (lf 1080962874132037660)) (node (node (lf 810742502202318980) (lf 102262635266106) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388872717) (lf 936856480538820676) (lf 44535388872717) (lf 44535388872717)) (lf 3375389) (lf 810740296735686696)) (node (node (lf 3288719399) (lf 131948912345160) (lf 3288719399) (lf 3288719399)) (lf 53332287332425) (lf 3482023) (lf 8486313016404165951532)))) (node (node (node (node (lf 1597603) (lf 8633941012189639344172) (lf 1597603) (lf 1597603)) (node (lf 91880723694654925561987088) (lf 117655797940308) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 69825498701855) (lf 3539325)) (node (node (lf 10805715085) (lf 98964100251700) (lf 10805715085) (lf 10805715085)) (node (lf 532521) (lf 7231754255613330292744) (lf 532521) (lf 532521)) (lf 1957999) (lf 9060515936)) (node (node (lf 14966595743) (lf 100062269800502) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 882786896731209748) (lf 13624713411) (lf 13624713411)) (lf 8523800663) (lf 1144016568389681180)) (node (node (lf 97318121824421) (lf 1144019866924777536) (lf 97318121824421) (lf 97318121824421)) (lf 16040845519) (lf 3473717) (lf 9371783751342576058408))) (node (node (node (lf 319495) (lf 8486322028001467220020) (lf 319495) (lf 319495)) (node (lf 8855301943827497320592) (lf 117655798054998) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15504007363) (lf 837768490630152199)) (node (node (lf 12013723795) (lf 8855473082258443518004) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 7305793433487435923464) (lf 4094124085) (lf 4094124085)) (lf 140203773485263) (lf 92364077334556)) (node (node (lf 12886220944) (lf 864793389747929146) (lf 12886220944) (lf 12886220944)) (node (lf 98531217821735768159698950) (lf 127554086961184) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 208915397509180) (lf 128649974579228)) (node (node (lf 58827831877675) (lf 6443073608) (lf 58827831877675) (lf 58827831877675)) (lf 14430134467) (lf 3490125) (lf 1144006672785145896))) (node (node (node (lf 1155211) (lf 864790089333997620) (lf 1155211) (lf 1155211)) (node (lf 99517816152213) (lf 9372026982006338224234) (lf 99517816152213) (lf 99517816152213)) (lf 128108608643239) (lf 1144013269854748683)) (node (node (lf 963857191810515078) (lf 8855274924974350483510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405471) (lf 6051198665889813790732) (lf 106115691405471) (lf 106115691405471)) (lf 132507124957360) (lf 1144008871808172060)) (node (node (lf 88253503491431971867082756) (lf 1080966172667117626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 936842186887659562) (lf 48933703852041) (lf 48933703852041)) (lf 3383707) (lf 131949449314332)) (node (node (lf 24741897609229) (lf 117654455763016) (lf 24741897609229) (lf 24741897609229)) (lf 1108007568553951382) (lf 3506533) (lf 1053934679835361320))) (node (node (node (lf 1695889) (lf 1053941275965325364) (lf 1695889) (lf 1695889)) (node (lf 1107986125593821334) (lf 1071944680499691552) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9076870067985174806694) (lf 105562445381696)) (node (node (lf 12550660251) (lf 100062001168438) (lf 12550660251) (lf 12550660251)) (node (lf 9371810785588483047582) (lf 7674521151578461880332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2023635) (lf 864791188308672540)) (node (node (lf 88858040197222780681601030) (lf 1053944575440011322) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 1044949476047454278) (lf 5436465227) (lf 5436465227)) (lf 3178789) (lf 810740298614734888)) (node (node (lf 7449468971) (lf 128650914381896) (lf 7449468971) (lf 7449468971)) (lf 5973385289) (lf 3506547) (lf 9371756731943835041836))))))
set_option maxRecDepth 524288 in
private def p17184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25605e8c0c80d714a42a74025812a00941bb806a8223016401f8201022215b20e2c1fd028a0aa413881c488d71114607434b803a02e405d834b08d611bc2844c2d8a561532191c32506461422615c0a70bd90a061c78344838b0a040e24c29896e1532613c39d0689309612382609847049c06e4c21895e1262603c045180d307e09482f685bf0b7c0484bff841204a45ff4c1d819e035405c8260983710f424d4c19814e13fa60bc31706752f962588090976302d4072403980720cca5d7cc0d001613fa5cdc55f05552e561cd8342971b090c1554623871e0eca1d6c56b0759163e31182f685030a042c74623842e15320bac01b017e098c0ba431d863a0cd230fc02d00991876056813a8c2f02b41d9460f805a13fa140c58517c909e613c8501050118262e6833c8bf714dc5cd45f780922eba2f6c02b09fd065e0fb81968007010400142ad8a760ab2247c537172912361af8bb0809700ec025444d8a72123a1b2c5390919070e286844c82ff00fc0bf406b80ae01aa02dc05b038503f602c80fc867b010419e433f80ba0d9219dc04106750606020833e81b300fc0c0403d807a03621b1c05d06c50d9e02e836684bb144412e43cd8a1e0f321e5c50f0795071602d81c486d301741b445438a6e150a155c53b05550f2628783c88a8b14dc2a245e5858e2e32227c50d089d112628684488897143422545db8c1217922eac6090bb516ee30b85ba8af3185c2bc456b8c1e15aa2d6c60f0bd916a62d685a88b4716b42d145938b5a164a2bec5ad0af9174e2ea85d28b9717542e545bf8baa16fa2bdc5d50af517ae2fb85ea8bcf17dc2f345bd8bee16f22eec5f70bb917a631185fa8bc7188c2f445c38c46178a2d5c5ab0b8514fe30f853e8c37187429f45ff8c3614fa27dc5ff09f517ee2fd84fa982b083c25782e103ad2f9601f8be49793011c5e4409d8a6e02725e0c06317812f0e0318bc2973b01245ce407380be01ca0c3c047030d0dbe032836e8317011c0c54189808e06220ebc06303ad073e03181ce83a3018c0e841d380c6074a5ccc0631731075603181d4868b01241a240dd808a0372071c04501c5039602280e480ab010c02a406f80be01ba038c05f00e1038602280e081bf011406f410380c2040a1a3c049068d0d260248348868701241a14ba786422e9a609c02f17452e3e0238b8e9823046c5f5c04517d5303e2218020981b011408d80dc981700b45d1434b80920d2a604c4af0aa516e62d585b880a300b40284c0782360242602c14702e1300e10884cc98030a444a1404f80f6021c0274bff815e2ff61c8809097f71bf416b870e97f30244004804e8b5f16bc2b045738ae616c20cbc03b032d2f960fe8be48c2316c42dbc6110b6d2ed611a80908adf02ac09d4563808e081c0484197832e08945da8be480eb158c03a43ad8b820eb22b6c56f00e9158e2b68563009515ae2b580748bfb185c2fe84fa97c7082c26e423d80f608f2303c0470c0d2f7e10482fc8383016c0e045a78c2e169a5e4c207030d181e1038bde8b8f182430345478c2e171a04ec51f0832151a014c029013a13fa156c24505b20ab22d2c09f17c5157e2af85a48c43188c3108bc880a700b40294bf787260242300c02b00a501b604e806c8b17183c2c545858c0216122b1c6010ac52fd631185a497e3023418045698c2215a25cdc5470c3314fc5cd86208b1b2e4c2eb45899752112a2c0c6190a7d1566308858c8aaf00fc5f8406d80be00a403640038b0216242ab85590ac216d40014bf38ada01d2001c003009516ce30085b28b9b16242e685b497e305140c04bef80562e8a1f1c02d07c52fb604c83090b2916662ac85988007000c19e4be380be2f8a5f4c60f0b010136021804c8ae718442b945af8c1e16ba2b7cbe90add2fae05a80dc82ef018c0bb4be982fe2f9e2ac858882ef083c0e9416f82de00340bb4be5828a05fa2cac21f00ea1654307856a97c700c40364be180fa0c025efc147030d014e021805297bb011c1098147031117d626a855d8aba17d25cac5150a8a2e5429a42fb832a116217cc2fb01160be25dfc4b50a9d053e20183a9177d05360a6814f0a112f4e11c8bd297b704cc21a4bd98a2e14d25e4c51517912f5e29a850b17ab156c3024bd382560c522afc55f0c27184c29f4bd18c2a10ca5e7c24704c52f3621a86158b9e156e2ad86150a7d2f2e21a85c70c2e173a5e4c5370a8d172630485c8978f111c284459d8c1216725e2c23b04560242223c01b003a111a5e1c20f039d2f0610681d0977f14d45dec433076f181c30485d087630ec403f83b697770adc15d80630292083c0e84bb985c20ada5dbc45d0a112ed62c0860f0b292ece03f808d02752ec61a98acc8bdf01241a2852d068515c62f78570975f0d1422e84670a112eb61248260975714342278ba98a7e176c3048618974f01241ca8342974b13f428183de9747029427fc043009d04fe05a80ce827b04fc03d813c83530e441da40518086029c0d4805087c7010c0d6805087bb0f8c27f83dc9743047c09d4b9f808602a40274b9d871e0d0a5cdc6230c252e660a581ce972f18142ecc6170bb1164629f85910bee186a5cac6031727188c3104b91843a135a5c7c14b041a062a4d0c9a107de0fcc4c649a19316100c4d04b8d843a078a29ac50b0a6928361d283a91419) (ReplayFast.packedGroup 6 0xa8c433486b854621aa66dcd1119b534b60c8845893e30fe41fe89f09a570fe41fe89ec9a5312942474d27815a0ed261dcc3b0215349628e84a50a85348e09d83149a430ea443f4d1f8042095468ec3c10a11346e148883a9a3302d413f4c4f8782036c62747738ee60a444194d1787e6123a647c4a5191d345608c80908e530b3416287288e2b0afc16687149a2704d430a4d11857e0b3438c4d0f8a6e156c3028c3e9a1b1bdc16188589a170fdc1fc89f89a13342416682c50e49342637582c910c5341e1fb83e713153416119830e841b052c10681d69a070fdc1fc83e713c9340615f82cd0e2533fe28a851b108d33f642982c30de133ee29d853910ad336e42b82c30de9332e29b8539119105d605a817498e70e6466d434b813631ca0cbc39d069502a605485ec812f025c0cb4b7587422dd2567cacf199532ee1518cba86c70dfc1b14cf98236037a5ccc20d173133de2408344800311540004cf5874e10ca679c5370bfd33c628082b483cb0b2c0ae81e4977314045dc4cef849e09ea676c2e10a9d33ae1728cbe99d3092415b4607833e181a001c0a300e100060008002990f14a41de842107b531a663482bd05861c92555c32f190d2a9e58a8aaf01ce2aaa079c0f3154d2dd61aa8b7499cf0aec0f48bba8a070a8c14e885e891b140c569848d15ad2a8e43d89d1019a1cea281caa30a050f6629883d904fd3396197832d0f5d2846517832f1421338e0a0820102fd3386015813e88831104010436386320dc41b14cdf85760c0266ec463184d336e249836e9783052c5e04cd9814a0152616c2fd185a0bda262c1470315130e261808f0989335e0e481ec962f2aac0758b1699ab0fb41f88cd387ea2892017c02f09fd331622a8cc48c2b185421b4b7596ea0d6c5bf4cd198fa134a665cb7506ba2e02567c35106ae2dea551c35706aa2e1a2abc1fd0aad15b656783751545140e5bf835f170111f628184fd07c111e623e84fd08f100162938cca80030014000856c999f10e422440138026001c19a43c987760f22556c0ed155933360748aa695532ab40738aa8962b03d407880eb1629022604480790765332e0248047096a11f2664c047008a091c13f40d9808e011417282788007000c06c4cc78282331610180d8998710f424e4c9188d23242660c4bd087a11d265fc52b0a9d32f60a68186807b043c059803c99770a7c14a878691e70a8c4794cb987321244193836e996f011406f8015012132d630285d9089132ce25a8c1b8a4e15325eac5310a112efe1968b65887611225aec52b05ca15425a4c32b08912cc608e8c7a96230fdc1e3c32d18a9070e27a83c703851a6e167869a95ff16fc2ef469b80d216f62ff85bd06f91a4e29883da8cd701940318c1a8cc3017c031822d0c7b059c0f54333866619e414986608c77149c5df43338c7618f43358c9d0d2e1a6c3528085010601dc02f80190012018c00b869306660ecc1d1832915fe2d74588818703ba077c5b2819f16912bfe1d1832916a209bc5984afb97aa2bfc1b88afa97ab0dcc1ba8b3097a30e9c5e8466d82760c42335c6730c7718ec149866a8ccf0cbc22446658b960f2231dc63b0526199a31dc63b07f232cc2e58bd509da146c1e4866d065a19925eac3f90582142c29d8bd499670b04285853b0c3532c620a84128c770a4c31d459f8bba167a657c05f00c608cc0f74cad8876112a655c5ff0aba134a2fac5f50bfd32a62ff85dd0891329e0ac8c668c3317ac22645458c3215120a9c53b0582054a652c06500c20ef42108412994701940318c209943059c0f84c9f80a20c5264ec0150102037264dc55d0bfd310662085809933316c1e44c978a1614d43028c958bb2156c278844a992708340a581889737067c60247c9840e051c0cf81888f831f243e0832b0f61054e0df8b9a82a305440a985089923051c0d18188991f14742a24c8d823a0242055c0ab023e02421a4c39d0691322e10281e9029305240e74c89803a033a30fc0a50c3d18863108602990f10ec0e14c8598f6024403082ba9907146c29a4c8186e60dc45744c7f89aa31f62ae860a98f7018c107809098f310fc297850883eb07d40a181db00b531de047807f18eb0624006804c98e7134411240e5824202f40724c7187360d2219bc395066d31be1598bc298db0b6c12782b498d708241804c698e260b2449d426d84da2c9a633c439089531961dd83e70795318e21c84a5089611642e185d6813b0eec04e4bcb87760f9c20c8bcb0795189e2ec844a813b0f9c04e83cb0b92189a06ac0b70205034606a800b01a13186251854498bf083c17f433786420d12198c331001e0cda62ec5ff0aba135a62dc5cb0c3531660aa826698af092415d4c558a8e176422484f50791314e124826498a309241314c4f8a620f92626c53104f9312e11c84de8b2316440f24c49848e0992623c1c9057531161e58c438b96183429a4c418b920f2a61fc5150a6930f611c8314987715f429f4c398c0a14d25dac1671849089e1138bb4986f12e40484c3584660c52619c233062515de5fa85769863072424b4bd597aa14d2617c1c90569303e12482b4981b08cc27043798292074202bc05d00ae0de25fec22d061d0de61d383788b6304d408445af80be027c04845698ad216c22b6c33d0b5e012a237c11f015a2ff2154c43d0929)) (q (ReplayFast.packedGroup 6 0xb9c0484df5826a10d26b4c4011ad118863108c3e9b630a74152877a9b2b125c5cc847e959f2b3c56b4d6381b60f8470183de9a9b09446fa4b638cfe0a5432d4b3996722d8c1848b3a9a3b20d46ca4cbb9222358a4dcce01137121be2988db083272d2c56b819316ad1dd64378cbb0ee92d661528b4585261e2a502c40714090816259820509c1078e0df81e28eef1ddc201877c930314ec29c8980968312b424b4b0d8a5a3472584cb991a992c165828b59161a077c5a24b05960a076c0f08b08960b2c140ee8b409a9b11e46a68ba697ab0ef45ea4205840a082c24b4e0f840a073a6dcc07b1b71048609080de9c1b0a4c471423d811608f258bc28f05322112078cb1701e2039c5574e0b824202f406e4d9f853a367a6fdcdfb12960ff44b14dfb87f237ea704c23303e52e3615f8b8c9c0f083c0eb405b8916016a6f6c27f04f6049406f49119222100c6f64e05842606223bac29d054a1dd2701c39b068938064c282d3126937fe1238bd49bfb0a84146879685030a0461384e28f6b1ec404e87b49bdb23ec47f83f9120928e66f68a389b33101c6cc4dfb8806251a6fcc27f018303042844df780fa01ec17e4df58a6234726f9c49b0966073a6ddc24b049a0082128c2511b75133603e807f0999379e6f389f09b77094c010439187220eca6d2c215031135c62008407139d28e64a182d911e9289e1d1843693e336946dd8a24878314c41e082530a11233651c89f1144d21c64388d71119921c64dc829d10e135c614b8d709ac7358c48c4a4d932e264c4ce83f71351265e4cb83fd07f2263251cca0314720fdc5264b39860a0c1c59c486f90de32ec14c87aa9be337c4145829f0f2937c647a828f0f55239e49d82d911cd37be15188f69bdb0b5c16a88e09bd702e405d85089bd3094c13d4a1d908e0a443c442df87460ca41fb8b7685bb0b7416f43ff87fe28726f3c4010812208a6a6c52d08ed0ffe1ff83ed13c528766a68a1c9847171c61f43db87c2308c1ed4de5850e23e26f1c43b169124ce28a851b126520d614e883490df32ec4374d3380fa01ec17f48cd9a6623326f0c1b90c1e06ca6efc5151b953776176863a9bb714645eb4a358a6e14e451a4c7f894631fc61f4dbd865e376a0f3cdbd03cd376e19689c885df0bbc25c854e907b0a4c14e883c9bb314b42848441887e11026ebc2930f21367e1528788906b0a8c41a41f983f2026c2ca4b9788722f645cb844a9b2b36546cf4da9882a36a26eac4151799374e0b1816b004137463c482870f2d168e29f85a301960972555c32f079a2aaa63cc3bf18f1373e25a8cb309be2ffc26e4dcd884e1532332c3bb0cc9372e29a8b971959372615188e68edf05743b74dc78baa17426e2c58d19591dbe3b787fe87cf0f9c1e44c05806a30126e1c3a70c2937062868ca89b7f128c226c43b089936f62c985e08c3317fc21d861882f705ec22c4a17865e285a6a3c50d1a8d19961978664885701fc2154dbb880a27626dcc08d076536de150878e9b6b149c2a74db3877e35126d8c3bf0a1136be2e483cb018a098a6d6c4191a4917e62e985f898bf0aec62f82b69b57363c63e8bd89b53127c2a64da78a52364a6c0cd8110de0b1c3fe4da587f60ffc4f74a27880e289a6b1c92307ee2412669c2870f21265e66989969a07335444188af07ee227a66accd507f6358a66ac87907fa2252669c4031311244648883fd11fd28ee2818883052a264a50bc3bb19310fa61f48d03080e335450f43e9942e28ec1f44a1799a6285a51dc3eb07fa27721f4c9ef07d228ea6d1c3a7075221ca6d0c2931075367e422828b10dd367628d8bd69b37101c1fa88a28573018403182b89b330fd420489dc91d3146c28c88e89b2b0a546ca4bb99772364a6cbc2e10621365614e828511e9364e17085509b230a144914d8f894a134a6c6c39d068533be1278cee9b17093c17682b69b13100c6874d8788322f6a6c2c3ef0806278a57cc0d715f1360e0ae815b0ed133be67782b49b030b14165882090cf0a7443341d185760adc10781d09aff0e8c2194d7d8806112c6bdcb970a6935e6142890e92170a1c48545b180d216c26adc5111ab52ef62968508906b0a4c41a4b65977a30fa332cb650bbf19942ef47e98fd21b2416386e49aef0b1416682cb0d9d35d6197832d138935ce1978c989ae30a8c4384d6f865e31526b6c2db0b7f06142df4d5b8596356a2cec3d515e513de2ff85810bba167412e84f708950f361e685de8edf056c3b74d6b8c16179c22b483f8a2e20fa6b4c4071441359e16d8d6584720c3a6b1c40310e92f8e5f184e49ac314bc13f4c998a1e32626afc23909c135765e2831499df2f046774033806601ca6adc15d1a8d32a621d853919511fa616782c90fd116fe2978cee8b2301a42c8437b80d2186c2df837a9ab3028c03743cd8b960f326abc1bb1aab00a40f94d5385b60c3a6a8c2d1061d353e176852b0aa1353651983f313a9316e62d83cc87930cbc1e44d4b88322f326a4c321072a0dba678ccf10aa11d461f587509a8f14e421d85889a8b14a42844d438a5a11fa6a0c2c30dcd34fe14988469a7b04cc30a4d3b880e10244f34d37886a0ede1db853490bf34dc42482bd10bd34e6285850d117134de16282bf126d34d614689009a670a544dc4d31845a07ca697c3bf00413446275853490cf) (ReplayFast.packedGroup 6 0x2b7c0a0817915da2bbc0ca8c1315d202540bf85830b6e0d8a00cc21719ba0e7400c8090812b09a40528ae104de2ebc56c405d817e030201ec03d15b1012e2348c770689010607c8af0805f049c06f4023831e05040fb83810082026c03f839f07322bcc576805d00462b7408684310ad61704025834d005e2ba2025c381075600bc640402380ba0e040208023009616d42d98be717e605fc08a811304d22b6404a8ada8097012c57a405980022bdc052821508ca069c63a400180aa00045724055835e3362000c0a5005e2ba418b8055173e01340008aee80ab02940178ae900b200b456f80d915c2069c02a40d9831e060422a85b517ce331a02cc0a5079e036456c8059005e0c5c5744059814a046c06f800b173e01345778001035e2b92025c31b070e0cec19e804b15ee115457081a719b1012e1e7804b01b22b6408d805881b30f445784059814a037c05e80e3196e002c56d82690416085c1088215173e01345728ae715c62b84577818d01360514088404b879e02341cf8af307aa2b6406f800b174500ee0528043180e024456c811f0b39008e1aa834d153a304c574400181b22a740fd809b031a0d540008ae109a20e0453081a315be008c02585610aca159c2d685990b56088c11283af03b20b1c0ed830515c62b9c0a58c6f17822b6c2448059095212ac01d8453083e17ea06cc1fb09a2063404d81a7035a2b8456f845501b2331c1a6858515d2165c609822506122b720c0c455062e0e2c0c04cf799ee0ed2677c52b05da153c2578cee86a30d44562835516ed0d461a6835115a127c64f88d71881235c272fc261179e397601a80ce95632ac414e829513292ac643082a3112126be1188d1a925324a44d782d312f10b5e16b88ed05b224fa16bc2d705aa236a556caad156203ac5914aad81f22ab24dcca391371396e238834894232844529431f863e0cd272cc0ff19d1344e1648d1283f312b40fc4e578576048c15a474b8e96032c3794e558196032437d4e5381460e4258ac509055e126a061c0c30205267e48d896905a6267a554c5370a76255a31cc2c705921b42077cb1501de2aa2316c355069a2b1a314c62d059a18a2316c62d059e18e25e6c50b179939461d384369943017c0318ca08c530b2c314464385460a743214e4f802a0024067466198ae19841994cc380ca018c6614e4d830a06e2725c05f00c607ba724c2e5061d391e03280630935315e031806118ad360e1de84129a37059c0f64aff859e156a415c47f174e12523e7c29b1a35113e3be88a702b21fca0abcd831056055c3e7437d86fa2bfc2274c6d839231b263dc12918f50336066874098530a5c43b4427884e30a2411c9e71a162742226c44d1045391605184e49c871d3406586f89b8b148429b82d905861512630cdc518c1390621e8496839b07240e6817082f7148c0bd4cbd823e04645dc427388fe32f41398508997b084c65e4e3f85ea037a5fec2e517f938f6170830e8b7f0bb42df42ab85a20aaa0f1c2c103c538ee62a8c389c7300c40394e37849609826a6cd4d004138d61728b5d19d60c441878e11873e3842214c52908521542719c527097611da718c7f710aa06fc45e4e2f85b209141554d39873e34e25a0c43d16812fde25682a89483018c1088bf687db29041f68a2e9c5b084c0c3400187160002715c4c3098e0e7c2a84e298422075a713c1850365389670085509c47143c2ad4d7b82ae056445c4d39842e132268bc0e901ea03dc5574ccd82a2073a664c151178530c622f850881df03bc0958b151999282e50580d7121d04860538314817b02f40904727848e00d41314543827204cc3934385871a0e1421944a7805206c220ec4a7083a150a382c0b501c111ee21f834108f51a9e2868c9709d613a42c446a38a5210842a646a18a0e14041ef469f881214d234ec11d0c391a266bd844e8707061413c41f9887a11da08bc383022e07e233dc2e3061919de38282870ddd19a624f8c0c8b1b323c2c68c668c9b026c1c18594889b10ec2ee85eb089a112a30cc50d0c3101d629d81330586185201dc03b00e918866288bc286770e1c18d833a8c1312bc26f45a7895e125a1e9c43d186103661c581410c11034e0958d96810f0d445bc40118b4e0aaa003c011000e034a03cc5311991011e023869d00f219a42988cc90c9a0a74351407985261a8a023c0470c9a01e435080871a71011e03c86a10d46012402380450c4219a4297829704f20f4c33d82d108fe036424f86a71a2e1a22310c2870d450f4e02380450a0a13f413f40798d46011c02280870cd209e41e9864d052e01e433d82db0ced0f4e04386690d4630940aa869f0872112c2ee860b0d120fcc5ec40798a76021c3348047008a09e416880790d4614642858297048619ec06c86a70d121a7c1f9843917b2188430283d30bf9021e06b80798d46021c03c804500860fd455780f502762c8a226c44d02aa06f40f64d778466137a69cc6690a5e3322631c51d18c50d2e0fd834a8fd335dc3f449818a6e260267cc5111a71338e05a8cf8998b09ac671460988aa18246624e218a1a156a70fc23102ce06ea64ac50d192938760648c409c37059c1304e19849a098a5fbc0ad17ed385e15188f0986f14ec161855a896f12dc61b4e1582ce2eb2709ce010a9e1544188830f1c23082c0554e0185d2))) (q (q (ReplayFast.packedGroup 6 0x141c02544279a1a0afc166871a883720ec201883688330b34161884e82a31414280850702a208347148476882f1c543778715058621421c0cc291315036605680d8800b001431d402386e2008a02ac38100a906062968180803311c400c43fb8a9634e21e8c43d1c650ed611981ec875b14b423d4191832233121b9c529084d094e1298df886af0b1c2d8435384ae1dba002c0051b9d05d6005817486a3190c5b1404f801e007402780dc869f08442498378829b05341a8835706a60d3c561414d829a0dcc1ae835915910dce5b8835f157d05360a68b7286c704cc09c872c83ff0cbc1fc8e3a82fb142c2c08bd70baa13ac5a4414f880635fc2e785d10bb2171c6888b48821317642858b4909e2156a049c8c7012621aa07fc55d03b5024e43f8093118a042446488c7115603fc45284190a3e053a084c109118d05ee2ad83a90b9e32ac6d484328213042445580ff114a0fbc28c85350c1a174c21984150859042645580931a42231207fc4cb0dea05ec08488c90ace03fa0bdc109119214a41b98cda81ff130c07f410981fe231c61185d081ff22ac0998093118a348421b4093916a132c1da88c70126332c1fd4093918e159445285191156143437a83b50ca6195c32a86590ad62d746598841117a10e45ec86050c1618342f385d30ae2105c20d83d1086e0e8404987f90ac230341b1849f10ae05ec1708d650f05024e2bc84390a32133c7108cfb05c22ee42a980fb01fe127c25b810903fe1164049806902fa0eb21e8c8c70ad632cc45e8bd90c0a176421c8b5d1082159445285190a1a0f422b8c8ab118e15ac65988bd17b218342e986050bb210e45ae88410aca229428c850d086a0f4609585710ff2329c1e845718ac230cc1b182e110ad15ae32c86550ad633ec212842305c22f14187456b918e15944528519076a2f5a2b2c8c7076a15942b38e210c0a2f6445e84b519d6320c42045678a520dcc67d45659996231c1da83fb9c420fea2b0c3bb1135156620c82d90bf513e625a8cea89a3145c5eb44cb899621fa1dac87f1136231c26583b5046622d41e386050a6a30fc28d88c91c922102265c4051155131e5eb853509e232d21fdc60507f5130e2e78e21116912ae2878c408953143c70e4475819231121c9ccd10a6903661c980d888a70cc458f44318a1a10e45d48b48885b2d7414988408853142c68743fb90fe232428a869e87c70b3c2c043d1987a1e0a0a6c14d16f90ed63fc82cf0de90ebe1bf8b8f05690eae225859f04b90e7e0488423097e02521cec52b04f638fc13f43999ca607ca1c7c50d0a1e27421c5c3e1016a0f6a12ec243057e097205fc27d04fe084c05f438783620dfe109818a82f30b940bc433d867a15421bdc2e1067a364a1b9c4211b250d8e29d82450bf90d562168d24869714441fd80cb069614442d1434b89f2310219fce01085212da19ec311061e38442a7433b86761b3c15e86cc86770b1c160870e8673143c62d431b95860dcc56042a795f62cba127c24f054e1f1200dc32306850036006801b019d0c161098c1e85b721ec439832f10e90a9e3e0824f06521eda127cce50f8108963a580c9018e2262111c4af19d508862938550843f163c2a842158b0213c42244203817634ba0ffc3f3067235ac5ec41fd813e01be018806e83ef28e449a41f587f22f5a0f3c01b001605c20f0c1e70895077e0e481f083b70e9c26941d7895e153a0e0c23309c906be2598be483531c9c61241a7848e0984626816d01b600820c7c4ed09d231020c0c43f068211d20bfc50b0be905e61238c25179e0c3c13d8035173503060608b0f160e076c585414d86a20d6c565414b82961fac14e88268297052c0a6881705b620141498826829b0a8c413414b98a2052c05b8e5d1759052e67482b70fd6093c1428804828b29945338c3a828302bc0d441279a2e2ab208fc2cf06f504661678590822b0fac1e44111845a0c52079c50509fa09ea078c0f101da03e407940d9842e3232060c0c116b6077c5a340c183c207745a140418986132c1cc849a800300040208a9c817f05340c4400180022b7407b8af0814b118c241409b88da11cc28440958a9a13f424a405b88aa0cf202cc1ff00b501561a68c16809705440eb403d811a01ec1da403b8efe0a743ec402386fe0c6419f4019842a0e74263400195ea008c575800100322b9a011c0a500462b840d3804b001e0132011c0a500462bdc66e800f09fd008e05283e315be33640c6805515ce33142c28597035e2b94182834b15de0e3c27f800f19ed006602c8ae100763362000c00115ee00f45708cd9035a06bc56f8ae500320e4c0118aee807b029404a803d0099025601e800d0426062457a846908ca2bac0008af680ab015400c403d834e2bd201dc0a507c62b7c0c68cc50b0a165c2c385710b0615640d78ae5060a09ac100814100022bdc04a8ae300c6084404d808d0232046c01d803d15b5026e1088063014a010c5208aef0046024204ac001014a0f8c56f8a6114c6076c0e08221043e0a9c04d8caa80330294021811d00322bac0008af7042e2fe200cc043014a2cc457183e315be33640d78ae503fa05040c68179023a02540bf85830ab207d4244801915ee122c6a48aec80ab015457081a708d231da02ac395071e010c052811d00322bdc05f805515c902fe10180a507c6) (ReplayFast.packedGroup 6 0x23e2208c32f08221032184c455071e008c2ba89d71376262415e89cf074e27c430a830918b915d623585730aea271c50089ed1a5610ba2bac455057a0e3c0118575139227bc1d3874113e2344a2bac023071e16042ea828d052e27c45eb857509d60b6c2244575804616042ea86a717ae055427584ed0cce31041cf88f88ae7261c4c98a4d0a7b10bc4c6446b871e11544e8846b131e27e434681131202146c4f3802303ea0b0c39d446b938227dc01182bd0ab6173c4f3836b0272394222ac94d12aa113e4a28947129637ec217401b848e006a217c32f03fe104627584ed0bbe1122207c3a716ed10366b78c3887ab05541cfc0c518910e5e14e887487131404282824b03ae2f0c2d34375853a0a4c41b436b9a16279a11ac007046a08c42428cb30c762fdc5a0839718f50da621e8d9486cf10042544365857e35020f1c1e319590c96142890482f314ac0bc431b837e179218cc2a313f1078e0f185e0862f05541da4095800e12bc26e86091946025424a8bff09fa075a089c0071c69043e149890081fb0a7443d40d3824a087a059c2c1057a205a02ec29311f5016e6f288728047008c29b88cd004614dc4fd89db13960cc41978a88804714e401189ff1ad214e401189d501a6264429c89ff06ca13a429e89f5192e004c0aa80c5073d008e1b285390a76016c02e8421084a0fa4206840b0662362c53a8a8f15122ec418c8a730166043c07e85750b72008c1b38a9106ea394c53440b193b236f44fc405d80ba0f541f4405d86361044257836a80b70d9429c833101621084206840b07d2362c5478a89063201742578bf718422a6c6388b8f07122a3454183690c22016a058c365063602c41f483bd0a52321c3518551066e309c1928b1481630d946a7831b066214ec21784af0a9a025427e8337081e29b45448a971536169c5468a75071a2e3c18b80b102262a0c02d857301f901762088527097601742a7442f863610462418a9887ab14a402e855087a713c465a8bd8873f314c14b809286d701742a942ed800e11aa066c0cd13b101e625d83d280bb0d9417680d300ba01e2138c32f131101761b282ed00b9072e1b5839e81cb104424a40d381ca0d9421180d3000e0b8415c849b1c7a365c28080ab0396167a110c007178a12bc189861709c1034e0728421082a0d9429c84e913d627fc6c280d31a6d03961b282e11a9e369c2a9822106922ee40728cf1171e0fa454b8a8715062a3453983d504e223f21b2c53b129614ec554853912a218b449b842f12aa088c1b2853b085e18b449b8bd308a910be29d844f07622aa421784210a7625244aa83ef152110be29d844f07621154549842f1521115629d845512a9190e06b8a6e88ab001c554853b0c5a24dc29c89510cea194c2388223095e195427e85270b4e12544a78b8f06d62e9c3218c091c0208ec270861714f229fc22a8a768c8714ec29c89511552194c23886431291195629d853912a22aa43298471129212bc321854c8ca714ec4a583b1089e37ec54846438a7613a420a894b07de34da316c53b054625522fcc4370bf22e421f5c42107bd0c6e25d8c1a804b0f54012408980ba01e6706899280bb0a8c1458904809302d406f404780ba037a022c31b153d010e14e8092802713a42798c44800f022402480430c5a01140628007008e004c1f586830d0e14646218c64800f18b40228047000e190c34180790d16198c28d81ff0d01190e024804300250116022804301e118b602480430d22004e009814c8c3f33d46d481da8bfb100406483cc87e710545ed43eb87d60ff41f9869887d71a1c1f5868289431b6c16687fa89370b8415c837a86fb0cac1be408789422b4c0438b7e84230b0416186d0841f125424d82111999012e107804a8beb0b4419e44a196ea18b4566444f889e25141d38952889f0e8c1d4895e86cb1e6c14888d0867f12841b284d280d70cfc700806a82af055c227420d841a07b2030c0611a29078e2c981e28ba3014430f8314869b2dec5c0834d170d06860d080528b83020462b82fc8b7b14c41f0847d0a0e16d22dbc50d0a1e28a22dac86f1a990f1628483c3878a0f0c01045b385920b0c4678c010f310a262d982890dfe0a44397428985120a8438545b38d6e1b1c14686ba854f2bec1538afd06ee2cca2d8c5b1058a0b3439145b190c20b2437445ad85860afc37c45ab85460a7443645a38a6e14ec4c24569853a22da2b0c1c903dd0ac60b38266804b01542b480248187048c15880c285a71584169871e86cb0dc41b2459f85c20ad22cec2bf0d99056e3c4815902b61ffa13ac27506fd166627e84968b2f039c59a459180022c6c0ee8b1c8b1f31445e782f8847b202c14287fc8237049408d83110479161e295827e879b0cbc1e686668b0b10e45a44583874e135a2bcc481000915c61d48d128ad739543a780c71141159e0de8b408acb23dc14887ac8ac30b4c5fd454b82c205a401042d385a61cc416c86fe85ab390c06480c7113d0b4e16a82d30e190fde25281da820b388c2e7850f06520e8c1fb8339086e04142de410381862f1c081451f88022812265c4cb0df20a8c37244cb853a0a5439744c3854626aa25bc1a5041a07aa249c363134e04c43aa447b8e4204e439c442d90ce10b216bc2d7125111c625786a288670a74453442d935a0a5445c404b8a02)) (q (ReplayFast.packedGroup 6 0x23ec2af87351c5e06f44eb8dc5093e129425189d31c8227521abc2a708020aa61c78357055230fc3028361186e1cd21b0cc3f0c0a008c71142a980220aa21abc0110852255a15cc28d14990aa60118d9d120d0a9e153895505861d02153c01105520a9c15c82c30e6a1cec2008521081a1cca15cc44f12990ade20089da8553255c1618742854f2344161870083af12f4660839505510516034814481cb12bc0eb8c090a0213f407282b6846f12e465f420b85260a943c642099c56153a066c2930e0102ce29382ee808b0a9c07580450ada0dc41bb8aa081432b5c0758b3480ff08fc104820b0aa9016e09283e4803706dc60c81b28023016c4ec8011003601fc15287b080ff08dc1cb405b8022006c02d8cbd1b2d016e008801b00b60b8415c8e3d1b2e2ecc066406b86e601aa02dc0110036016c1b083e880b7004400d83610166006c00880a106ae01fc02d852b05dd01fe05980a106ae004400d82e10572044c67480bd046e121c217807f166a035c47c423785c238f46cb8e59046e04ea1b0c52905dd0d5e20889be80b710bc02d40a18022006c17082b902260282087c5010b3d028608789f8803727c400d406180d22c0a00dc0610022006c4c489d9014218141c780230ab60b2439a40a1851a2f6447d8ddd13a501860308a4d1326263c29e898680c327c40504007800e018219ec0070b790ce60038e128613001c1e242f1800e0f0a177c00709350ba600385b485bb001c2a540d9800e036216dc00706790b16003837a834f001c0d34203800e080a159c007088109460038dd8835f001c0d7406b800e01aa122c0071a3d090600382dc846b001c6dd4227800e0942110c0071ba508460038b308157001c0554179800e16ba081c00708dd03360038bc48123001c0484021800e0082050c0a10206220c16280230162033419c41038142006c008838f02f2008c2c0855b0b8e173c1468bd9044e10540818df50e02377439e410391fe37744f440a193e2084400d8011071e008c08182210142160429f855b0b8e15f42e78235104e27bc4e480b10e82047c1ab8d731bea0d8407d83b9196108d65ec828d0842089e6598d4f120508860038c57049214a4177837308420ef43518cb30aa235141788c851972089c20982b3135e07bc2428e44820700441c7802313f2279c39d82c9026a3754081421186320cc41f4813d042227742a189bd065e2cf2108c3bb04220a8c4e44211827a008c1978c99167a0b2423d41cb83561382081cd4f1a69006e081801a82f30b1416486e682070e3c0bc836b0205070e200840c82f315cc15189f10165040e01189f7131e279c39d89c1026a0b246e140b387620cc4051ca01139202c420789ee814318e439082cf102d01fe4f28411137901c61b084128023001c1848455071e008c008868513a2006c39a82c30bfe01fc4ea80710a5210841b986a31c4a127c11d8619037e113203fc47100e3276401189cd07d2376a00dc98905462762008c3090036004403883bd0a5210842a88cb305d2040c2098d49190d01c6008801b061211541c783e900e2084403f80b305ca05e431d80a10162070c41340a1804616042e385c917b20e6203fc21107d20e3c01189c10e76277c4fa8825077606fc6208119018a31645514071995e01c403f80a11392279433289fe8143008c2c085750b8e0b9431d81ca80ff008c16187410e661cdc39f81130776045428c843b0e02171412285e880e3008c4fc873b13be0b0c1dd83668023006c198830908aa0e3c2578ca3044611c403f83e90022028c10880710aea272405888270e8201a45894071800601c405084e08147001c65184af181a36e430b8d5c8023328c03f84710446008c4fc873b13be240416183bb0a3209140088287188221ec062838904c5004665184af046630346dc83b3014608840f7853505a206f400886048167008c2ba89e513fe08d448283bb0876172c122852509f5025600382410a0217d40a9401b861211541c785df0036025405984211966008c1c785810b8e0b6c1c780b1195227fa16dc9f103972f644e1842f13d102ce01180950ab6173c2c085c90baa171c1f4846b046a10ec5ec83991966105405985b9130d02ce33389bf1bea1cca04ac2bd05861c8200dc38f08aa0c242ef8ca308e20fa403f801b10be0b6c0118581193217241dd83810469006e23884af00460254059801b0b0101fe003808f00fe02340e5401b8b9208d400d83c8846b27244f283e713dd006e2e485c7051a2f6411a852b00360da41ccc9c313d20f9c4f0423591f223fc1f388fc812b12bc04a8c090a9a16640e38c2d1b72138411a84dc812b001c65184af08461094205822717ee0254270848502ce0e622efc02313f2263c4f3836b057a177c4ef8421196627cc2f0c51703e9177e1dd829710f60af401185811b5e0a3412389008b7304544c5446b938a27fc08a89e28387008c2c08c99067217541dd81c302ba21da16dc0b1065e0b6c14b89868793261c4c68d070792262a184c455071e0c2423589d7137627644e789f1074e008c2dc8bd71956146c24f8ceb11f516e6161873488d70cc41d8846b1392280405889ef074e27c45bb446b861211ac22a838f0802008c2dc857517ae16045ae84eb0a3217542108667137916e616184110e6515d6011858117ae1754275851b0cce) (ReplayFast.packedGroup 6 0x120406f8103179e08e461e8bef1c99040e06f8095048e14bc0c2827b04fe049408181530bda120417e8bdf0305040e2978185090212d4659847907b20e0206fc0950902037c3308239187a359408e8103062e359411c84810971040e25a8cb305ce040c27142c5865a24220a5c99f0546239a06fc0950902037c4f885ff18ae15e41b340df8b3e12041998004812b0254123852f030a09ec13f812501be0254123852f030a11ea04ac14b012a24cc2378bd70567102402e40958296149c162866105de11ac250850b17ae0acc28d80c5125a202446f809504c50b160a5805d08120d8c5eb851b11e50ace285858117ae1724276851b0796245a153c43f1b65054e04185c082970a9c123852f030a09fc1628153184a05d42148c2502aa091c297818504f609fc09280df0a2a0b440a584090565052e612816303522f3c101814a85671a3c630868c829706a4123852f030a09ec0a582b306821a4c1fd8d4282a7091c297818504f609fc09282d1095630946b680df02aa17e420489810a162f5c35384ef106225e40a98a588bf3309434a84f28957091c297818504f609fc09284ab18ae17b62f68bac8957091c297818504f609fc0928bdf1bee0bf404184ab0bdb037c279c2470a5e061413f80db18f20882255cc490bda06c2153c2c513e210a41b384e909e614e451a82a70eb9033662b80cc858b12ac1628185048e0bd6293827b05ea0e62255c2c5030a091c293847b84fe036c72f4363827a14e42498a7a858b149c00883630cc20b1420484aa86c70d8c23d4571881200421b1c24913e204f432b84e909e614e453d83630eaa0a9c510447b802227c423d42f385460bca23dc50b08f616045eb85d50a3618546e48bbf0ae111ee29d853908f60bcc38c896d02620ea42fc457192421c242b888f086cf142c2ad8605187e2f5c276851b12360d9c38644ab8a1619542ad86050c722f5c35384ed0a3605543088267018a12ac48a8807012a235232bcbd709da146c30846558a7613a427985390e320a9c4b2459f8a1626042ad86050526244461f859e8ca714ec29c82f3051a23722fac50b0ab618141f485f50a6918e669d86150a6918b628585810baa156c302853509d613b428d86151b92199c62080c90e05185628d84ed12260d9c383461184c2098c0aa80c50d4e12ac48945ff827a14e42498a7c8bf714ec29c847b14d61c64034895c8beb0a8c47445e98bd21c5c16788128bd30b0416186d68bcb179438b82c9127d179615e82c30e5515b62b686c905821b8a2efc6f3059e1fda2afc55f0fc9113e29b844e826b04d472845c58e0a049a2dec1250aa1083645383f9112d06d610681b48adf365c71e8cbd0add13ee29d85390f390f8e27d83e28b73146c41f453d8802266a1f3c3e70a7a1caa2daca3107f2291a262c5250d760b1c359421384260b3416586b284271ad4167876081ab08e40dd81b9098a084c18740c38186048c06a82628b5f046c188812907c916a6283824d07b5167e1498dee895312a442982c10fe915966fe85648b330cbc34d457584c2098c2b9c1e71cb915b616782c30fcd0f1626f830f078a13922afc2cb059e1b822acc53b0a7225ea000c06900011556149829d1085152e1518b448a870a4c14e87708a7b0b3c40e40018192000215cc2b91975128629d853912f911d62508475059e1bda292c2cf05921d92290c2cf05961b8a27dc2bd058e204a25ec2cf1a950ff64cc83fd131d12e6180818380fa060c6f044a9857e0b2c409449b828e062223dc53b0a72205223bcdeb019d0bce29d8539128108de179823688eb095c16584a088df14dc29c8a5e88d734ac2038a2288ab0a743c2444f8a721f82226c2a50ef1110614e82a310c510ae3a88748838314c46b140d99aee070406c8d048847111c6f5440f853a21a21fac3f5080228621f3c2c705921b5a1f1c81d058224fa1e0c2471cbe111c1e04397854626ca1b5c2a506d50cee19d839705860b3c406401f88260dbc130801f001e05c21ebc29d1185094e29d825287930a743c043c581b20c521e1cb41095a07e46bb8b9885d701ec215403b854a00ea141c00f191102f605e82eb073102f61238283017a33a21ccc27f01bf091c06f80b504c50e5e164833a86ef0b241bb439598160c521c7cc0b18790e0623b8479087e2e521bdc27f02ea397a1bbc0c9031d0dd672f800d01b60cf21b8c3bb09510dae15187a885430f5c28442538a7225ca0a5c247179e34640a5420b84a637b20a5c2211849047e08f88e305221e8208fc28d05421e32066cc51049209840b1816b1c2a033421e8316819b080c5de405d80e2082c08f8515019a14d4200805c819b142c01185c702960f8c0664251877e094218bc24905b309840b58bbb18a20ab605b80ce841701c41ba8e1504150aa625181da854f100423a411f80220aa2038c357054e004450189f9120a2554044874113de276416c82c30a1a14840118317104e156430985fb13ca2fd420a83bd055a36f44e480fb00e2047a18bc2c30a1a008c6de861317ea38bc0de831717550d5e04482a700220d5a1b0c4ad18950d5e1058d65187a0ade08e8be102750aa61498906854f0e3c00882a70552280c500890512aa0adc2d48e2f037a1d046e2849f094a128c4fe8e4113fd0ade011853e85530a9c1c7801100460aa415b8dfb06ae)))) (q (q (q (ReplayFast.packedGroup 6 0x33c00e824f061e0b4408e861d09c212b42578da5032e021c19a814c849f08cc2b941cd8326073400341d5968212120e6cc35062a13642b98c5104c6322c0ccc505092d064e2438398830f001c1248c51006a033c05b81cd057501060208496810f0fa40cc4085858a2432032c48d00e1014e24b849900ca0bb201bc08700e1001e01b8053000e021461e80bd97de099a042c57f000f014c71b8c25006e001c11c81bb09020e1a003c053184a38dc02580070242061a003c053000e0fa40c98331049e2dea025c08f024d001e0298bad00a60fa40258e3703aa0214612803704ce16940038b05061e38b405e876d05261d8a003c267183a003c1308507047608ac5d08006810b014c6128037062a0c441308bad04ce08ec26c85570a0e14042828c1d001e121423f80850685012e0298037076a3414025826080a700dc137838f00a509be13783ff08c200dc1bc8d65047205ac18b81b90d3a138c72d848d00e22f3c1ab8e4d04ee111c23b4379876609bc1ff8461006e2f8c27284dd06f20c2c60785750496091c0b88071001e363424643b3876609ba230c3ff04de036401b402595a22aec5628aaf154a2ae4565802515a90ffe01b859f04de0c3c08e861d07fe12040b58037061e023c6af80f1023a033c22384770a92133409d43ff897a167c137803702ce05940b6848507663034230845b0a9e11dc1878c5107fd0ece0568bb30765167e01b8239046612f6047857301e1001e5d9800706de104a1ffc0711c0e0cc40f78d59029a118c606426f84de023c077426f806e30f412f8c350ae9036665780d884db09841258386833b2adc5a9835b16a900960ee80248333167c05ec0bd032a066455d40bd956e06745a6404d809a09bc1358b2c809b09b45a74037806e02f41ff85b7017a01342e880bc877728cc1948a12817b00dc05e83ff061102f625e8037175a30941ff80bd14ae01c43ad8a43146625fc19683bb0a760b0c64c44bd897a059c05e8317006e0ffc1578a5d0eb627fc524807512fd12f601b83ff090e0c2201bc3e9006e12f42dbc08f0b1606b42dacc0b01d32cfc0748b34897b15fc01b439b86b62e745c34037806e0e661f48309811e0282090c07d011604ea01bc0bd006d038e62b8249061102f62418019090d00de01b80bd04ce30741f4808f0056028205ec0bd01bf302c64f40bd811e0fa401b80a0811f02f412384ee806f023c1338c1d005600dc0078c25017a2eb40388127176613b4171408f890e06ac0b581a3035a059c24180e3024202f409583e9055e14e40478bb301be03c4067801d066a0b8e1a1814c8243091c297827b05c609ca071c0e3017a049a071c2470cf60482047c03d04e6038c0474273848e0486297839881bf27943a08011104e280c25e89ee809b099c0158bef02420132047c4ed024d0216042808f01be306c1cd82728b3f1efc3da87b286ff06e41bf830e8b17099c0158c1c870f0e1c187457f8c02014c13345578c0e38dc5e4454f979e0d5c2978dea81af035c4934521943e035c48c43a387462852047c08f17e113be1308263006a04fa236c46d04fd13b65d98d26836b06d41334075875201d21e6c0c908720f32273c5170a2a16d2260c5170a32268a215c01111090fe60c78bd6812b10ac04a43eb91aa236446d837b11a5085630285c70bb208520f8c3bd0a520faa031c3f9086d017e031805f03e112e614887a284e30cac13844b78e522192255c5011c52012c2a744a78a722bfa21fc2b905460a4c21f82a50f1512861a083da887f0a4c70b8293106a0a8c01388ef11da2f6430285d911c62efc21f447b945a281c2c289d48847108c0674479857a0b1c40742c190320b0449c446f82ce11ae11883fa887f244c6f18908840f081c0c5442f85920b1c36a442b85920b1c36543fb83da07cc1eccb8f094d0dee1fc842e86cf0b0429043638a72024a157c50b0b6d012e157804a842b143410a418f89ce063a1abc2471cbd0ce62858d8885fb14e430c42f3826623aa12bc42b07f20fbc3a34059979e09fc05a8e5e8033016400c852f048e06141bd8c24836b00dc60e40bd8e0a386407040198032016405e81b48207040c16782c10e3106d612b82cf058206d212bc29310020b0c3654103902a0b0c36c40bd862e01660138e15045a0ac40b380591c2a08b470d81670205009e05e802700320cec12b815085cf0b9c40d82c112750b9e16382bd1021095e62b81fd89e6309205ece1500322ed40fe40278032009c19d8027003202f40a8c1510526025637f82cf1005009e6cc8019176a385404a80270bc907f60fe8293119e0b0c37f41fd85920af40dac2930df9060e0c1881f058225020c1c2c7057a20520afc81b059e1c9205ec2490a5e061405e4151858e0b2414686ca8287050c39182cf1031050e16382c90da5025628c851b11d20af446b4027804e10346344027804e24e41618722804f0b2415e8710803302540b38bad012a00640138167056208b402ccc1d006200ac25b81b0804f02545da8d7105e618b200cc09502ce00641588261045a054431e81fd0629006604a816703062ed41ab81d904ae063422883311c36194c28081510bea16a46a4840916f62d2c5b08b85004e050c0af857f0b162fa402c8557171600645ab4183846235540da410383760544014863c81bf130419c4095812a) (ReplayFast.packedGroup 6 0x3c0b5807302c60cc41d8804f017a033c05b825f13e21224040843d00d611dc01b819708ce053201bc163000e063404d81ad034201f403d8d33006e317c0e740bd93e202e62c780a384c614042838c5101de026c02881a100fa2ce40268ccd019a200a035c06b046a064a040c48301d101ae4f8801d077e033c04084830179013e27781750a0e140411a80e1011201ac02780f0808337cc24a403787d2028a007c007027a099c1308bad0172141c280824b183a00ac02085c5183a00ac1ed800f006e383c5a0404184ce30740158007175a098412585050172010403d80dd0237001c081c13d024d010609e812701ba022c0e7823f037606c40208465092d039e29484bf1b99037e21086a305e2360c1b68491046a3512066c59101ce2c0459581dd165102f62cb8b2080b71404283812900b502ae72382e8814b14ec4bc40a396ae2d8459a8b37038a2dba04dc60f09fe00ac133409196ae06545b440078122001c02880bd06290246003826717de0c540038c2b04cd020600e852d094101ae1ed8341090501963358192806f06ec23481b08033037c5eb4007800e0064298824703522f3c01b832300ca380c23b84ef174901960038019179e06a401b85310097091c23b84ef08d900de00c81a9179e001c0678015006d007e0c284ef1ac1006600f83b1009601ac114822d003201940b581ab055e065c051802300ba208c6f380eb13921d042cc89d880e30414525400f983a003c701834502060f7a032c48304c206dc125818a803301ac025801f0762001c066806500320cc40484019800e08a4066852d045a0ec40d5845d014a098419880710a0e33344f88497003235240438b8916ee2d7c5c1848b077501960358007019a012c00f83b100ca001c29681ab0b520982025c01f00d6020404d804b04cd026e1d8826d04be058c198848303720ebc048c0f100e102060358661003e0ec400380cd0102099c131816b066201c411a8341029902063308007010200d412f8163040627c40cc80a28103001c2968261037606c42838469062a30441f0406b803e27c40e6404b82c6120c1bf404580ee0204691401f808a08e4119801f048e15d201bc24706e9007e022823b003e0234336801f011a011411d80070466012c035823918d609242ba401f808a08cc025823b045608e400380910236007c1318037062202ac350403782521a8200fc045047208cc115823b0096024408d8007003e0c4405586a10ae9007e00f8045045608ec119804b0122001c12081290246360c1de8321030e17bc664401f808a08ac11d82330096024404d8007006e04a4091801f1b0500de11c8233045608ec048811b062202ac1ee401f800e08e4119822b009608ec04883bd027e1404130803509fa09040948123063e007c645849709b200da0c3cd4916820cda09fc11b0b5e02ac1f2409b808a08ec6dc813b008a08ec6dc80070466012c035831118d631446dc8beb013503560c3819c8137188c1c883dc808b0c3c18a811d027601dc0908007008a30945e781a9048e04fc298827f028e0cf41018c910646026c1404045800e0c3c18a811d0242011418081f11822386406e404586620c545d9861709c2127c187811d027601dc6288007175a00d40ea81630406033406a8e1517d615bc124812102f20b444f880cf003a02dc2fb82bb029a0d3c02289c9091e272a0eacbad18a200d400384e509c2121422d852d08ed073624380a2835f2db41ad8b6a833314b45db838a832f123418e80f0832710f40c940a387620cc40514193961a094401040f181e2064c1ae835915a5064e563835f16f1040e0468bea814703c405140bd981602f207ccad701ea02846718b3e814701741d880a281e32dec5c3835b15ad03ae50089c9074e27ba06fc1031b9617a206ccb7b159e0e6c56b4097890a023e06c8c348097315c199402582420c32003c0070b16037c003c04b000e0c0c0478193032e133c61e8d65039a04740b581670c3a0cc427284e10902068c25884b3095e0d241f4817901e2097c06780b7017600540d782eb08260d3c0128cdf01f203ac1348b2b012e2ca20cbc19707d2120c18440f981f203ac59341978326012c003819704c22eb413381bb0362140460e846908ca00c46988368832f012c1f48007087a153c0b38331032e008c02e874113ca276441382cf06e1065e0cb804b02ce058c0b58007087a064c047814d174e06640dc847308ee03c20ccc43d08c6119c24e84770c420c3a0cbc19309da0c520c9c04b000e08b40c98c251c6e06d41308bad04ce14147078c1d001e065c11c8071076205320cbcba71b1a12720c9c04b03560e620c3c187156a0d745a8418786be0d64559404b8afe012a043ca0d142a28dc16f8a4a8097064c043804b07d2001c61281b504c22eb4133850100e230741e18acf001e0d1a025c04b010e064c0c384e50d3a0c3a0c3c04b010e061c0c980d9011e001c1858c8b1682065c3e4834909b609e40324197892e14142ba4087800e064c0438197033207366128261175a0c3c28282048333021c71b8007032608cc5d68e0f03a9065e0438e370326001c61a831504c22eb426c8e0f0331021e0e68193000e021c5e78c5104c614140cb830f040b047430e84e1040a12bc1804197810e31440c9800719160752043c1cd0326001c062800d006a)) (q (ReplayFast.packedGroup 6 0x3a405c80608003001c1588019027a0fa4000806d00e6002c028409b8a5609f4017855080fb026c03e824d019e00ac12380e10235026e03e801905620e2404d407d9c36028c257826100fa040427785868147006404dc48300220cc41f4808116f5022609e88210e5e23d44ca89a501de01a457c40858516202a000c00101d201e405c8b03163201a407a400190421cbc4ca8001133900ce09e804f006501ee06b8a3e80f30a2c385406f93620a2c49540278a7614e44bf40218146009c21d82af008e156c3098dc10be2178c508833f0e8a28241bb802080a303841f48aa6808f0b2415e871c80672084397899501de0512013c72f136226541e6899c803300640b38007176a10fc00780270a4e12ec650803307a2075c6ab822f0ac6109460d40338032001c5da843f001e009c21e8527097601e401981a5025220aa019c01902ce001c5da843f004e003c15884bb1c82071c03c81f300de01ec17b8db4804f006401382310065007e1b6801e806700645da8167004e08bc130824b0906026c053402780322ed40b381f307b2346a00fc4250aa2030c2094019800e007c00c8481004e12b46618579001e14bc0c281f8803302f400c8051048e0b6200cc051017a001c06f815500322f3c0628033008e001c05e805101be055400c8bcf018a00cc4c080a9000e0222019c981006603341f1403397ae13ac28b801d0985006605e801900a20f0200cc0ab01be0554028800700660cec2fd8085006617ec0aa833b003213ac28c8517003a28f2055c0df00a202f412381a3014314ac1ce84470415014605e80f701be0144055824707d213bc07c85b5014103e605e80df000e06b412384ef020502ae0b58163048e001c29880ab04fe09ec22180db02a60882028c0df02d602f40b180f906ae2f3c12380ab0886014207cc0df0342068c05e8bcf07d203e2080c19f0346137a07bc01f017a33bc2958237095e153406f81490816308206fcc25017b03dc003843f003e02f403ec163001e12bc03e85a7184213f4205854c80fb12bc0358149178601f41c88c08817b007c0078007087e2eb41c482608153102418c83fc8113007421c82a30a79021605483f480a302ec0e0401f93e2007a023c40105cd00de22585dd0c1614d415184c0803f0214123801f000e011c0448bad18a205540628051085200da044c047000e0cec09884290a2e0e5a023c085048e001c2958089030a358401384bb04f6049421e847f0542011a044c0850112362c080835681130214123812301122f546528445184a2f3c0b582ad01bd02260038089010900de01b818f017904c629a86050a1610a42ad853b12f225a420689608247001c19d80850a16048c3028bd90a6a156427585810a7e17542c98c2502aa112c4b889ab14a220b418d8a4e8247142c2ec855b09e214ec29c8253089625940aa839f0025022619d850b01122f6429a84eb09d214642c08a3d1436175422583d5031d022619d850b0c0a156c29d8123011224f449c893f06f624ea091c4e90a76048c4ba40898a1618142ad853b0c1a174c1238089002603141328155192a256c4b581350e2d02264b18713026a2562042c00701ee0cec044813105722f5c28d8085121a1c1c48f8105122502165eb851b09d6142c2c085d502fa02142244131800e03dc278853b09d237ec29a86050bb20fac146893f127209c42244129884214a40f885bd043d048e4af896f03fe259a07bc00702a20a8c0038bad02aa0a4c47588ed080e1a9a05cc13902621d5a027c04f1042013c05c40ef809a1cba051c0ef014503d6064882881e30ad472b82fe81df26d4164875a810f021c0408b7681db13a426340eb924e0a2c4d6402197ae0082074c28b121d037607480ed01ee2c9206ac9b7057a260a066c2e703062aac23c82c0817b1a9c5154037806e2f5a05cc2c90db902365128a37074e2822040c081011a28a2054c50d0b02351c5d585d51aea11ea053c1bb040e06da051ca331426285c521408d86520cb4507408186560cb45044077941a03aa035c1cb09b901461f38143082210bc0af40378a6e325c01b404f859e0b1c397404d826604c44d4404192620a2c4db403d819200a201bc013145500a600983f88043243c1458994801f001c09e800f00ee026c7278c9d01dd003e003800f087e00a470d81670492008401b4029801e0c5c003800f027a0be4020826704c6093401e809b005201ec06e89f10145010600382f9087e04f401e809b005633840538c1d034227c459c804d11e900f6003843f006f27c417c813d13722af407a8b3a801f001c09e800f1c36059c1588249004200dc60e81b5006207cc09382f9027a2fac01e89f1011203c40d280d5009e0104169404f835e2af2020c2d704d607dc020814b065a2cf2020c30705e500de0b3846b0902387a010c09b0052029c0f9401d8a1a1622007c00f02d601cc0b18331000e27c401b804f0082007411a802104c602dc04489f1027a014462f807b011a36e430782e280a301442408b41087a2fdc2568b08803b04f400e80cf01710106007816b006e013c4f881630662001c09e8041046a098c0c9808900a30144054812680a3049c02881ad05020d32020c01d0886033c1318c510a02010419085a8809f13bc0ba85070a021414124823501c216a4190820e806f001c0448007027a) (ReplayFast.packedGroup 6 0xc02480a7004b030c0848025007a221a053c0011112029c0be8010814f149c29d836310a212ec67640498092041204fc50b0a7613a442c80e30a69022e2858bd717a2145c45f40498186042401288870192004c05340258266022a001c019000208e402484b50c76027c2408cb309c60b8420a8003004a030400887f3029e1fb2024c0010032142c086804909d2145c2dc855b0de62d742e783f28093000429a8605042a004419580490fd9043611c80191c9200046d041098dd60dec374410591121bbc44a88a9087217f2081c0011079040608082cd05961b7a080c6fb059e1ffa044c483011103de29b84a51b1e323c692811702fd03b64588403110903860968bec804713a429a86050212008a05ec17d065603b204fc48106c1022e2858dc31ca213a41db4089845a355a038c8b111420dec4494019853a00040448071114e083445d88b711161bc40998019187d01c6000808b017a0184299809e80c30004030822d00e22284208889280e314546a98070817b000407b40898002022c28580ef0112083445d80990a6e181405e80d3876a034c70440898116359c077800101120264273809f8a3e101c06640898a161814070808881170a7404f8001020203a411682b30aaa20f467f807119ae0a4c045409f8002040c0748c3d1aca382408e809f0275040e000810180720acc21440ff88520d4c35340718a1614d430280891ade037a030c06100e103e6200842881ef3354214856b00522282017c185070637a401740f59ace0282077c2390902389a03ec07d0ef103ae3f882cf0dd9033e0678cfc80c3104403040e985260a742af40e7854a150a072c8931186161421540e38c0a182c07f80de81c3142c30280df06f6105c444832f0429030e061888e81bf1ba461b884a81b30b3415f86b881af0a6c3cf40d5859a0afc38f40d3986a34145d9809f0421033e16682bf0e2d03360e18894818722b41bd889c817f22341978898817b1fd457f86f081731dfc165876a816b1e041fb8778816301a41be40ab8546103a054c9a1052e366a053cbd707f2145c11240a39aa21512050c56d06ce0b342ce402582ee00940e9409b88422d7204ccc3f17b20f5a046c4011b61022e0498839107633fc423853518fa0aa2044c6eb186e2132043c2cd057e1bf2042c3651091020e0fd8099021a1652040c7cf19a61df203ac08105360a1c03a40818eee0a4420d407d852220e2024c50b0dd2012461b84a70852212c049889305c2039203dc7eb08061fca03cc3a51b4621e203ac79108061e32039c0510ddd01c603882cd05961b52038c7ef059e1baa030c0490dd1016e456840311010146167805080b321f420188a880a30b343f94049859e0b343f64039853a34fa01ac00d00020a8c15287ac8057001c015403187e2361a00ac2a505261e5a006c031001a00d400a806d02da016c29580cf009610846274015802a016c0008c0500d900d60068031048e000400a806d028e126c5ee808300a2016c14181a6802b00c4295824700b1003602d80310a56091c000800d00da00d4067847709de005405d827f017e117c002400d80b600c41238001001a01b42778d6103420a0c01c83e900c10036018805b001a14ac123800100e20624702808b009209f2038c05b000200c4295824700e202ec05a80be80e300c429582471bd901b6612803080c3004424380d880b72f3c0184051800215d2027cdf1009b0a8c5ac40418b9e17c430f4031800e00c2007c00f054a1e4a007c291001d00ce3d187a706f61e92018c0011be200ae15280010a95009e36286c30d820dec35f40198c1a174c728400f85261e4a005c2a51bad0006000800b18ae0924007852f030a35845e78c25016a13cc6f6400f8002002c124800f00320a9c21080270576360c63986a2804f003c00c800b04920ef46a284211c162e9200cc051000e006402780410e0a0fa4015800d018a002c12480310066074407d853f0c3615f42e58027009a041a018c0070032013c000800f0a4e01041f4813d001a1c140058249087a038c28480310772022405c8a7b1646148403d8d731415014670a800a80833144005c001001614b40038041048e061413d8051194a054a028c1fd00010106007800b000e04a2005c00100a2002c1238001030a0bd2005c0010a4e001c020800a80a3003c2978247030a09ec6b0812504e5011e023872f0586250a020c481196618ec25a8305070100ce09e8539148624bc24986428057143c2908a70804f1d343a98c650ead008620280748003001c0008bad049213bc09e8127035a0372000c001001e2ed400c85a3000e0cec198801f006600aa00fc0810161000600c80070002009c5da8e1b0496007c25589af0041007e21085070a52039c2a8821f003e0d1402d402180220cc424183b10042020406a8a0d16f1009e0008529000e009c1b9847108420ef42a880c31b0635241b7832707ca37fc0694033827a27c405c8b3c80571cbc4ca89a9133a04144c94027800e0cec008801900430cc41d8848301022a2c5bc8a0d011a1d7c0388a1480170064198801107d20ec40434001804201f400082470a560034003813d0142108c005802b013609d40934021979e0006000807d0032001c1f4802108de00ca010c3e90032009c0038041004203aa019c13d018a38e4019808500f2))) (q (q (ReplayFast.packedGroup 6 0x14600b800902e500fe06d8d60805f000c017848100aa359c5fe815513e234141688c3500022ecc30b8d5f093e123c04c86a70c0a03542ec80e4805f01545fe822d060600040c681d9090606144f883b1053a030c0388515187e00bc302860b0c0618346d1855d1726174c5b28b6716aa0144269841d086e107c0fd803f0c8a2fb202ac00100a9004e6b683e90006055400986a6806f02ac21c8a3b0812000c0aa803680a7000402d80990c0a0a74061807100b2315402980be80b7000414e8cd4809b00041f480990c1a174c3018b930c1615743028547031a0a7403880c3009a014402b888c80b3227444c80531141015e6d680528027000402b80611a02096c00980d480af105c12b83ef083101562208ab106f601261518048802714540098c3f17ae3114302825909ea189a029cc3f0c1615742f386050bb2145421c8c67199e363c69484a508b2115c0c885cd00a901462dd8d6f19ea015c2c181db1ca219241c68082809b228c44a8115111100be066888880570654631402784aa0b72011c0230002009c003802e804f008c006800100060554013843f0512013401585b302da09246178c470392314405b80f1042e014a026c001001a159429b8bab0656047a017c02f051a12e2017cdb711c900ae144809505221492013c00700470a7401182931071008e41a804d004e0a740018023058600ac0b7802f0ee638f417781e9021d00ae01182c3000605540c6805b00b200ac1168e3d082e109c419863f0c82146c02e8403085500ae03980a105de0144294802a80b308e471e8417014220cc02c851b10aa10e46be842a80b70634001815519fe197c32e88b10202016c46580ed00bb0b3c29a860b0c1a15742e981db0b0639441c281fb01c1016e02c88c3110a10e46be402380b60204011842a80b7000c0aa805d00b608b4034405b8006055403a86a70856016c03c80b100f501d602e800302aa08e4034ce3d08560cac0118bab0a76214202ec00302aa03b435340598902023a026c537004e000c0aa804d059a0a1c5d5832f065623ea026c00302aa017428a832b1a061a22015c3ef01d5009e14e82930dc1000e0138002803314dc05240038006219c00180190056013461285b0809b006461280030056013416484ca809b000c01584b706f63422015c02700062ac400c8c250546000c0158049853a2192015c0231475009e612801980060134001801180023472001c00300220064612803a8023000c0088019184a009c1528779059a1afa013c2a500323094008800300560dec02482cd004d0126612877a80571df416686c28047100c05e4011854a000c0088c250046009431981130f8e0ce43d740238006008c0088c25009200ac02c852f0a16367c67582ef093e12ec27d855b0be2076c22a4059880e10a2024c0d30022008c27c8003184a012402c877901fe100c3d740598006008c0088c2509f2012402c878901fe100c3df40598022000c0118c2509f201242858537085214fc20185930eee1d9c35e80691ab607942b387ba8093142c0ab87690f861f5c36185370232351c0de8b410fa50096444829b0f8500460038003004a01d421480bd002200ba011c00300460064612809700920b94295805f05b50126024807d0536016429b853b199631b442e40598a1616042ea80e50a16156c214805b0116016203ec1d90a1601f404485370a76113c63680d6811302243e387dd08621efa044c50b0ab60c0c214840301121ef2045c6250be20d546c740898c4a17c43dc86310c5e03da03ec789011614dc64d406d887217542ed8d2d18cd0126152802b853a1df2012c07d05360a1c3c74023800600ac0368023053a33ac24f8025011233ac24f852b05de024c11180488127024c67d82fd17ae145c718402582ae00943be88a90fe6222437785d70a2e10e403485c305f60782011c00300da008c14d82870ec6057403a86a6804701b400185b900fa01d40118bd681171e1405a8788810f10a40ad86a6805f374414d8a1c8057000c2858019184a367c29b84290b021754203802582ae319c3e8829b11510066001802b01cd000e00c80030a4e00941728b5d013600ba001c0030032000404380a71079021e0018d3b00320094675849f16ba105429582ef000600040438433053a222c04f808a810f00645ae84150a560bbc1728003000208e4111830d04a604ac5e68432804b040c001c0190006029c012852705de021c000829310660b0c37040a780022ff4314811280a3000405082e105de38f46cb8d650a26086409584750a6a182c306855d0ba6135424f8553082a10d40288676804b000c00c8001014e0304074822d01a60092060c407082d029e053822d03b2000c00c80c11c7a0004181850b082e109c06485130a6a037c043c287010d037e30685d30c16157430285bb0002063407180df070a015c2c18e5103f604cc09781370c561652064c427053a142c2dc85350c0a182c30680df0aba174c30f40c181a6029e001800101d100961708cd706260484104852907d1000e01280028113100c00840258ae20062001c29d00020064001808901920094001801917fa029c48580c10031032665785788113000c044801900062ff411683b507b23822060c0bd0021029e00c80011112030405388a8818313441e9832b0021000e14e80190002) (ReplayFast.packedGroup 6 0x211400a8cf9126200dc202803d005a00ec01985850a521764020403d800602cc29388e10a760afc0bd40398006008c41e4015800600e449a400d8002000c0068015126900ee0018839053a243a01bc021110500d60018d791121007e00180e7162e000c073801e803300641428293051e1be400086c68033000c385829d054a1b8400086b6802f006400b400f8002003a017c24302ba32b40df81e30bae08645fa82ab061d00b6016800300dd00b600388c100060a14495400f8006003a014c5230a3a24d200cc0010031009649880231249008614e80030649007e3ca82850f0d0066001804e802f000c68e4011802237c2004c15d02b221140008794800b3644001c0050006005c004867c802f0a5414f8651000218d2004c00700060014328829d0d51001600280090002000c1b587d9053e26b2004c007000b0014001803b002d001600c80210012007c00181131a0a0b4461a811d000a04ec69d80ad0cd2123a010c003085a002400f8231000630d46828d67005a25dc45c875905a204ac01e401f8026000c2b4842d0226001428a8021000600242168113000a31b400f80fd019e0ce2010c0430946007c07e8d3b07520e4a00fc8a7053a291200cc0030859005e01287d88013000c00480fd0012000c4fc4009801200bc00f4009803e000c4338113003e005c00f8021001208e400c80ef072a00a200cc0030012359c00c84a9003e00d452a85e1145500d60018d6709520ce400f4005800a22ea004c01f0012000c2b4401f800622e40018a290196007a004c0350012063400b403580062914004800307520634267848702de33e445c882f1af6086c1658a8118b9009614c88b880130024012802f800610ca012c0090006291200bc0030075002600487750226000c0048017080602e421487da802f002400187d88013002400b80218006219a00bc0090752005c2958d81000633e44d6882f043a00842df89770a763172010c4cf0906317454a8a85015e050403f40178012000c6c083a919f226b44178a5b043a14dc62e400982260ea40018009117222ec2018dab116635b42548428801333e400180091ada12a4002833912ee00843ac40098006001420283a900120b2c19c802514a50026418882d1b5620ba002c29d14b5000e001802f0d4a000c01b8035005e30940aa8017001205c4002866b0d5a32b42ec85f1001a1ac431b80450d5e32bc14f867e808b0aa434b4005806e00bc00b80030d5600d40048c2502e2055462b8679001a1ac431b802b0d5e32bc725867f02a60af40028d470d5900be01a8247008a014c612816d02ca00bc0328bcf0a6205540288037000613bc141804d00aa351c0238245009611f2017c03500a6011401b802e809b015c6a387de808b00d45e7804500a2091c09e84ef00b20372022c05300a2000c01b8035001a2f3c062804507d23094123816d02aa0ab40268c470576339c6498485012101360018035001a168c023804c80af1eac16486c6808b1f543d587e30f9601143e64053806a00dc02981e706ad015614f89b480a7309401a4051800e00d2026c50d003a160427a84390b9228bc1f683ca807b031c01e401b8596006a024c15d05960d2a022c09d060e2f2a015c51d094a01b42f984d5033600aa01fc25918ce12942c68c630bae17641008b930be2349426984d5083e193201ec03d04ba05540f981ed00ce06f40858577171900f62cd85a117ea15ec5c6810b037a019c0f74035800600d200fc0d1003d00de0018001006b034416a801f93e200d2009c9f1003e0cc400983b116ed00d600f84528067120c1f483b100262e1a016c5ad10b60b3438e402989023932012c537094a32aa009c07714960e8c50040038006004c00b8009005205c46128025002500a60098001004b0a74325864f06f6191a00dc5370049004e00980070026044c6b8801300060a7401682a5003600a461f84290c06028407a8b931ada11d402b85de805315ac4508101005100b603984291161006e109801a804b057428684f6803703fc04340138006004c000803505460a9426280f90f49004e00187e909960a8c22089970079000e0018007000600041518032800b19ac72387c901e5000e0028003045a01440028003045a02346d88025011e016c10c81131b3e10a461f8c7f0c0a010c1e38012800700140228113000601546cf401398da00dc0424003804a000c7138e4d005a006c001800517fa004a001c003007e0554024808d172d012615283c8807f0014012808f060607645fe804d079e014a01bc29b01b1001601b853106a21dd401280490a06100c02f8185000a16ac1d4801b02d206cc10c84d700ba17c200dc185075a006c113803f05b9017e0248503080602ac5ec860500bb2c4422040378eea009402480a9006e14bc0c280050b56140c1d483b1170d00161a88775046200140fc81b310e2010c0aa8dde80a3014402f402f8a62091c1308165179e0a0c27781a717ba09fa012c025179e0164030402580ba00bc3ba8c351a0a0b9409582d11b3e14546d8808d081a30fc247860d093e174c60683a100c60092030c02f09090176017848680670a940194055811a30fc30285470bb236c428a840d0a6e01545eb82590899016e152845480b3091c29784ef06ae358405d8c3080ab36c401281f5089613d41e5825b0899)) (q (ReplayFast.packedGroup 4 0x2400d83ab126a38f4470402380720002006c0390019007e1668d3c801f003c00180228023000c008401d8ac206ac0ef4005800a0002006c003047900264058009124d000600b80010019004e00b800d800e007a000c0011172004c00b8c3d025608e400080350cb622bc1e28481006e00b4202832b144e371c667400b800600344918003053a002c000883a801b000c0068023001f003c01c400d8056007c0c68003108a00342a08027005a00a4493850d0ce219bc00b83030a6e0074405808f045a24c4252803f01450076001802b108a249c013802d0872003429b800905960072015c003124e009c0168439002e003429b80010f2a00ac498808f1016002400e82cf0031009e00b80070006249c00680270066007c0888016804f000c493802f12622114286800d0256009c47082bf000600c429b8dc3121d00c62028020804f04ac0018927005e24c4422801f0a1a19cc00b800d0a8214dc00c8bb30242031c1668cf30ab614fc2f585cf0afa00c4083810b123a03ec0338033045a158449784c91b7e06040de82bb004e07aa019c00300322114063801b047900be0018845124e005c0068537011e08f40248918801b000c0068017007200cc047823d002a007c11c8e3d11c218244978927108a0b2c01740338006003400b8039124e) (q (ReplayFast.packedGroup 2 0xe011829d0006004c0058009005a005c2408025001a14440028405075200f400a85370032144400f400d8042008a004c45100460a74001892708720064011829d0026005c00584830472000c06380091a0a30d408e812117660fec09d817902c202b40f7806b182a0adc00e8c028013000c4938017001a) (ReplayFast.packedGroup 0 0x1e000400380108003000c14282930001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17184 : (runProg 6 (evenMask 217) (s17184,get4 s17184 0) p17184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h52 h54 h64 h76 h94 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u108 := (R (R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112) u124 124)
  have good : Claims4 f s17184 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1146 7),(R (R Z5705 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u12 Z2258 12),Z3854⟩,⟨⟨(R u71 Z324 71),(R Z5360 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1392 u92 92),(R Z6395 u52 52),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2699,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u109 Z644 109),(R (R Z5448 u100 100) u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1605,(R Z6913 u108 108),Z1605,Z1605⟩,(R u121 Z2957 121),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨Z940,Z5583,Z940,Z940⟩,⟨(R u7 Z1984 7),(R (R Z7828 u52 52) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3498,Z5083⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5245 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1204,(R (R Z5770 u106 106) u112 112),Z1204,Z1204⟩,(R u109 Z2439 109),Z3880⟩,⟨⟨(R u71 Z363 71),(R Z5381 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1412 28),Z6725,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2826,(R Z4654 u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5490 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R Z7168 u52 52) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3031 57),(R (R Z4979 u78 78) u100 100)⟩,⟨⟨Z999,(R Z5618 u112 112),Z999,Z999⟩,Z2030,Z3569,(R Z5115 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5809 u124 124),Z1235,Z1235⟩,(R u121 Z2548 121),Z4259⟩,⟨⟨(R u65 Z428 65),(R Z5410 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1509 62),Z6857,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2868,(R (R Z4911 u78 78) u106 106)⟩,⟨⟨(R u1 Z814 1),Z5517,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z7508 u108 108),Z1805,Z1805⟩,Z3211,(R (R (R Z5000 u78 78) u100 100) u124 124)⟩,⟨⟨Z1044,(R (R (R Z5657 u100 100) u102 102) u114 114),Z1044,Z1044⟩,(R u121 Z2125 121),Z3689,(R (R Z5138 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5341 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6029,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2644,Z4316⟩,⟨⟨(R Z543 u76 76),(R Z5429 u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1583,Z6888,Z1583,Z1583⟩,(R (R Z2928 u118 118) u128 128),(R Z4937 u78 78)⟩,⟨⟨Z891,(R Z5541 u102 102),Z891,Z891⟩,⟨Z1871,(R (R Z7683 u52 52) u108 108),Z1871,Z1871⟩,Z3351,Z5057⟩,⟨⟨Z1088,(R Z5675 u100 100),Z1088,Z1088⟩,(R Z2239 u108 108),Z3783,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5219,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5715 u102 102) u106 106) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u12 Z2262 12),Z3861⟩,⟨⟨(R u71 Z329 71),(R (R Z5366 u102 102) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1399 28),(R Z6615 u108 108),(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2719,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R Z676 u46 46),(R (R Z5454 u102 102) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1623 28),(R Z6978 u108 108),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4962 u78 78)⟩,⟨⟨Z966,(R (R Z5588 u100 100) u106 106),Z966,Z966⟩,⟨(R u7 Z1993 7),(R Z7845 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3505,Z5087⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5275 u106 106) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1213,(R (R (R Z5777 u106 106) u114 114) u124 124),Z1213,Z1213⟩,Z2446,(R Z4056 u78 78)⟩,⟨⟨(R u71 Z367 71),(R Z5398 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z6733,Z1461,Z1461⟩,Z2848,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5498 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z7234 u108 108),Z1723,Z1723⟩,(R u121 Z3056 121),(R (R Z4984 u78 78) u112 112)⟩,⟨⟨Z1008,(R (R Z5636 u112 112) u124 124),Z1008,Z1008⟩,Z2047,Z3596,(R Z5121 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5328 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1268 121),(R (R Z5848 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2581 u52 52) u54 54),(R Z4273 u106 106)⟩,⟨⟨(R u12 Z453 12),Z5414,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u62 Z1516 62),Z6864,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2875,(R Z4921 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5523 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z7541,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z3255,(R (R (R Z5014 u78 78) u106 106) u112 112)⟩,⟨⟨Z1058,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1058,Z1058⟩,(R Z2157 u46 46),Z3710,(R (R Z5151 u106 106) u114 114)⟩⟩,⟨⟨⟨Z267,Z5347,Z267,Z267⟩,⟨Z1341,(R Z6087 u108 108),Z1341,Z1341⟩,Z2649,(R Z4342 u112 112)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5434,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1589,Z6893,Z1589,Z1589⟩,(R u57 Z2938 57),(R (R Z4941 u78 78) u102 102)⟩,⟨⟨Z902,(R Z5550 u106 106),Z902,Z902⟩,⟨(R Z1897 u45 45),(R (R Z7728 u52 52) u108 108),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3373,(R Z5066 u112 112)⟩,⟨⟨Z1103,(R (R Z5688 u100 100) u112 112),Z1103,Z1103⟩,Z2244,Z3801,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5225 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),(R (R Z5745 u102 102) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u109 Z2336 109),Z3868⟩,⟨⟨(R u71 Z333 71),(R (R Z5371 u102 102) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1403 28),(R Z6675 u108 108),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2757,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u7 Z719 7),(R (R Z5466 u106 106) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7011,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4968 u78 78) u102 102)⟩,⟨⟨(R u28 Z972 28),(R Z5594 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u71 Z2012 71),Z3531,(R Z5095 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5302 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1221,(R Z5782 u106 106),Z1221,Z1221⟩,Z2463,(R Z4143 u100 100)⟩,⟨⟨(R u1 Z392 1),(R Z5402 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z6789 u108 108),Z1485,Z1485⟩,Z2854,(R Z4732 u124 124)⟩,⟨⟨(R u12 Z770 12),(R Z5506 u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),Z7267,(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1759 u100 100) u102 102) u106 106) u114 114)⟩,(R u121 Z3060 121),(R Z4990 u78 78)⟩,⟨⟨(R Z1017 u92 92),(R Z5645 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3644,(R (R Z5128 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5333 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u121 Z1276 121),(R Z5854 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,(R Z4292 u114 114)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z5419 u100 100),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1553,(R Z6874 u108 108),Z1553,Z1553⟩,Z2888,(R (R Z4925 u78 78) u100 100)⟩,⟨⟨(R u65 Z854 65),(R Z5528 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z7607,Z1822,Z1822⟩,(R (R Z3260 u125 125) u128 128),(R (R Z5022 u78 78) u112 112)⟩,⟨⟨Z1072,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1072,Z1072⟩,Z2198,Z3760,(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),Z5351,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1358,(R Z6217 u108 108),Z1358,Z1358⟩,Z2658,(R Z4363 u124 124)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5439,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1595,(R Z6897 u108 108),Z1595,Z1595⟩,(R u57 Z2942 57),(R (R Z4946 u78 78) u114 114)⟩,⟨⟨(R Z913 u114 114),(R Z5572 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1925,Z7798,Z1925,Z1925⟩,Z3427,Z5073⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z5692 u100 100) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u12 Z2249 12),Z3827,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5236 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,(R (R Z5755 u106 106) u114 114),Z1182,Z1182⟩,Z2407,Z3876⟩,⟨⟨(R u7 Z342 7),(R Z5377 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z6695 u52 52) u108 108),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R (R Z2769 u118 118) u125 125),(R Z4554 u106 106)⟩,⟨⟨(R u71 Z733 71),(R (R Z5471 u106 106) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z7078 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3021 57),(R Z4975 u78 78)⟩,⟨⟨(R u28 Z978 28),(R (R Z5611 u106 106) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u71 Z2019 71),Z3550,Z5102⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5316 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1226,(R (R Z5788 u106 106) u124 124),Z1226,Z1226⟩,(R u57 Z2509 57),Z4192⟩,⟨⟨(R u65 Z421 65),(R (R Z5406 u114 114) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6825 u108 108),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2860,(R Z4907 u78 78)⟩,⟨⟨(R u12 Z777 12),(R Z5510 u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1773,(R Z7440 u108 108),Z1773,Z1773⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨(R Z1021 u92 92),(R Z5652 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2083,Z3670,(R Z5133 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5337,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1299 28),(R Z5859 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2635 u52 52),Z4300⟩,⟨⟨Z519,(R Z5424 u112 112),Z519,Z519⟩,⟨Z1566,Z6884,Z1566,Z1566⟩,Z2911,(R Z4933 u78 78)⟩,⟨⟨Z877,(R (R Z5532 u102 102) u106 106),Z877,Z877⟩,⟨Z1829,(R Z7639 u108 108),Z1829,Z1829⟩,Z3326,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨⟨Z1076,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1076,Z1076⟩,Z2233,Z3776,(R (R Z5181 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5356 u100 100) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1388 u92 92),Z6323,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2662,(R Z4416 u124 124)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5443 u100 100) u102 102),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1601,Z6902,Z1601,Z1601⟩,(R u57 Z2947 57),(R (R Z4950 u78 78) u124 124)⟩,⟨⟨Z917,(R Z5576 u114 114),Z917,Z917⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7810 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3452,(R Z5077 u102 102)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2254,Z3831,Z5204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5209,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1148 7),(R (R Z5707 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2259,Z3858⟩,⟨⟨(R u71 Z325 71),(R (R Z5361 u100 100) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R Z6435 u108 108),Z1393,Z1393⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R Z646 u78 78),(R Z5449 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1606,(R Z6942 u108 108),Z1606,Z1606⟩,(R u121 Z2961 121),(R (R Z4955 u78 78) u102 102)⟩,⟨⟨Z950,(R Z5584 u124 124),Z950,Z950⟩,⟨(R u7 Z1986 7),(R Z7833 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3500,Z5084⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5248 u100 100) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1205,(R (R Z5771 u106 106) u112 112),Z1205,Z1205⟩,(R u109 Z2441 109),Z3881⟩,⟨⟨(R u71 Z364 71),(R Z5383 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6726,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2827,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5492 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z7198 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3033 57),(R (R Z4980 u78 78) u102 102)⟩,⟨⟨Z1000,Z5620,Z1000,Z1000⟩,Z2041,Z3570,(R Z5116 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5324,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5812 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2550 121),Z4264⟩,⟨⟨(R u65 Z430 65),Z5411,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1510 62),Z6858,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2872,(R (R Z4914 u78 78) u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5519 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u100 100),(R Z7510 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3232 u64 64),(R (R Z5001 u78 78) u100 100)⟩,⟨⟨Z1046,(R (R Z5658 u100 100) u102 102),Z1046,Z1046⟩,(R u121 (R u109 Z2126 109) 121),Z3696,(R (R Z5141 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5342 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6031,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2645,(R Z4322 u100 100)⟩,⟨⟨(R Z544 u76 76),(R Z5431 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1585,Z6889,Z1585,Z1585⟩,(R Z2929 u128 128),(R Z4938 u78 78)⟩,⟨⟨Z892,(R (R Z5544 u106 106) u112 112),Z892,Z892⟩,⟨(R Z1893 u45 45),(R Z7701 u108 108),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3353,Z5058⟩,⟨⟨(R Z1098 u54 54),(R Z5676 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R Z2240 u108 108),Z3784,(R Z5192 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5220 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R (R Z5723 u102 102) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u110 (R u109 Z2323 109) 110),Z3862⟩,⟨⟨(R u71 Z330 71),(R (R Z5367 u102 102) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z6623 u52 52),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,Z2735,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R Z678 u46 46),(R (R Z5457 u102 102) u112 112),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1640,(R Z6980 u52 52),Z1640,Z1640⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4964 u78 78) u124 124)⟩,⟨⟨Z969,(R Z5589 u100 100),Z969,Z969⟩,⟨(R u7 Z1996 7),(R (R Z7851 u52 52) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517,Z5089⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5292 u112 112) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1217,(R (R Z5778 u106 106) u114 114),Z1217,Z1217⟩,(R Z2452 u112 112),(R Z4057 u78 78)⟩,⟨⟨(R u71 Z368 71),(R Z5399 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1469,(R Z6744 u108 108),Z1469,Z1469⟩,Z2849,(R Z4704 u124 124)⟩,⟨⟨Z758,(R Z5501 u124 124),Z758,Z758⟩,⟨Z1724,(R Z7244 u108 108),Z1724,Z1724⟩,(R u121 Z3057 121),(R (R Z4985 u78 78) u114 114)⟩,⟨⟨Z1009,(R Z5638 u114 114),Z1009,Z1009⟩,Z2052,Z3613,(R Z5125 u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5329 u102 102),Z164,Z164⟩,⟨(R u121 Z1270 121),(R (R Z5850 u112 112) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2582 u52 52) u54 54),(R Z4276 u106 106)⟩,⟨⟨(R u12 Z456 12),Z5416,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u62 Z1518 62),(R Z6865 u108 108),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2876,(R Z4922 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5525 u100 100) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z7562 u52 52) u108 108),Z1817,Z1817⟩,Z3257,(R (R Z5016 u78 78) u106 106)⟩,⟨⟨Z1064,(R (R Z5662 u100 100) u102 102),Z1064,Z1064⟩,(R Z2159 u46 46),Z3713,(R (R Z5155 u106 106) u124 124)⟩⟩,⟨⟨⟨Z270,Z5348,Z270,Z270⟩,⟨(R u28 Z1346 28),(R Z6095 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2651,(R Z4344 u112 112)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z5436 u112 112),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1591,Z6894,Z1591,Z1591⟩,(R u57 Z2939 57),(R (R Z4942 u78 78) u106 106)⟩,⟨⟨Z904,(R (R Z5566 u112 112) u114 114),Z904,Z904⟩,⟨(R u109 Z1911 109),(R Z7772 u108 108),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z3382,(R Z5067 u114 114)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5689 u100 100) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2245,Z3806,(R Z5196 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5229 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),(R (R Z5748 u102 102) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R u109 Z2347 109) u125 125),Z3873⟩,⟨⟨Z334,(R Z5372 u102 102),Z334,Z334⟩,⟨(R u28 (R u12 Z1404 12) 28),Z6679,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2761,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5467 u106 106) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7012 u108 108),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3018,(R (R Z4969 u78 78) u106 106)⟩,⟨⟨Z973,(R (R Z5596 u100 100) u124 124),Z973,Z973⟩,(R u71 Z2013 71),Z3534,(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5313,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5784 u106 106) u124 124),Z1223,Z1223⟩,(R (R Z2475 u46 46) u64 64),(R Z4148 u102 102)⟩,⟨⟨(R u1 Z398 1),(R Z5403 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z6810,Z1487,Z1487⟩,Z2855,(R Z4904 u78 78)⟩,⟨⟨(R u12 Z771 12),Z5507,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7278,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u28 Z3081 28),(R (R (R Z4991 u78 78) u100 100) u102 102)⟩,⟨⟨(R Z1018 u92 92),Z5646,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3645,(R Z5129 u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5334 u114 114),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u121 Z1277 121),(R (R Z5855 u114 114) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2630,Z4297⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5420 u102 102),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1554,(R Z6876 u52 52),Z1554,Z1554⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4926 u78 78) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5529 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z7608 u108 108),Z1823,Z1823⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5027 u78 78) u124 124)⟩,⟨⟨Z1073,(R (R Z5667 u100 100) u106 106),Z1073,Z1073⟩,Z2202,Z3762,(R Z5174 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5352 u100 100) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1378,(R Z6219 u108 108),Z1378,Z1378⟩,Z2659,(R Z4364 u124 124)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5440,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1597,Z6898,Z1597,Z1597⟩,(R u57 Z2943 57),(R Z4947 u78 78)⟩,⟨⟨(R Z914 u114 114),(R Z5573 u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1928,(R Z7799 u108 108),Z1928,Z1928⟩,Z3443,Z5074⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z5693 u100 100) u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2250,Z3828,(R Z5201 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5237 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1195,(R Z5756 u106 106),Z1195,Z1195⟩,Z2408,Z3877⟩,⟨⟨(R u7 Z344 7),(R Z5378 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1409 28),(R Z6699 u108 108),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z5472 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z7114 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3022 57),(R Z4976 u78 78)⟩,⟨⟨(R u28 Z981 28),(R Z5612 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2021 71),Z3563,(R Z5103 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5320 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,(R (R Z5800 u112 112) u124 124),Z1228,Z1228⟩,(R u57 Z2512 57),Z4196⟩,⟨⟨(R u65 Z422 65),(R Z5407 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6835 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2862,(R Z4908 u78 78)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R Z5511 u106 106),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1787,(R Z7457 u108 108),Z1787,Z1787⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨(R Z1022 u92 92),(R (R (R Z5653 u100 100) u102 102) u106 106),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u57 Z2086 57),Z3672,(R Z5134 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5338 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1300 28),(R (R Z5862 u114 114) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2640,(R Z4308 u124 124)⟩,⟨⟨Z535,(R Z5425 u114 114),Z535,Z535⟩,⟨Z1580,Z6885,Z1580,Z1580⟩,Z2914,(R Z4934 u78 78)⟩,⟨⟨Z879,(R (R Z5536 u102 102) u114 114),Z879,Z879⟩,⟨Z1831,(R Z7641 u52 52),Z1831,Z1831⟩,Z3331,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨Z1077,(R (R Z5671 u100 100) u106 106),Z1077,Z1077⟩,(R Z2236 u108 108),Z3778,(R Z5182 u114 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5357 u100 100) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1389 u92 92),(R Z6335 u108 108),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2663,(R Z4442 u112 112)⟩,⟨⟨Z599,(R (R Z5444 u100 100) u106 106),Z599,Z599⟩,⟨Z1602,Z6909,Z1602,Z1602⟩,(R u57 Z2948 57),(R Z4951 u78 78)⟩,⟨⟨Z926,Z5577,Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7813 u52 52) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3456,(R Z5078 u106 106)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5697 u100 100) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2255 12),Z3833,Z5205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5210 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),(R (R (R Z5710 u102 102) u106 106) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u12 Z2260 12),Z3859⟩,⟨⟨(R u71 Z326 71),(R Z5362 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z6527 u52 52),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z663,(R (R Z5452 u100 100) u124 124),Z663,Z663⟩,⟨(R u28 Z1611 28),(R Z6955 u108 108),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2962 121),(R (R Z4959 u78 78) u112 112)⟩,⟨⟨Z952,(R Z5586 u124 124),Z952,Z952⟩,⟨(R u7 Z1987 7),(R (R Z7838 u52 52) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3501,Z5085⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5252 u100 100) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1207,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1207,Z1207⟩,(R u109 Z2443 109),Z3882⟩,⟨⟨(R u71 Z365 71),Z5386,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z6727 u108 108),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2830,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5496 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z7200 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3034 57),(R (R Z4981 u78 78) u106 106)⟩,⟨⟨Z1003,(R Z5623 u124 124),Z1003,Z1003⟩,Z2042,Z3589,(R Z5117 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5325 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2551 121),(R Z4271 u102 102)⟩,⟨⟨Z440,Z5412,Z440,Z440⟩,⟨(R u62 Z1513 62),(R Z6859 u108 108),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2873,(R (R Z4915 u78 78) u114 114)⟩,⟨⟨(R u1 Z823 1),(R (R Z5521 u100 100) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),(R Z7518 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3233 u64 64),(R (R (R Z5010 u78 78) u102 102) u124 124)⟩,⟨⟨Z1049,(R (R Z5659 u100 100) u102 102),Z1049,Z1049⟩,(R u121 (R u109 Z2128 109) 121),Z3707,(R (R Z5142 u102 102) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5345 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6041,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2646,(R Z4324 u100 100)⟩,⟨⟨Z545,(R Z5432 u102 102),Z545,Z545⟩,⟨Z1586,Z6890,Z1586,Z1586⟩,(R (R Z2930 u118 118) u128 128),(R Z4939 u78 78)⟩,⟨⟨Z895,(R Z5547 u106 106),Z895,Z895⟩,⟨Z1894,Z7707,Z1894,Z1894⟩,Z3357,Z5060⟩,⟨⟨(R Z1101 u54 54),(R (R Z5678 u100 100) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2241,Z3787,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5222,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u110 (R u109 Z2325 109) 110),Z3863⟩,⟨⟨(R u71 Z331 71),(R Z5368 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1401 28),(R Z6639 u108 108),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2740 u54 54),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u7 Z714 7),(R (R Z5458 u102 102) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6988 u108 108),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4965 u78 78)⟩,⟨⟨Z970,(R (R Z5591 u100 100) u112 112),Z970,Z970⟩,(R u7 Z1997 7),Z3519,(R Z5090 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5298 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1219,(R Z5779 u106 106),Z1219,Z1219⟩,Z2459,(R Z4060 u78 78)⟩,⟨⟨(R u71 Z369 71),(R Z5400 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1470,Z6749,Z1470,Z1470⟩,Z2852,(R Z4716 u124 124)⟩,⟨⟨Z762,Z5503,Z762,Z762⟩,⟨Z1726,(R Z7261 u108 108),Z1726,Z1726⟩,(R u121 Z3058 121),(R Z4987 u78 78)⟩,⟨⟨Z1012,(R (R Z5641 u114 114) u124 124),Z1012,Z1012⟩,Z2053,Z3620,Z5126⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5330 u106 106),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5852 u112 112) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2585 u54 54),(R Z4286 u112 112)⟩,⟨⟨Z459,(R Z5417 u124 124),Z459,Z459⟩,⟨(R u62 Z1519 62),(R Z6867 u52 52),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2877,(R Z4923 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5526 u100 100) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z7584 u108 108),Z1819,Z1819⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z5019 u78 78) u106 106) u124 124)⟩,⟨⟨Z1067,(R (R Z5663 u100 100) u106 106),Z1067,Z1067⟩,(R Z2162 u46 46),Z3756,(R Z5163 u124 124)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5349,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1347 28),(R Z6155 u108 108),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2655,(R Z4348 u114 114)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5437 u114 114),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1592,Z6895,Z1592,Z1592⟩,(R u57 Z2940 57),(R Z4943 u78 78)⟩,⟨⟨Z907,(R Z5568 u112 112),Z907,Z907⟩,⟨(R u109 Z1914 109),(R Z7787 u108 108),(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z3385,(R Z5071 u124 124)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z5690 u100 100) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u12 Z2246 12),Z3818,(R Z5197 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5231,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1174 71),(R (R Z5750 u102 102) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2401,Z3874⟩,⟨⟨(R u7 Z338 7),(R (R Z5375 u106 106) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z6683 u52 52),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,(R (R Z2766 u118 118) u125 125),(R Z4512 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5469 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7038,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u57 Z3019 57),(R (R Z4972 u78 78) u112 112)⟩,⟨⟨(R u28 Z975 28),(R (R Z5606 u102 102) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u71 Z2016 71),Z3545,(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1224,(R Z5785 u106 106),Z1224,Z1224⟩,(R (R Z2477 u46 46) u64 64),(R Z4168 u114 114)⟩,⟨⟨(R u65 Z415 65),(R Z5404 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6813,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2856,(R Z4905 u78 78)⟩,⟨⟨Z774,(R Z5508 u124 124),Z774,Z774⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R Z7288 u52 52) u108 108),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R (R Z3092 u52 52) u64 64),(R (R (R Z4992 u78 78) u100 100) u106 106)⟩,⟨⟨Z1019,(R Z5648 u124 124),Z1019,Z1019⟩,(R (R Z2081 u100 100) u112 112),Z3649,(R (R Z5131 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5335,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u121 Z1280 121),(R Z5856 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2632,Z4298⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5421 u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1557,(R Z6878 u108 108),Z1557,Z1557⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z864,(R (R Z5530 u100 100) u124 124),Z864,Z864⟩,⟨Z1825,(R Z7623 u108 108),Z1825,Z1825⟩,(R Z3263 u125 125),(R (R Z5038 u78 78) u112 112)⟩,⟨⟨Z1074,(R (R Z5668 u100 100) u106 106),Z1074,Z1074⟩,Z2207,Z3763,(R (R Z5176 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5353 u100 100) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,(R Z6279 u108 108),Z1384,Z1384⟩,Z2660,(R Z4376 u100 100)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5441 u124 124),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1598,(R Z6899 u52 52),Z1598,Z1598⟩,(R u57 Z2945 57),(R Z4948 u78 78)⟩,⟨⟨(R Z915 u114 114),(R Z5574 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,(R Z7801 u52 52),Z1931,Z1931⟩,Z3449,Z5075⟩,⟨⟨(R u7 Z1132 7),(R (R Z5694 u100 100) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2252 12),Z3829,(R Z5202 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5241 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,(R Z5757 u106 106),Z1197,Z1197⟩,Z2409,Z3878⟩,⟨⟨(R u71 Z361 71),(R Z5379 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z6713,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R Z2771 u125 125),(R Z4594 u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z5479 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),(R Z7124 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3029 57),(R (R Z4977 u78 78) u124 124)⟩,⟨⟨(R u28 Z987 28),(R (R Z5615 u106 106) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2022 71),Z3566,Z5111⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5321 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1229,(R Z5802 u114 114),Z1229,Z1229⟩,(R u121 Z2544 121),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z424 65),Z5408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1504 62),(R Z6852 u108 108),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2863,(R (R Z4909 u78 78) u100 100)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z5514 u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1788,(R Z7464 u108 108),Z1788,Z1788⟩,(R u62 Z3183 62),(R (R Z4997 u78 78) u100 100)⟩,⟨⟨Z1023,(R (R Z5654 u100 100) u102 102),Z1023,Z1023⟩,(R u121 (R u109 Z2121 109) 121),Z3675,(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5339,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1313,(R Z5869 u124 124),Z1313,Z1313⟩,Z2642,Z4309⟩,⟨⟨(R Z540 u76 76),Z5427,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1581,Z6886,Z1581,Z1581⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4935 u78 78) u124 124)⟩,⟨⟨Z882,(R Z5538 u102 102),Z882,Z882⟩,⟨Z1833,Z7662,Z1833,Z1833⟩,Z3335,(R Z5053 u78 78)⟩,⟨⟨Z1079,(R (R Z5673 u100 100) u112 112),Z1079,Z1079⟩,(R Z2237 u108 108),Z3780,Z5186⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5358 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1390 u92 92),(R Z6343 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2664,(R Z4448 u114 114)⟩,⟨⟨(R Z625 u45 45),(R Z5445 u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1603,Z6911,Z1603,Z1603⟩,(R u121 Z2955 121),(R Z4952 u78 78)⟩,⟨⟨Z935,Z5581,Z935,Z935⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7823 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3458,(R Z5081 u112 112)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2256,Z3835,(R Z5206 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5212 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),(R (R Z5713 u102 102) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u12 Z2261 12),Z3860⟩,⟨⟨(R u71 Z327 71),(R (R Z5363 u102 102) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1398 28),(R Z6587 u108 108),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4478 u100 100)⟩,⟨⟨(R Z675 u46 46),(R Z5453 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1612 28),(R Z6957 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2963 121),(R (R Z4960 u78 78) u114 114)⟩,⟨⟨Z964,(R (R Z5587 u100 100) u102 102),Z964,Z964⟩,⟨(R u7 Z1990 7),(R (R Z7844 u52 52) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3503,(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5256 u100 100) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1212,(R (R Z5773 u106 106) u112 112),Z1212,Z1212⟩,Z2444,Z3883⟩,⟨⟨(R u71 Z366 71),(R (R Z5397 u112 112) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1449,Z6731,Z1449,Z1449⟩,Z2833,(R Z4670 u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z5497 u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z7223 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3055 121),(R Z4982 u78 78)⟩,⟨⟨Z1006,(R Z5634 u112 112),Z1006,Z1006⟩,Z2044,Z3591,(R Z5120 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5326,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5846 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2556 u114 114),(R Z4272 u102 102)⟩,⟨⟨(R u12 Z452 12),(R Z5413 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u62 Z1515 62),(R Z6861 u52 52),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2874,(R (R Z4919 u78 78) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5522 u100 100) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),(R Z7520 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3234 u64 64),(R (R Z5012 u78 78) u106 106)⟩,⟨⟨Z1053,(R (R Z5660 u100 100) u102 102),Z1053,Z1053⟩,Z2145,Z3708,(R Z5147 u102 102)⟩⟩,⟨⟨⟨Z247,(R Z5346 u114 114),Z247,Z247⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6043,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2647,(R Z4332 u106 106)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z5433 u106 106),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1588,Z6892,Z1588,Z1588⟩,(R u57 Z2933 57),(R (R Z4940 u78 78) u100 100)⟩,⟨⟨Z901,(R Z5548 u106 106),Z901,Z901⟩,⟨(R Z1896 u45 45),(R Z7723 u108 108),(R Z1896 u45 45),(R Z1896 u45 45)⟩,Z3359,(R Z5061 u100 100)⟩,⟨⟨(R Z1102 u54 54),(R (R (R Z5687 u100 100) u112 112) u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2243,Z3789,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5224 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5741 u102 102) u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u110 (R u109 Z2330 109) 110),Z3866⟩,⟨⟨(R u71 Z332 71),(R Z5370 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z6659 u108 108),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R Z2741 u54 54),(R Z4500 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5462 u102 102) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z6990 u52 52),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4966 u78 78)⟩,⟨⟨Z971,(R (R Z5592 u100 100) u114 114),Z971,Z971⟩,(R u71 Z2010 71),Z3521,(R Z5091 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5301 u114 114) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1220,(R (R Z5781 u106 106) u124 124),Z1220,Z1220⟩,Z2461,(R Z4141 u100 100)⟩,⟨⟨(R u71 Z370 71),(R (R Z5401 u112 112) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1484,(R Z6760 u108 108),Z1484,Z1484⟩,Z2853,(R Z4724 u124 124)⟩,⟨⟨(R u12 Z765 12),(R Z5504 u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1729,Z7266,Z1729,Z1729⟩,(R u121 Z3059 121),(R (R Z4989 u78 78) u124 124)⟩,⟨⟨Z1015,(R Z5642 u114 114),Z1015,Z1015⟩,Z2055,Z3642,(R (R Z5127 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5331,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u121 Z1274 121),(R Z5853 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2586 u52 52) u54 54),(R Z4288 u112 112)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5418,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R u62 Z1520 62),Z6869,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2878,(R Z4924 u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z5527 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z7601 u108 108),Z1820,Z1820⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5020 u78 78) u106 106)⟩,⟨⟨Z1070,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1070,Z1070⟩,Z2189,Z3759,(R (R Z5172 u112 112) u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z5350 u124 124),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u28 Z1349 28),Z6175,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2656,(R Z4361 u124 124)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5438,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1594,Z6896,Z1594,Z1594⟩,(R u57 Z2941 57),(R (R Z4945 u78 78) u112 112)⟩,⟨⟨(R Z912 u114 114),(R Z5569 u112 112),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1920 u102 102),(R (R Z7792 u52 52) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3388,Z5072⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2248,Z3823,(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5235 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),(R (R Z5754 u106 106) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2406,Z3875⟩,⟨⟨(R u7 Z340 7),(R (R Z5376 u106 106) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1407 28),(R Z6691 u108 108),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z5470 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7049 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3020 57),(R (R Z4973 u78 78) u114 114)⟩,⟨⟨Z976,(R (R Z5610 u106 106) u112 112),Z976,Z976⟩,(R u71 Z2018 71),Z3547,Z5101⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5315 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1225,(R (R Z5786 u106 106) u124 124),Z1225,Z1225⟩,(R (R Z2480 u46 46) u64 64),(R Z4184 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z5405 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6814 u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2859,(R Z4906 u78 78)⟩,⟨⟨(R u12 Z776 12),(R Z5509 u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R Z7393 u52 52) u108 108),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114),(R (R (R (R Z1764 u100 100) u102 102) u106 106) u114 114)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4993 u78 78) u100 100)⟩,⟨⟨(R Z1020 u92 92),(R Z5650 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3663,(R (R Z5132 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5336,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,(R (R Z5858 u114 114) u124 124),Z1288,Z1288⟩,(R Z2634 u52 52),Z4299⟩,⟨⟨(R u12 Z503 12),Z5422,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1560,(R (R Z6879 u52 52) u108 108),Z1560,Z1560⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4931 u78 78) u114 114)⟩,⟨⟨Z875,(R Z5531 u100 100),Z875,Z875⟩,⟨Z1827,(R (R Z7628 u52 52) u108 108),Z1827,Z1827⟩,Z3318,(R (R (R Z5040 u78 78) u112 112) u124 124)⟩,⟨⟨Z1075,(R (R Z5669 u100 100) u106 106),Z1075,Z1075⟩,Z2230,Z3775,(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5354 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,Z6299,Z1385,Z1385⟩,Z2661,(R Z4394 u112 112)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5442,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1600,Z6900,Z1600,Z1600⟩,(R u57 Z2946 57),(R Z4949 u78 78)⟩,⟨⟨(R Z916 u114 114),(R (R Z5575 u114 114) u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1937,(R Z7808 u108 108),Z1937,Z1937⟩,Z3451,(R Z5076 u100 100)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5695 u100 100) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2253,Z3830,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5243,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,(R (R Z5759 u106 106) u124 124),Z1203,Z1203⟩,Z2411,Z3879⟩,⟨⟨(R u71 Z362 71),(R (R Z5380 u106 106) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6723,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2825,(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z5488 u112 112) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z7148 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3030 57),(R Z4978 u78 78)⟩,⟨⟨Z997,(R Z5616 u106 106),Z997,Z997⟩,(R u71 Z2023 71),Z3568,Z5114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1232,(R (R Z5805 u114 114) u124 124),Z1232,Z1232⟩,(R u121 Z2547 121),Z4257⟩,⟨⟨(R u65 Z427 65),Z5409,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1507 62),Z6856,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2865,(R (R Z4910 u78 78) u102 102)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5515 u114 114),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1791,(R (R Z7484 u52 52) u108 108),Z1791,Z1791⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z4998 u78 78) u100 100)⟩,⟨⟨Z1032,(R (R (R Z5656 u100 100) u102 102) u112 112),Z1032,Z1032⟩,(R u121 Z2123 121),Z3677,(R Z5137 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5340 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1322,Z5870,Z1322,Z1322⟩,Z2643,Z4311⟩,⟨⟨(R Z541 u76 76),Z5428,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1582,Z6887,Z1582,Z1582⟩,(R (R Z2926 u118 118) u128 128),(R Z4936 u78 78)⟩,⟨⟨Z885,(R Z5539 u102 102),Z885,Z885⟩,⟨Z1836,(R Z7678 u108 108),Z1836,Z1836⟩,Z3341,(R (R Z5054 u78 78) u124 124)⟩,⟨⟨Z1082,(R (R Z5674 u100 100) u114 114),Z1082,Z1082⟩,(R Z2238 u108 108),Z3782,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5359 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1391 u92 92),Z6347,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2665,(R Z4464 u124 124)⟩,⟨⟨(R u109 Z641 109),(R (R Z5447 u100 100) u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1604,Z6912,Z1604,Z1604⟩,(R u121 Z2956 121),(R Z4953 u78 78)⟩,⟨⟨Z938,(R Z5582 u124 124),Z938,Z938⟩,⟨(R u7 Z1981 7),(R Z7825 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3488,(R Z5082 u114 114)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u12 Z2257 12),Z3840,Z5207⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17184 ok17184)
