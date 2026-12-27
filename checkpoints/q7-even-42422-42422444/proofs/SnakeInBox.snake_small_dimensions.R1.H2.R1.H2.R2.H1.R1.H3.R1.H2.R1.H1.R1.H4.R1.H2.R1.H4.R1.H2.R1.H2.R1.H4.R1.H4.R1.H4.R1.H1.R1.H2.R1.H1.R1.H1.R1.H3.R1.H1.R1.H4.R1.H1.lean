import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s14513 : Store4 := (node (node (node (node (node (lf 155653) (lf 12550856883) (lf 15101321425) (lf 136351656640566)) (node (lf 14026940553) (lf 4362592311) (lf 1728691) (lf 123159530176596)) (node (lf 119307280507029) (lf 5302214727) (lf 3260711) (lf 7969786150348663422988)) (node (lf 12013838499) (lf 8191327264458147414166) (lf 3506557) (lf 12013838499))) (node (node (lf 2483101701) (lf 3691307031) (lf 127558517031076) (lf 119860995244116)) (node (lf 7748434236364146507923) (lf 4765294659) (lf 16712130775) (lf 9150566962934502342742)) (node (lf 981886983952629915) (lf 15034097870) (lf 3227975) (lf 7674611236765148987428)) (node (lf 127005875298467) (lf 12691900407449987498008) (lf 1245208) (lf 127005875298467))) (node (node (lf 83572548509828) (lf 8120623157) (lf 8781695141208057757862) (lf 123157382692916)) (node (lf 99516339626117) (lf 116561454579844) (lf 25636552766) (lf 6494019600652427411464)) (node (lf 1302679) (lf 14698569923) (lf 3490139) (lf 1071978768916791344)) (node (lf 1351112876781502476) (lf 1794139) (lf 116558433779736) (lf 1351112876781502476))) (node (node (lf 1302673) (lf 105015911276715) (lf 131407076245678) (lf 9150566945342316298294)) (node (lf 100615985504407) (lf 745547) (lf 3260687) (lf 7453151215494289850380)) (node (lf 12953297041) (lf 52232775721031) (lf 3506545) (lf 12953297041)) (node (lf 16040452263) (lf 123710025195735) (lf 7822284264148849655836) (lf 16040452263)))) (node (node (node (lf 548883) (lf 12550824083) (lf 1892579) (lf 1572928)) (node (lf 1204243) (lf 106115691372703) (lf 958517) (lf 136353804124246)) (node (lf 14563877013) (lf 14027448519) (lf 3424565) (lf 1071984264059093004)) (node (lf 15235080355) (lf 9076798001593970114710) (lf 3408255) (lf 15235080355))) (node (node (lf 13221568645) (lf 100617327796375) (lf 65427854647335) (lf 123159932829786)) (node (lf 46732801155093) (lf 14161584323) (lf 16577650871) (lf 6272523563778688778248)) (node (lf 1279055281468375052) (lf 15034097808) (lf 3457357) (lf 7674638258362913259556)) (node (lf 1035927981531652258) (lf 136904298930391) (lf 123155503644696) (lf 1035927981531652258))) (node (node (lf 10201727113) (lf 4362510361) (lf 1908841) (lf 8265096207105371308084)) (node (lf 6641530511650192507012) (lf 1468229558850871362) (lf 3227907) (lf 7674755336560062316552)) (node (lf 12819095707) (lf 12544308436063486623764) (lf 3490145) (lf 1071975472529342544)) (node (lf 4228259887) (lf 1558297154224209946) (lf 8486457120597125791768) (lf 4228259887))) (node (node (lf 1695903) (lf 104466155454618) (lf 24696913968) (lf 119859653066816)) (node (lf 963857191877664914) (lf 14631395522) (lf 3227927) (lf 8559955859918876213260)) (node (lf 15101075601) (lf 52232641372183) (lf 3408249) (lf 15101075601)) (node (lf 105564995960976) (lf 8265145767599913156766) (lf 100067638165556) (lf 105564995960976)))) (node (node (node (lf 1335429) (lf 99517816152213) (lf 15504007331) (lf 126456722931776)) (node (lf 10403094675) (lf 864796144030826654) (lf 8121147479) (lf 126458870415456)) (node (lf 10404224882845128286226) (lf 14966972619) (lf 3244351) (lf 6494019608349008805910)) (node (lf 1351717) (lf 48934106603545) (lf 3539327) (lf 1351717))) (node (node (lf 11074183301) (lf 135801968320663) (lf 131407143526599) (lf 9150404814656219037748)) (node (lf 99516339626131) (lf 15235342531) (lf 8121032793) (lf 7674476113383164837896)) (node (lf 1302559) (lf 6107619411) (lf 3490133) (lf 8560262118987189125158)) (node (lf 11678343330) (lf 123709622493337) (lf 7896017195049270280216) (lf 11678343330))) (node (node (lf 9664831620) (lf 1405158271735988248) (lf 16644907238) (lf 8265123228703135580212)) (node (lf 7822230220957885309060) (lf 127008023044291) (lf 3178761) (lf 5682263784414951669772)) (node (lf 14966841503) (lf 117112149942421) (lf 3359083) (lf 14966841503)) (node (lf 11879702699) (lf 122060489244826) (lf 1277980) (lf 11879702699))) (node (node (lf 1140957193) (lf 499771) (lf 811091) (lf 9150539929242110165056)) (node (lf 1677910037) (lf 5033730061) (lf 3195163) (lf 6493929530858903093260)) (node (lf 1008911880251736208) (lf 122610110881991) (lf 3506553) (lf 1008911880251736208)) (node (lf 12886352016) (lf 1004422578034032798) (lf 117659824472116) (lf 12886352016)))) (node (node (node (lf 1597603) (lf 12148048020) (lf 15235326117) (lf 1785946)) (node (lf 12013723795) (lf 4362592305) (lf 974903) (lf 8265123246295321624660)) (node (lf 120409073885339) (lf 16040845519) (lf 3547567) (lf 7969930271034297679894)) (node (lf 1324087980348203042) (lf 66526963769429) (lf 98966247473176) (lf 1324087980348203042))) (node (node (lf 1188963496839159812) (lf 1107986125593821334) (lf 135805726941351) (lf 9150449850652492824628)) (node (lf 117108525703317) (lf 1613893) (lf 136905708339416) (lf 7969669054559328321544)) (node (lf 4228112407) (lf 14295916691) (lf 3359067) (lf 8560081977201117233194)) (node (lf 3288686605) (lf 1008925627905638552) (lf 105563317338136) (lf 3288686605))) (node (node (lf 647185) (lf 34638576050203) (lf 199018181902378) (lf 123157516910646)) (node (lf 10256777031044749778962) (lf 126458200121538) (lf 3326217) (lf 6493920523659648335884)) (node (lf 15101075615) (lf 972894631594852500) (lf 3375473) (lf 15101075615)) (node (lf 11745452199) (lf 53332690034775) (lf 98966515908636) (lf 11745452199))) (node (node (lf 1187981) (lf 499765) (lf 2023635) (lf 8265123235300205346880)) (node (lf 1677893641) (lf 1695823) (lf 3522845) (lf 7969732107153134878732)) (node (lf 2885984291) (lf 119311441649815) (lf 3391869) (lf 2885984291)) (node (lf 12282405043) (lf 193520556818512) (lf 136351522422836) (lf 12282405043))))) (node (node (node (node (lf 286725) (lf 12282388643) (lf 15101272273) (lf 105565599039546)) (node (lf 1450129) (lf 96111964126363120197550110) (lf 135255098540210) (lf 136353669906516)) (node (lf 10268893321) (lf 6375989323) (lf 3309863) (lf 8560081960708442816524)) (node (lf 15235063971) (lf 9076798002144061571222) (lf 3539325) (lf 15235063971))) (node (node (lf 4630585349) (lf 34638307581975) (lf 1892455) (lf 123159530176596)) (node (lf 1220629) (lf 5033746499) (lf 16712130743) (lf 666609718516678668)) (node (lf 981886983818403986) (lf 123159329751184) (lf 3260743) (lf 7969759141945038684196)) (node (lf 127005875364007) (lf 123709622509781) (lf 116558433779736) (lf 127005875364007))) (node (node (lf 83572548509828) (lf 4362526745) (lf 9076843046387410583718) (lf 126455917625396)) (node (lf 117108525670533) (lf 1630279) (lf 210014640521278) (lf 1071953477464621064)) (node (lf 1564831) (lf 14698569875) (lf 3318163) (lf 1071984266475012144)) (node (lf 1433647) (lf 52232909840411) (lf 117657945423896) (lf 1433647))) (node (node (lf 1433745) (lf 105015911276699) (lf 131407076245678) (lf 9150593966940080570422)) (node (lf 118209782161559) (lf 120410416439491) (lf 3293455) (lf 7674512144379207122956)) (node (lf 15101075613) (lf 52232775720983) (lf 3359091) (lf 15101075613)) (node (lf 16040583343) (lf 122610245099727) (lf 117658213859356) (lf 16040583343)))) (node (node (node (lf 548899) (lf 1482805) (lf 1859779) (lf 116561118134336)) (node (lf 1543675923) (lf 105015911309471) (lf 2023543) (lf 123159932829786)) (node (lf 14563877001) (lf 14966989007) (lf 3522869) (lf 7969669061156398088212)) (node (lf 12013887651) (lf 1777753) (lf 3441023) (lf 12013887651))) (node (node (lf 10000375941) (lf 105015642742935) (lf 128108608643239) (lf 136354072559706)) (node (lf 46732801187861) (lf 15235326147) (lf 1117028512710705334) (lf 6493884492663606050824)) (node (lf 10537361557) (lf 1728595) (lf 3490125) (lf 7969786163542802956324)) (node (lf 1400875) (lf 123709622509721) (lf 126454038577176) (lf 1400875))) (node (node (lf 1155085) (lf 8120705077) (lf 8121032807) (lf 8486457135990288580660)) (node (lf 7822122132367603810436) (lf 1468229559387742274) (lf 3252619) (lf 8560262102494514708488)) (node (lf 14966579355) (lf 12544308436063486509076) (lf 3514795) (lf 1071984268622495824)) (node (lf 3154468903) (lf 1558295504352788506) (lf 8486466127796380549144) (lf 3154468903))) (node (node (lf 1695919) (lf 104466155389082) (lf 24696717360) (lf 123158187999296)) (node (lf 963870386017198226) (lf 119860593516738) (lf 3277079) (lf 1071938084570038284)) (node (lf 864778000343957648) (lf 103367511432038939215151126) (lf 3424633) (lf 864778000343957648)) (node (lf 12886352046) (lf 1008928926708973726) (lf 105565196386356) (lf 12886352046)))) (node (node (node (lf 1597573) (lf 12148162724) (lf 1908963) (lf 136352327729216)) (node (lf 12013707411) (lf 860289795624386718) (lf 8121147447) (lf 136354475212896)) (node (lf 10404369013426501148690) (lf 16040714443) (lf 3309887) (lf 7453367393773962166294)) (node (lf 12148056227) (lf 66526963769431) (lf 85772107743256) (lf 12148056227))) (node (node (lf 13221666949) (lf 855784546461073558) (lf 131407143526567) (lf 102266661453876)) (node (lf 117108525670547) (lf 14161633475) (lf 13872496543863466164312) (lf 1071933686255026184)) (node (lf 2080595991) (lf 14430150867) (lf 3424599) (lf 7231916403891613597738)) (node (lf 12483674283) (lf 136903762026649) (lf 8264952076524132401176) (lf 12483674283))) (node (node (lf 10470162573) (lf 1405189058732671000) (lf 24294211658) (lf 9150566944242804670516)) (node (lf 47830836387863) (lf 127008023109831) (lf 3227913) (lf 6051198665889813790732)) (node (lf 10671595673) (lf 119311307415701) (lf 3391851) (lf 10671595673)) (node (lf 11879702695) (lf 122060489179290) (lf 117658213859356) (lf 11879702695))) (node (node (lf 3288473609) (lf 4362575925) (lf 679987) (lf 8043744292016778559552)) (node (lf 1677910025) (lf 5436383245) (lf 3244315) (lf 7231799293808627335180)) (node (lf 1008911880251703440) (lf 135804653084887) (lf 3187075) (lf 1008911880251703440)) (node (lf 1466419) (lf 53332690018385) (lf 119858847760436) (lf 1466419)))) (node (node (node (lf 106663500726404) (lf 1499191) (lf 1908933) (lf 1835104)) (node (lf 14161207443) (lf 1441187619047702576) (lf 7986798647) (lf 9150566961834990714964)) (node (lf 120409073868947) (lf 8781650092566125297862) (lf 3195205) (lf 1071978767171960854)) (node (lf 1324114368627269666) (lf 53332287332377) (lf 100065759117336) (lf 1324114368627269666))) (node (node (lf 145136608681988) (lf 1107989974220062870) (lf 131407143297191) (lf 116560312827956)) (node (lf 99516071190661) (lf 1459212463387459588) (lf 16712007896) (lf 6272631650169745866760)) (node (lf 6375596055) (lf 14698602707) (lf 3391835) (lf 8560262121186212380714)) (node (lf 2885984269) (lf 1117012018962530456) (lf 7822284261949826400280) (lf 2885984269))) (node (node (lf 647199) (lf 32439015923739) (lf 16040902862) (lf 136351656640566)) (node (lf 10256777044238889312274) (lf 126458200178887) (lf 3162383) (lf 7010429357724455305228)) (node (lf 10537345169) (lf 117112082825364) (lf 3408241) (lf 10537345169)) (node (lf 12819226795) (lf 6510338139) (lf 8486313007608072929308) (lf 12819226795))) (node (node (lf 11879456909) (lf 4094074909) (lf 2023603) (lf 9150566950839874437184)) (node (lf 5972893717) (lf 5436465227) (lf 3162407) (lf 8560027917512914272268)) (node (lf 2886000675) (lf 118211661586583) (lf 3416479) (lf 2886000675)) (node (lf 12550840499) (lf 193520556769360) (lf 105565330604086) (lf 12550840499))))) (node (node (node (node (lf 548869) (lf 12282388627) (lf 123709958062288) (lf 1523770)) (node (lf 1712273) (lf 106115691405495) (lf 991349) (lf 119861129461846)) (node (lf 14563877015) (lf 6375989319) (lf 3326247) (lf 7969930265536739541004)) (node (lf 11476983971) (lf 9076770979996205891734) (lf 3359103) (lf 11476983971))) (node (node (lf 10000343173) (lf 105015642841255) (lf 57731273252903) (lf 126458199326806)) (node (lf 29139004497941) (lf 13356277955) (lf 16577781975) (lf 5460866824533992112136)) (node (lf 981886983952621714) (lf 14027440272) (lf 3293511) (lf 8560054952304818077732)) (node (lf 100067236438178) (lf 136903762043093) (lf 117657945423896) (lf 100067236438178))) (node (node (lf 9664798852) (lf 8120705079) (lf 9076870068535266164902) (lf 136351522422836)) (node (lf 117110136348821) (lf 56630687883331) (lf 25636356158) (lf 7453367386077380771848)) (node (lf 1826975) (lf 8043744303020015894674) (lf 3408225) (lf 8560262132181328658494)) (node (lf 3288719403) (lf 1558297154224275530) (lf 123155503644696) (lf 3288719403))) (node (node (lf 1695889) (lf 105015911211163) (lf 7047094321) (lf 116560715481146)) (node (lf 118209782145171) (lf 13826089154) (lf 3326223) (lf 7969660049559096819724)) (node (lf 12953264273) (lf 48934106488855) (lf 3252619) (lf 12953264273)) (node (lf 1450033) (lf 122610245099679) (lf 123155772080156) (lf 1450033)))) (node (node (node (lf 1161964990027153412) (lf 4094074901) (lf 1859747) (lf 117660629778496)) (node (lf 1812127763) (lf 7084410014100092207262) (lf 991351) (lf 126458467762266)) (node (lf 972861642219094152) (lf 16040730831) (lf 3277113) (lf 6272631657866327261206)) (node (lf 15235113123) (lf 53332287348821) (lf 3473791) (lf 15235113123))) (node (node (lf 11074117765) (lf 135802505322663) (lf 131407277777095) (lf 136354475212896)) (node (lf 99516071190675) (lf 13624729795) (lf 2039929) (lf 7231754255613330292744)) (node (lf 10537312397) (lf 5839167571) (lf 3391829) (lf 8560081973902582349860)) (node (lf 483371) (lf 136903762043033) (lf 136349643374616) (lf 483371))) (node (node (lf 237581) (lf 8120606745) (lf 197920146923622) (lf 9150539922645040398388)) (node (lf 7822230220957885309074) (lf 1468229559387799623) (lf 3318163) (lf 1071978766232436744)) (node (lf 12819095703) (lf 119311307530437) (lf 3309929) (lf 1071984269159366744)) (node (lf 4228243499) (lf 122610245001371) (lf 9150593950447406153752) (lf 4228243499))) (node (node (lf 113261375897744) (lf 102816283967642) (lf 974947) (lf 7896161332227578953792)) (node (lf 963870386419851410) (lf 5436432453) (lf 3293463) (lf 6051207673089068548108)) (node (lf 1008893188419813520) (lf 119311441748167) (lf 3449251) (lf 1008893188419813520)) (node (lf 11879694480) (lf 1008928926708908190) (lf 1474612) (lf 11879694480)))) (node (node (node (lf 1335443) (lf 12148162708) (lf 15638225093) (lf 1736788)) (node (lf 14161191059) (lf 1581121) (lf 974951) (lf 8043744303011894837332)) (node (lf 102815008792731) (lf 14966972615) (lf 3350935) (lf 7674728322658879438870)) (node (lf 12148056197) (lf 53332287348761) (lf 85772107743256) (lf 12148056197))) (node (node (lf 13221798021) (lf 1107989974220161190) (lf 127008828350631) (lf 8264979113515059462196)) (node (lf 117110136283283) (lf 15235375299) (lf 16712122600) (lf 5534689829625983565832)) (node (lf 4228112411) (lf 14698586323) (lf 3277145) (lf 7674638261661448142890)) (node (lf 12483649698) (lf 136904298930329) (lf 8486313005409049673752) (lf 12483649698))) (node (node (lf 10470137988) (lf 1531963) (lf 24294211626) (lf 9150593965840568942644)) (node (lf 47832447000599) (lf 117661570228418) (lf 3260681) (lf 6124985642184786214924)) (node (lf 12953313437) (lf 118761551708356) (lf 3457387) (lf 12953313437)) (node (lf 12819243183) (lf 120410617757850) (lf 6862999529118679597084) (lf 12819243183))) (node (node (lf 5435957257) (lf 532541) (lf 13651122103079349665842) (lf 8486466149786613104704)) (node (lf 48929945346057) (lf 182523896823820) (lf 3277083) (lf 7453160222693544607756)) (node (lf 1008911880117485712) (lf 122610110881943) (lf 3219847) (lf 1008911880117485712)) (node (lf 3691421747) (lf 1585320401457315920) (lf 123157382692916) (lf 3691421747)))) (node (node (node (lf 1089541) (lf 4228309031) (lf 1908901) (lf 1884262)) (node (lf 12013756563) (lf 12953575601) (lf 7986667575) (lf 9150593983432754987092)) (node (lf 837756402579759250) (lf 1712209) (lf 3162439) (lf 1071978767440396314)) (node (lf 1324114369164197927) (lf 66526426865689) (lf 102264782405656) (lf 1324114369164197927))) (node (node (lf 145137145552900) (lf 9076653868811560468630) (lf 9076870068535266394310) (lf 117659824472116)) (node (lf 117108257235077) (lf 14295802051) (lf 25502318652) (lf 6493992579054663139336)) (node (lf 6375858207) (lf 14430134467) (lf 3440987) (lf 8560262124484747264048)) (node (lf 3288637453) (lf 1117015867454570648) (lf 7896071238244798824472) (lf 3288637453))) (node (node (lf 647215) (lf 11584834534455804051498) (lf 16040902830) (lf 8043735279319965663286)) (node (lf 10256777044239291973655) (lf 1035945575865442498) (lf 3211535) (lf 7231790286609372577804)) (node (lf 12953297049) (lf 118761551593620) (lf 3457393) (lf 12953297049)) (node (lf 16040452267) (lf 6510338135) (lf 100066027552796) (lf 16040452267))) (node (node (lf 1187977) (lf 499741) (lf 1859795) (lf 9150593972437638709312)) (node (lf 5972893705) (lf 5436465223) (lf 3211559) (lf 7969759128750899150860)) (node (lf 11208532131) (lf 122609976533143) (lf 3441021) (lf 11208532131)) (node (lf 12148170915) (lf 123710025179345) (lf 1490998) (lf 12148170915))))) (node (node (node (node (lf 286739) (lf 12550824099) (lf 843875) (lf 123157785346106)) (node (lf 14027202705) (lf 106115691372719) (lf 958549) (lf 123159664394326)) (node (lf 10268876937) (lf 14027448523) (lf 3457325) (lf 8560262104693537964044)) (node (lf 12013854883) (lf 9076798002144061472918) (lf 3383707) (lf 12013854883))) (node (node (lf 11074084997) (lf 105015642841239) (lf 56631493189671) (lf 136353804124246)) (node (lf 46731190542357) (lf 13624713411) (lf 16577781943) (lf 6051162634893771505672)) (node (lf 1286173) (lf 123159329751184) (lf 3342663) (lf 7231916400593078714404)) (node (lf 126455515504802) (lf 119311441764505) (lf 119856968712216) (lf 126455515504802))) (node (node (lf 10201669764) (lf 8120623129) (lf 9076870067985174806694) (lf 8043735278220454035508)) (node (lf 117110136283269) (lf 1468220762757849154) (lf 3187075) (lf 7674728314962298044424)) (node (lf 10671579287) (lf 12544308436063486623812) (lf 3440993) (lf 1071984267817189444)) (node (lf 3288719399) (lf 1558297154224275482) (lf 136349643374616) (lf 3288719399))) (node (node (lf 1433759) (lf 104466155454634) (lf 24696914000) (lf 123157785346106)) (node (lf 819742003801809042) (lf 14631420107) (lf 3162391) (lf 8191020978444014092300)) (node (lf 15101075609) (lf 52232641470535) (lf 3375481) (lf 15101075609)) (node (lf 532529) (lf 1008928926708973774) (lf 8486457122796149047324) (lf 532529)))) (node (node (node (lf 1204357) (lf 93091568025196665124454420) (lf 15504007363) (lf 123158187999296)) (node (lf 10134659219) (lf 864796144299262110) (lf 8121147495) (lf 136354072559706)) (node (lf 1269787) (lf 13893198023) (lf 3359035) (lf 6493992586751244533782)) (node (lf 8338730055520019054755) (lf 66526426882133) (lf 3506559) (lf 8338730055520019054755))) (node (node (lf 13221601413) (lf 135802505322647) (lf 131407277777063) (lf 100067638165556)) (node (lf 117108257235091) (lf 14161600707) (lf 8121147497) (lf 7453115184498247565320)) (node (lf 86321998758028) (lf 6107603027) (lf 3424597) (lf 1071978768111484964)) (node (lf 102266259726498) (lf 136904298930389) (lf 98966247473176) (lf 102266259726498))) (node (node (lf 85771571798148) (lf 8120705049) (lf 16712016103) (lf 8265105214304626065460)) (node (lf 7822230218758660702340) (lf 12027736550504854511682) (lf 3482023) (lf 5534689831825006821388)) (node (lf 14966579351) (lf 119311307530389) (lf 3342697) (lf 14966579351)) (node (lf 4228243495) (lf 122060489244874) (lf 102265050841116) (lf 4228243495))) (node (node (lf 1187857) (lf 855786745484361882) (lf 974931) (lf 8043735284817523802176)) (node (lf 1253401) (lf 5436432397) (lf 3326231) (lf 6272568601973985820684)) (node (lf 1008911880251736216) (lf 119311441748119) (lf 3473785) (lf 1008911880251736216)) (node (lf 105564995960976) (lf 1008928926440472734) (lf 116560312827956) (lf 105564995960976)))) (node (node (node (lf 1597587) (lf 99517749035156) (lf 1859749) (lf 1753174)) (node (lf 10403111059) (lf 4362592317) (lf 974935) (lf 8265105231896812109908)) (node (lf 102814874558611) (lf 16040714439) (lf 3522881) (lf 7674755344256643710998)) (node (lf 98967120789636) (lf 66526426882073) (lf 8486204919017992585240) (lf 98967120789636))) (node (node (lf 7231862348606289805445) (lf 1107989974220161174) (lf 135805726941383) (lf 105565196386356)) (node (lf 99516339658901) (lf 8338874188302428700867) (lf 16712122584) (lf 7969660047360073564168)) (node (lf 6375596059) (lf 14295916739) (lf 3342681) (lf 7969786166841337839658)) (node (lf 3288686629) (lf 1117015867454570708) (lf 8264961083723387158552) (lf 3288686629))) (node (node (lf 253969) (lf 33539064422427) (lf 24294015018) (lf 8264979114614571089974)) (node (lf 10256632915856673923090) (lf 126457663250626) (lf 3293449) (lf 6272559594774731063308)) (node (lf 12953313433) (lf 118761551708308) (lf 3285391) (lf 12953313433)) (node (lf 16040468655) (lf 1826911) (lf 7084360458003596869660) (lf 16040468655))) (node (node (lf 5436219409) (lf 4362575901) (lf 2023651) (lf 9150548936441364922432)) (node (lf 5972893719) (lf 182524299477004) (lf 3293467) (lf 7674521151578461880332)) (node (lf 2617548835) (lf 135804250415303) (lf 3375485) (lf 2617548835)) (node (lf 3959857203) (lf 193520556818520) (lf 126455917625396) (lf 3959857203)))) (node (node (node (lf 872488965) (lf 4228309015) (lf 1613989) (lf 2031736)) (node (lf 14161240211) (lf 12953567408) (lf 16712130791) (lf 8486484176279750525014)) (node (lf 981871590655615122) (lf 794705) (lf 3211591) (lf 7231889378995314442276)) (node (lf 10847144912193109418018) (lf 66526963769369) (lf 105563317338136) (lf 10847144912193109418018))) (node (node (lf 145137145610249) (lf 3691421721) (lf 9076870068535266394278) (lf 119858847760436)) (node (lf 117110136316053) (lf 14295801989) (lf 25636552798) (lf 1071946880394756104)) (node (lf 1302683) (lf 14430134419) (lf 3473755) (lf 1071975470381858864)) (node (lf 1351112876378849292) (lf 1117015867454554264) (lf 9150449835259330035736) (lf 1351112876378849292))) (node (node (lf 1216014783430770704) (lf 11584825526706189451290) (lf 16040706222) (lf 8265096208204882935862)) (node (lf 10256777044239291965458) (lf 1663051) (lf 3244303) (lf 7305577262904345001996)) (node (lf 15100780697) (lf 1761367) (lf 3482023) (lf 15100780697)) (node (lf 12819226791) (lf 6376087639) (lf 105563585773596) (lf 12819226791))) (node (node (lf 11879456905) (lf 1564735) (lf 1859763) (lf 117661971955796)) (node (lf 10268893333) (lf 6376005711) (lf 3227943) (lf 8560054939110678544396)) (node (lf 11476967587) (lf 9076798002144061571270) (lf 3473789) (lf 11476967587)) (node (lf 12148170899) (lf 15101321433) (lf 119858981978166) (lf 12148170899))))))
set_option maxRecDepth 524288 in
private def p14513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe341ee878f06911f961c683dd0fca210e1fb88418a92163a068c09102390336068800f019920fe0ed8290907b0a7c25a827f0916130241dc33506a920e615682d6906f14c42bf4835894212da419c33506ad20c619a835a905f15dc2a68456905b038c2548388905712a411b41bf8a0e06fa414c33306ad209e25480e3046d15162a283f4904b04641e843c987b60f22411c52f069120860ed828e90171034405481f8a9a15da40ec7e7096505fe0bf81b09037003c0cb47ff85921ffc01d4787828a1e1a40cc369059e1dcc06f481780e600ea401c097100520561f1881386760f3a408c147012e0472407c07f101b00a4022480b8816006a21bc33b07c20f3a095c091027e04ac08e436386c6037a218c431086e120a158c2b1055e120a404c527058d1f6e19983548f970a743e0c143051d161e18b82d68b0707e41094581810e07ba0a7c14f01cd15ee11087b68af3075c0f64071843a1eda00fc071003e00e2088c259026a04422bac291040209b22aac1510aa915ce06580d10126084a28ac00f0081097628a825c8adb0c642ab4565854a0b52117c22f044e120a2aac1e30ed5146e2aa87b68a2b143c2bb42bb833613f4282851b0a4e145415d82cb071e11322afc36901bd155e0f184608aab1404286825085570aac15484828aa300e43e087ca864713ec25f423b810a0c8a119c23308f608ea129c4b104a50b3e18182ce841f1224107434b890e0d2a1a4c48706910d1e24383468a6715b4299454b8af615e2006c565001914662b987da8a2f146428b450b8a32142a27cc51909f115262a585488a83152c2a045318a9614c2295c54b0a55153e2af85548a53157c294454d8b0e154228ac5150a9d14de28a85368a87150c2a645358aae14d2286c5570a19146e2ba851a897b160c25e457f8b0212f22bcc579097913262bf84bc801b1324006480784b204d40e682828f9702343e547a389421e8a1c3c085070d1db6156876c900b00a43b347c5828203fc3e248038282040c07344df8282040c26f432788060c9a289c14507fe05b20b7c3ff02dd140e2a1851289ef13dc28144d78442135a270c14100d9017e270805e89d3004402244df81ce003c02340d780be137c2b284e901ae200610d81a48fff147426847d189e2147a3dbc1cb0f6d148604381d100d9036602f87d101b1136e02f84db09be15cc2b284d10a420b1c002803a8ffb08ac14947fb83a601b23fcc08300d91fde11184d68feb088c2c247f385f60a8c16447ef8fde017a3f8c07900d91fbe26f84d300751396272805e8fb7136c02f47bb8f76066a3e1c0210071135e26b85430a06066400380030f85135e26b84ed0fb5149e28a852689ef150c27b44dd89ba017a3f6c03102fa065a3f5c44f09691fa60e981a48fcf12f42b4857b0af11ebe0e987ae8a7715ec29d44e389c6017a296c57b0a591f9624b83dd098504b603c812c8aef15dc25e40478206011a3d9c31907d91d76013804687fb0ff41c244ff8aca13fa269c56509a5161602f87d101bd143e2c3850e8ac701a4149447588ea12f43ae85628afb130c27dc4bd0eba1612266c57d0979131e27d8503098e133426885250f651f8e26f805e8f671ecc01d47e18aca14823efc5030a8614923bac17b0335010e0778042859f0a8c1b482ce804b00943ba47dd804e0202265c07301e6017c26d84df098e132c26884e90fb700e400080d68fb3009c02247d7804a011a3eac30700d91f3e3e7805e8fa7159427447d189d2159426f47cf89c21dc406b47b3800a0b22096c12d0f65139e2b984e689eb155c27a47cd828601b23dfc7bf09f51f2e09980d68f9315cc27d44f18aea13c228ec5730a391f1e02f84f10aea13723e2c08f01cd13ae27585570a011f0e06b80390f83139c3dfc57309a11ef626685028aa716242bd85528f77140c02f84cd09c51ee60ed81b28f6f05ec0cc47b5812e04923d9c02b009d1ec60ef87af82fa06923d6c1df0f5705f40d3455d88d2133e267855c8f53123426085678ace12ca3d3c0130032065a3d2c02901011e8e1d284b68313061c0c484828f43038c11c479f891a130a05bc0b70f3b07e410a478d897a0fe43c685788f37128c25b478f8f1e0fda0c0c18100351e662508797875a12da3cac49909851e4e05b879183f608523c7c52d0f1b15ec2a243a786660e9c05c83568f1707ec3c4c0bf042914be2b6852e8f0f0c2c042806c8f0b127c25a45398b0e14e20f4c08303d11e0e134826b040e06c2284c56d0a110dae06a836a8ad7076c0d7454783b206c2194c56b0ada151a190c32100ca0ca23c0c00f002e0b023bfc26904da1df60bf877b83b606c23bcc06500d205b23bbc2d7094a0b523bac07d020e010a3b9c5230ee3155c275476f83f6084a0c1c14507d906060c0818309051db618782d48ed70c640364345812a0d123b4c47708fa0e0a1f4c14507d11d9e03e810b0085100608483be82eb023c065416f82ea01840b7438788020c2c1934381870e11e41c043eb854a0b5a1f3c3eb00d20f9a040c08100891d960a2840106160fb23b1c33d067e12041098761832a064c00d475f897a14e43aec5870aed1d6e0ee81b28a0f12f4283855f0afd1d662408479028e052411b475785c20f2a2b3c5670eab161c2c24753813e047a3a8c3370672006a3a7c3d906620f12259c4850965) (q (ReplayFast.packedGroup 6 0x4641ea831108ae0fbc1538783074e0f2a153c2a705c90f2e1aa83730ce61dec10083cb0b9a08fc33143cb84820f2a339c207081a120a314c2e1111d14ee1d984ba87b30f6429d874e88d711ac3148489122e246413c85770eaa19cc1ee8497097d19ce34288870d1d198624483fb863e0fea29fc4070a7e21aa235c2791236245c314848908d60f7424b832288d712243308783063e13242bb84cf0eaa119c235844903ca079c41e86728cc3122435084c9097a0c7c19984cf0a1611ac1ad846703ce028c06184490cf623ec210882503222424330491b8c52246613c848907930b841e4478d863e1e3248bc62904f2122418f84c9099e119c25883fa905f15dc3aa87fe8c5320bc3144911850a233a47dc47d081a102c47d835a910f0afc15e8333074a20a405988870942006c1038482910f103400d482f84f2122426485770a9e1d5429c826b85c209aa0d5c2e1105e13242bb81ab0a9e1d5448b82668f070ccc1d283548b6f112c233446f834211b6221843f08b30c5c16a445780ce05443c143c98aee14e4264854f07b60f24443810f08e211bc22c857d03562442229c33107be07c41e243cb849a16da135c45708da114c0d5827f08e209ac08783ca922f09fc23649158402245246ac3b3122d11b6229846d09812096142884909522092452c27f11490a4614888d485d30a9c17448478aee12541ee88468a6714cc29e491781720d7248ac82504cd10462538411090501ee03d804e922711f423c89128ef709b43bd826892270684223481d890a2072488c27f04d5243e2528482921b0cd401a803106b5221610084a30905154e442855311d9175e13e82750bad23ce19783468ebf121c47388f30ebd15d608f857504d511ce239820e9217128c11a465f8482197a46cc4a70471234e19d888890c3019c0b54347890e0d1a412c547119d14ae016805485c711ec25a42918a5623644698547104a0464430806b00d20b8c00d83d1025e1e0c0c58479019e03fc0ae8290921307d410748d784020a1413441bf809a06fa295c015002e235a17ac04d0afe14ac17a49078496182a316c24b0c592416142829e920709fc14f490187ba220a47fc2ad061e0b922bac11f0ae923f6100828b04cd23ee059801a86530fdc19484b28a8b0244064453b8a76151247cc33d003523c6478865482a7054c03646498c92191a479c32f0732239c479853c912f112c44b48f7828e025c08f48f58626117a479c52f041a0d22478c88f0ca523be227878491db125425f4649911e1922475c1cf09ad1a561ed83dd0d2923a61c9867e91cf0cbc44348e5867e120a2b8c08f047114c629885710a510a4611c82908c9b1214243864c91c7152c2b4852891c309342cd48df87320e3434448dd8732191240cc13b10310f0e09b83c28bf3093c2fc436382760d8a3e6c1d50f9921be0a2886e91b7021c0f6445d8216117207fc14101fd1ff60a687fc8f2b0a043ca485588562152469c8d311b20142412c2e705ca0064159882503692366008801311af06c403582e491ab04641e8848104d9234e03180650362006417248d1823222e2467c2010469233623f8442919701cc00548c9890208e2463c1fb04d1131e15082ca8017002c26348c582ee066244ec17b11391ad607d86b49187129c204843c9183187c45fc44b0c3922f645e85b98c6e09342dc48bd8496093c2d748bb80ba016c0cc84eb01b922e619a83d0916f120c15588b58822006a2b3c48d0ace12fa459c42d0b0d117603e804888b7116c035845c90ab11dc23e81890e17074c0d346b78d6e03cc38543fb90aa0fea3bac28110d51b260bd87ba8d63072c3ba42f18d920bc435848b188fa11dc1c24445839e1fda220c44508ee11023ffc48d097d002e00580030ffd22be25084b4915b128c25a48ab8812110a26bc0f309ad131e263819a915311f4240818e914f06bc452c20104d1228e15082c68a8f06142a347fd83be1ff2450c18903490f0e1e18112811b04cc04680de913f024c00881fd019103fe07f80e8913b072c0cf489b8272037a2fcc2490bf1226618982b505c9225e24784b2912b0ccc449c4a9090522460a18852911f0f6c445847108de22362298553097d222e1ed81f1110d14a624684b285ef09f402684c90a520bda444c4a906fd221e1ed83c4910b101c2294715805e015237bc3b3096d126e24d840708e91bce38a86f705da1bca38ac2ef05e21c52441c85507ed22061dc84b687530ea441a487f82ce032a43ec755098121ee1d1882890f30cbc1a443f98b1e15241fc48378aba132240fc81f08a913ee27d84c084bb09c412e43c787b60f1a411c82309990d1e41b834690ef07640c281a690eb020c0e981ec90e7074c3d54871805e014212ec1ad04b906360c5818d090521be1ff83ee90db0c0c28c40f581ea0372435c49509811f3604187cc90d3020c0a2806c90cf0c5c16d486586120c92431c01710a21d4406548618676209242fc2ef05da1b7242ec46910b7133c2b748598dca03d43674085810a01e437148578062033a42ac5490afd214e0ed806c8117022c04686d090a3103c427c4a709052136032806308bd212e0a3809701d920e618788388a7f115413f81ab04cd07c62a0858f0a7e153c229846d097d07ae0f8806303d52126142820104cd211e3aa84be908b0ed425d478f865a) (ReplayFast.packedGroup 6 0xf4e19983d28c8f0af419b835a8c8b1294472463b8c761cdc38081bb0e5518ee31d81b7037a1bf231dc6f903721c8a220c44106621db231bc33b112503e60a380e881e31adc07c80f10d7118c60a481248c1f005440d439b8736183c30d462d8cce0e64332460f873218522fac35b08af120410a414d847208d40a680e8865f17d42db832e80c3018422b45ff81c60e7c41585fb83be069a22ac45507a917e618a82d68beb07e444945bb8ec216cc2dd45f1894e17a62cf84828b9b182412585ec8b8b0a942d9446b8b8a11aa2acc5590c1916fe11c85bd8136120a2ddc0b1042916de25488e48b6707f40ff801a8b3f080c2cf45af86de120a2cfc205003516660f081a68ab3092c2f8449d8d2a15621cdc39b0d050e4624e85f486d70e441b5458b89520cfc10284828aff038c1194567911212a42b0c4810469156634b83df0d3112ae2558482819f00cc16080cf03f20aaa29fc6130bf216b229ec5f90b31056e251815a8127024c04a848282b7081411a415382b6054a29cc24b0c1107d60fb81f50cad14ce1268566893b18b430743c58b3e16ca1b5c36b0ce10e461c8838f07220e742de43918cda0e5c2dd437f8d06171c1c8868886d719dc1c885be8663129421f42e1893a0cc417083df06d614cc1e2414f870a053c1bf44c388f612da16cc2a505b10dae1ef836a897f2174294436b86620daa22bc06507e1103e1da84b6881b091c2d743f9894a120c20788b487a7129445b439f89521e82148c33d10a109b643e85588413210c261411583c2228205cc39f022a0fe408c80b90522115c10484bf04d90f1e3e28384841302e414883f9023210341e384a10f320cec1f1848307aa082429c43c78232115c05c83ef06220f540ae847911010e7e08a81190ac10cbe19e8760822b045430c42e3867a120a08ac2e3073e045430d80b9065e18521cfc2e30c521a4a197c3db065e07ec1cc839f0a7a162c1e3879f021e09fc463439f8a5e14fc1a442e385c60f4c1cf81fb083a084a2b0c1fb0efe1dba29fc0a3042912e61d684b887a70b8c05c83d30c8218fc1ed82e10aa61e1432143d38f260f2625a84bb09420ee2171c0b904160f4c2bf83c902320b8a29cc2e50026033c31c43c984f202e410583d30afe0b8c24480b904160f4c2bf861b021e1e1429c83c90c4114e624485770a721d5431b853f11da1a3229fc4890aee15343aa83dd096a11ec250853f0d3d12661ee88ec85c70b8c24c45498a9215822c7c639005e04ba24cc40d093115fe13c857e84db09b4240847b04120f5418883ef05ca004c31c8797019d15fe224861b0912152c2ad81f084db09b441f8268898b079c23444bf8232103405c83f90402128c442877b0686004425b863b0212033a24cc77f0ef617ac21043f9822a046405c83d307f2195418f829107ae12fc46b86310932163c2a485b107e912fe05c83d307f2195432685cd09890fe625f80b9022a0a441eb831f07f21ffa25fc64107a702e408a811907a6235c14883d70afe16dc13c84890f19126624c84be8b6f1224331827909320c8a2bfc279022a02e4244857f05210f4e244827907a6131605c811505220f5c3c643d387a609e4244867d0a96162405c811502320a441eb8795098a2294331454186220b921e9c5e90a820e6413c86608523046414883d28aff0f5c4174541849619aa229c5b710b6225a0d5c409084104561cf8115017206ac32282790bf61a3c244857f0a82114a2fdc2410bf617fa322c693048219620d5c1ab12321974120869a8357197c34e411583560454320445385c2239a08ac11508a518ee3bd80110c7109ae32382e10c9106ae0d5848904f215fc2bb85410eaa1534135868e8c7304bc03c8050835706ac08ac8490a8e235c08b8115050a233c11984a902ba03a231bc32f0ead17ae0088019058106ae10080b90bd609e412581ab0cd217ee170875e8be7102442743c7865e0f1a0d5c489035619e22f5c48904f2092c0d5866e8bd302e448345cd84ea18e21cdc39b0b8d16ce2f482450bd50e6e1cd8692881b11fc206877a8b63190446e863a8b3f092c12085fa8acf092c2cf445586220fba1ecc3d911be23a434143d98d021a4c1c78686874f03a411940b987b202e41d3833511a204641ea82a786220a9a1d3c3a7073d114e32286370c7e121413a83c886e7101c22a40c384ea18da05cc3a701720cd4468811906aa0d6c1eb83d508ae0e2c06180c506220fbc3c183730ce61dec23f84530892065c21044538ace191205cc0b907b307ec0628214817302e446a8783074e114c1ec85af072a18f21ecc3a701721e0c229863d07b218fa05cc3a701720ccc1ad80c5073f0e7c3204467899e07c618f8466817319ec05c86a10cf602e40f885cc873f18a42f941f1874e19ec05c80c50ca60e7c0f885b3021e1124134827f0b61114e328864f05c2114a350c4810b9916ce23e81f10842043c3bf439f873e16cc1cb864e8b631ea432941f18cf60cac1d380c503e217cc170888a873f0e7c1c985b083e3194432786a105c20f7c0f846a18eae194233dc35d077a0e9c3c585ec8ca7194c17088f08b9b0ef41aa45c5873e0e4c2e1446b8b8a0e5c3434207840e082400d43d9863e0b841ec43a788d60cd408c83d511a20c44153835507160f5c1d382790912220a1e5c24111c10e9e23588d1066a))) (q (ReplayFast.packedGroup 6 0x117437281c70086109437187a50dba007408186cf06ca0884263401d800e1ba422e86e500861b8c3d286dd054210940e3807d00821d7400e86d302ee0aea022c07d008a042c024404583ae1b5403e804503de0a74119874f059907be0eb807d03dd011600381d700fa07bc37286e909760a7436d821d09621802003c07d008a1b7c37580070af21b62166c2330282040c023800f0cc2159c074404580fa011400981c991661baa003c007060a0bf438786e6800f01f440686dd07e61b5437581c9059a228c00385250d9e1ef426f810304361d7446286d2850701f4022801103be069c14183638dd20c3e21786ea8507077c00881a70052009c22481aa811b0d9407b80dc811707140988145028604fc0a086e70db61b44367829904b2087c04582830a221f4c2af808d0dbd067618b807d1122077436d806d09c2073c0a2813f0d9e1b9c36882230116023427687bd033a108c230408d811a0d8c1af86e50ece004c22c419f8fb21a9207ac6cf08460d7c0bd86e501ea1b6c0f186ea81eb070c03181390446067c280877101ba03d407780410d4905e621181c3005200d435286d310b201d43e184d10f9205e436b81d9061e1b520bcc6d3084605e436a81d3036e1b6228ec0990b7905e60bc81cb033500e61af83690071145602b86a489d3077c00a809d09d2120c2db84a5035113a600a81df0866069a273c21b0456023436743a186fa1b9a03fc07f00d90ab608286e480b30384077821b05f2040c35282ad00b21bac36a81e100d90bee0e381cb0db2148436b42ad81c6021404182fd05f60bfc36c86df0dc21b9c37583870559016602c805d05f21bac03681dd0dae05ec0cc87bf007d07260e181c5038e1b5c36a86990dd501de0bb81c700ee0c6418986e70dc20bf41d085250fc21ef43f18199027604dc10d86cf10061b4202bc6d900ee008401d84d10a3a1f2402b86d5038e05dc0cc86eb04360c6418986e70dc221b433b813b026e0d7c367884b0da1015e36c8077004200ec268851d05f2015c21186eb06320c4c37386e10cee0d7c1b483610d9e1b94082870101f208ac36886db026a072202bc7f30dc20c4c375403981da1b3a004c07d09d1000607b80090a46149c3b884d901b603740008057027204ec01c86db0dce1a9403e805b8aaa1baa004c5150daa03dc29a86a500e61f0c26884e701b60374004805b058d14d629a83f300861ba229ac6e30a6a0c1437586e703c21e1a29ac8a30dd9145607b81c7044205dc46288bb0a0214143b8852701b60024163400787e61b5403e845d101a1b9436e81c701ee088428a86d30fba1b8c33c85230a4a1dc43de80db000e066228ac22101ee05dc46288bb0a0a149c45143f38dd6078421783e990ee1eac36b81b70da50e8633b835f08ba1b941b283a0859b0d7c16683e907431b3c0a083a087d30d7c1b283690dca1b9c085880507fe0fa441883b8874301f4081851501d10b361af806906321b9c1b083690dca1b3c08580e9001e1d9a162c0750075010e02186dd05421d5c01386eb0dba112417686e111321082021c07d00521d5c15186e10dd6010c18982cd084a0b1436a81e109c201b436781450dce0fcc23286d90a6a13bc25880f70a6e0e82166c2fd059a0d9402386ce8eaf1bac03e82fd00860b24163842506ca0d8436a86cf0dce07840a0876a8087148c3b880430a6a119436c453580fa075c33087cd00da138437386db027e1b3c045821f0abd010e291853500fa0c64373836107e612c402183a0885b01f43ec4387885a1ba41c384650dc51c3e1c386e28de31b3c42c87f68ddb1e9436e437784261e7401880ca86db0ddc1b684828d871b0c0dd81b70de11b0e37681b90e1d179e2548382839307243f745db8156164a2cbc5970bce02a42ed46c1813a047235fc333121d1af622f88c28d5712144414349865a0e3c1a446a988f611fc21e46a78d521af435381b70d551af60dc81bb0d791aee23d88cc859f0b3c3e883c28d531aa435d81bd0d811ace35986c3037a1afa3aac27d0a951d3e18b84e08e6f059c1db472b820a08da391c84b12222042380c0e7002a06a237ec4a704791be622386f9044a120a37cc1df1141195632a801a8cc30c6433046b990f60e8c35bc03306a91a8618c869a8d3f024404a83d0898f06743ef84c68ac311e42b0469d890e152a34dc1e308bd1a660c2842f034d1a5e0c6856a861f05dc0cd40f9812e03e2156c30f055a0b7215ac1f900620852153c2b507aa0f4415384208d2b023c075464d8b66006c05682148a630cb41c78531069117fe0fc864d0bfd1506062879c856b11f41e883d5056a1502339c67309811a3e3a883548d1b12fc339c27f0ce519f60e388ca8cf70c14451467985fa0d94451467786020a8c163455f8276157a1a5c0ab069519ce0f2829e8ce307740c688a68cdf10ec2cc45d784f2175a07fc08f01fd19b6251840e8cd7006443146698a02135401c80030335199601982c08cc707fc10a429b84ea079c14d444b88962072330c1d710d1197e2d1824d0bdd1976033806908bd195e07283850bf20e0a32ac59f0b6d194e23c847b0141101e203888c887310e42414651879e0f5440a814b00d916e625384428a7f04fc092453d867a0ada171c4a905c514ce29f85b90a6614f22ddc1950b75193e0cb864d82fa0e7a324c1f910a1) (q (ReplayFast.packedGroup 6 0xcfc1fe403b801e1b7c02186cf01120074037807500da1b8c18583070dce20643704021802a00ec01080dd0e161b62010c10f007601c402186cf004207640ef86d70db6087c020402180760082038c00f0dbe010c00a801d05f20c1437586e703c206a4036820501420d0c19f80608077043c00786df0086005400e803b03be01c436c81a5043608140508343067e020417c830500da0184373408180861b3c099800909960232038c0150fd2010c3678133001200ec0ef8071001e1b7c04086e305fa017c3b88089003a086c27387cf0abe0d9407786e70dca0a7404183ff02e5020601d81df053a1602038c423001e1b7c02186cf0112005400e806f00ea037403686e30db20c2c18387e90dce1b8410d8818807700ec1b14041801e1b7c02186cf02660224004858506ca1b941b486e70f9e03bc271850309ba13c40888807024e0a540b7403b8db6043c00786df00860074224803b03c2010402ec2f905fa054a020c043001e043c224803b03c2051436781330dbe0024044805f0ee2001c2af86e70632011a01dc6530d5210f423e80a0801f003c02186cf0076025c00b82d7001e086c02186cf002a01ac0d4803b84421b52007c03b062a1b9c02186cf05f204ec18486e300ea022400487cf01de01940078041011500ee007803b0dc6017404086a480bb017436c801705aa0d7c16b80430d9e022403883710dce04ec06f877101e6037421180090cd21b5404bc43b0dd501c602e86d901ba005c16a833f0eee010c1c1885900e21dc426a803e80770004352803b00ba1b6201dc01705aa025c3738371008601c43b8885909aa00ea04bc075002e0b541af80430d9e0024044813b05fe161201dc0dd007d000e01d8003033101c602186cf01120d7c1b8885901b5017602186cf0112005c02e81d303aa074436a86db0dae0b5416b835f0846226c275889c80bb00743fc40078086001a02dc4f309fe05ec1118198808700240448017012e1b4402e805b0dd6075c0f181dd0db21b6c36b80dd04b2026403886df00861b9c09886e107860c0c3e3407180ba1bac0f086d503c61b6c0ee86d700e2017437580970da2078c36d81dd0dae09640eb86d901ba016c03580090112005c27e84ff09e205dc3f1409980ba1bac0f086d503ba1b5c0bd81d70db203740f186db00d6025c368809b0132002421184310dbe061427b819a80b7017403180970da204dc09a86e700b61b6a02ec6eb08be01740c3c6df027f0c5c375405d827e1b540c3805d0dae05ec17c80970da2002404486a30dd60c6418986e70dc204dc02f87e30f7613d43f0842708520f0c33b825704b60d9c23a4187828a1baa02ec0970da2017409b86e706321baa02ec2f9012e1b44004805f09ea1bac044801506320c4c37386e100ba0f0a0c2c1350012022400b82590d9205de089830107820bac370404386fa010a0a9c08500d9051600e806f00ea01b418686e2827f026c04c802102861baa02ec255035d011e00e855f01be1b9c1af836507de0ffc3724021802a069a006c02101e61542004c6eb001a070c044801500120c5c18c83130dbe1b9c370805d0352086c02386cf06d2157c3b98676808f005400681c300ba06a404b809b046208ac36d8671008d017600483170dbe0c4c37082a306321b9c006805d0112005c00784230592147c278813f04aa081c1e18143013e1b4209fc00908460c4c37083190dce0c5c36f800d0386022400a801d035e1b5c0e686db05261ff410d88190d9d00260e18015003a01b409f81af00121b5a09fc1c3001a005c0078207027e118c0a1c433087104fe00b8255001a070c044801d01360d0c04f833f0d9e0bac36886e108c6108c21d86df059e0fc4373400d8daa073c36d81c70db21f3436a81c70db2073c36d81c30f961bac18986e1062e1b7c15183190dce04fc37181cb0dae071c36c81cf0db6022400b800f04aa081c13286d1078613cc17686dd0efe1b4c0bb800d0042203c352413f8dd6007418682fa82630c4c17241038406244c2084047839a1b5a01ec29d03aa07a200ec0470dc601d401e86d5026200740a081430d4a1b3c47586da80eb01d40464047811a040c02381410d9d011e023803d0daa04c4033844500e6236c36c410b831a06ba081c1430db50376039808d80021a9201ec141000200f2045c0f30d4900f636786a501e6022c01e86ea8117050c36d813f0da201a403386a3030e061436b826f04b216740a981570b9e180c13b807d825213e425e403d8cde1b7c2d08067034a0384367803d06d20514373403d80ce069407086cf0436069c211813101ba13bc3b8852709aa0004352803d000a0b2a023c14101e61b3a022c5650db9010e18b82dc8013071404186d8800f087c3674001803a0a0c36d800109be1b3c10f85fc8003001c374845d0dca002436f80430dc61e9436e801d05061b6c10d80450da600043678047002206ac03e400182720d94046800109de1b6429381d30cf61e1c37340458436002436f80070dd21174372801d05061b6c013817d008e1b3c09c808d09da150c022842300fb1664375404983c21baa004c6eb003a002433740458962113200ec6eb0daa01f402286d908ba1b9400e86df062e067436b804902f6071c00386e900fa03bc08186cf0442022c0cc806d0a02078c28686db0532094a00ec0070dd2) (ReplayFast.packedGroup 6 0x36e20488ab087a078406940d98342063a06bc4871045034e18c845e814f0a642ae40a5889e22b2050c64d01761e7204fc27d009a141c0e0409d81360e5c1ce867e813717041c785c28097012c36186ee80430804142802111ad00e611b823903be00e204cc4c30425025e0fc832e812b11a42a483f6811b0a141008826804f038c3d380270b3e193a045c11d0246052c1e740898d8e0bbc36240878de61c4a025c04b0d861c340de8710810b0ac416a408180220054065407f80c6218203cc59700f2029c05585b480f31724052864a80a701e40294077806200b40974075835a0dca038c09511f101be048811e80c30e6440e405f86fa204a02ec80b0841016e210847f042d016615a8582804f00c4013810c80af07e41cf4049890a20da022c1f9053e21d411a40438a8e1bf2020c0170026032201fc03f037206ec39382f30e5100fe01f81bd0e660bcc39a403f8e3e0bcc390400380061c0c37d81b70dfd00ee23c8481046d008e03381a68043128c456879b121608dc14f88550b5e03e200ec27d05e9003e13e81be801709c431a400982a20fba003c0f101ee03f435a400380061ce40dd872c800706f40dc87248003000442686ea8003000c36f813f00921b5400580070d9e04e436d801d10a61b5c00084d10f9215ea003c00900921b54003801d01da086c00084d10f921edc01f86d68003002400786e300061b7c00086a500420112004c0030dbe0004352804300921b5406e801d00121b6c42986d70046108c35887c909a201041bc803b0dc9010600086a500921b5400786e3003a000c36f80090db6214c36b802308461ac43e484d100421b7400586cf02761b9c1b8806d02f203d2011c00f0dc6000c36f804310721b84020885e8013002c00186df027204f4004400b80161b5c00e8023007f01b40ee86ea8047000c0c3400b801e1b8c00580030dbe010c02486d5038e000435280dd0d921f8c21184d300421b7415285870dd5008601182c4801f000c43286de80171bac01f86e70086012436a81c701ba0004352800b001e00842aa86da807f010c02486d5038e037400086a50016003c01086db003a0bfc18186e30dd61b840f187d4801f0be400786e705fe0c9c371400f8dd6000c36f804306e20e1c433400b80061b7c003801d001e002c074400f80061b7c003801d00b203b4005c37d0dce0bfc0074005820a03a2001c00f0586010c024801d00061bac00286d703ba01b2002c0490daa00043528043038e0bf406e800b08461bac1618003000a155c36d400580921b540bd82fd00021a9402181c701ba001c00e80050a321f8c26d84d109fe0d7c01f819901de088c07486ce800b0bf400086a50086012436a81c701ba001c00e81390d9e015c0cc85050f92134440b803f000a03bc074835f1011015e024821d0da901260248057001f1b8c00786ea80af015c37484650085015e18783e90087010c36c404783a207b2021c5790dd500e60c481a680130e8436740038dbe1b5400186d3008e1baa001c1c700ea0be40328007003a1bac18983190dc21b9c151800909c614643f187bd09a21f8416380390436000c0cf4009800e007409d86cf0002002435286770a4a149c3de84d9007e000c0778042808f0794035801d00ee1452021c21b01cd0106152846503921ba2010c6cf02721bc2007c00f063a021436c830d003a0084372806d01ba078c0ee81e10db61b5c36a821d0f6e1f2426881b70da61f74352803b81fa00fa010c30d064d003e186808706490026003801d06be0d8415680e8800f003c36f80210da2001c182830105fa1b9c37086e3079a1d92003c00f0dbe010436a86eb000e1b9c33086d900021a9433e842300861b3c004804700ae00ec26d81390ada1b6a02bc04700821b5402186cf0012022402b86eb03c61b6c09c87f480af037436c81d70dd5011e00786df00861b3c1b286e506be001c373805b0dd5010602480070dce0084368809f013a010c36780090112005400e803b00821bac0a18319035201b410d858502721b6c274806107de046c0b4828e80831bac02186cf0082034c06a80070dce00ec00786df0012022418c805f0ee2011a020c08d001e1b7c02186cf06ca1b941af8041000e1b9c01d80210da2027c04e80090112005400e80d702721b6c1ff805d07ce046c14987cb045a015c24184170da501761af800f0dbe010c367836510de1b92020c0070dce1e1c371403b803a01bc03a806d06161b8a003c01500821b5400381df1002010436a800703be010c367813b001e1b7c1b480090112161400a803a800f010436a80150db6001c02e80dd0db2074c01dc03b0846069a02ec6db001e1b7c04480430d9e001c09d836900121612020c6eb00821b6402186cf0276003c36f836900421b440048089003a075c0a280d90b0a03bc10d82230db60a74041828d022e05aa020c08d01ba010c36780090276135a010c0410dd6008436a80430d9e04cc004801d03ae051402e807f09ae1a9202ec6eb00861b3c099800f0dbe002417c83130632139437086e70a4e0a8c1b482c68083010c36780210daa088436c8041001e1b7c00e805d01021b6202dc31910dd010606e86eb00421b54021810f0ca61b3c099800f0dbe0024044801d00d6078c0ee86db0dae088c12c805b0082044c18282fd07821b9c37183f10f66)))) (q (q (ReplayFast.packedGroup 6 0x5c01484ad077a10242538449000e00bc3d3846d03421fb410b835c805f1024253844903560afc15e846f03a9001e00b80290812129c224802f0eba183c3d3885708da068c042806500d207b407485ed095a0ef4003805f046e09fc13c8485095e15f42d283dd0b51017e2568225053e14ca017c017005211ac25683bd089206ac25380cf089206ac20484a7054a046c23682c100d601942a3802f03da18ea014c029005b102404b85828053129c014860f0f4e00b4199841f01d900b600b85ed094e12b422483bf005a230c45581a301b621341c081ed049608ac14f8608805b00a402f81b70059017e20484a7040202e448a877f051617cc31b8752805b0b4c01487a705ca005c3ae84ad077e0e6c30788570bda129c24284cd0a12017c016832b09020dec0508239000e18c40d0865f032e077403b8592805b215c0c884090be217cc01681f3025e083c32f824d0bb5017e242885706760f3c02f83d7000e220c2d44029881211240d58029057a1afc10182168053005c22481ab094e12b41df839b0052033e46188ab109a068c2a381ed10e218ea014c2d30812112400b81ab094e12b41cd858b057200a434d843f0346151c11285f30c6e0cac32f8347036e23f40d84029889206ac20482d1058200bc47f82d3002e129c06784ad07360efc2f5858b122a06d405080290662071c22f884d0cba0f3c0eb812f053e05aa050c37b007500a60d182d30396179c0c183e500da020c31d40178812129c2568449005205c4042806b00d205fc08681f903260654050864902761e743a88017065606c405183d9027e09fc06b82710cce1234078820881af12b41ec84850a96035c2c481d0827f03fc09f410d805211240b8808500ca01ac0f6817f00d2102425384850c1e17b43d3846d0342065c086890d036206dc125854b0b12182414f827f04450436014844902e2021403287d9094e10243d3846d0fda01ac0f6817f095a0edc0bd83d9021a08ac14f81d282f708a40864085894e046c3d38085044105c60148409094e112404b858b02e201ac03482d302fe230c45580db0626073c40a81b1036e209c13f817a836321240ec417b890a08b20b8c409089205c4198869b0afd05c60148409012e11240d1845f118605c41c5802682e3025c0b8836d004d05c61008225036e087a014c4ad089206ac014806b00ca07b4438817102f6006415e81b107b20edc31d417b889206ac2538171081211b40d0821700520194406806b0b0605ea10bc409057e07520bdc4ad02f6199425683b707b2151c086822b042e074e13381b703a505ee114859f057e00cc0bd4171889200a4032806900d6160c25382d31156036c2a381cf104e09fc11887c1017205c2118c485109206dc116c54b0b12088e25784c0805311240d584a70052046c1528221918622ac0d1845e805311242c181ab094e00a415482a501b620b208dc409094e11b416a81a30d7900a622481ab0812162c01482c10b3e0f4a014c0290d36046c22f4029889206ac01980290812038c25388c3087e068c110836d021908861008225036e04341c5821f842e121425683fb0721085e14f816503d9081e224823b040b0c2418688c283df0bdc2ec41d3895a0e440e9855883d3039401c41e78952195a007c00f0ba1078e3b0840b012d02860c980a083bf21cc14f4145915205120eec27b0156035a06fc0df106503e607c823283b722e4188808b866a022c04883d48087080414288d7109223dc02141d9817215d20eac7510be1074e1ee86aa83a312743ff41cf890208a41c441cd802619aa0e1c0c70385047e253846d0b720cdc08f41cb894e08a421a848283931adc1ab41c7894e08d4119837d0d7503b6076835a82870ddc04080e5028507161f088d2838702d400d41c181ee05320dfc609048a17f2061c279018501c6038890e837b0cf41fc41bb87461f6a01fc3e1007d03c607883db07be1a1a0c6c18d036906de13c82710c6506be47b823c831318240c485ec835317f412385a0833f0ccc1fc419d8d3e037a0cdc0bf0f39022611f85fc810f021c079808905e20bb417986ae825f14fc0974199818a115a091c47d0902048a0c7c27504fa177a042c1f90109062612485a082630f2c206862e80c3124c03041278262049a0c3c08f01d1061628e80e8811302243564181883a12d20bdc3b7021905e6062835c82ef03142fa41738bba09042ec416f866a1d4a0a5c78903fe12040a580bf04320d6c01a86470035054e1ee832882a3078c14f411588fe11ec2408443022a1aa205ec1db0179052e0fe87888293119439f41478c1217b4125861e80df1d6409d806e828712a41c288b10902050a0a2c75106b5050e1718654827f129c09ec1f9046d04ee24183430682006a09cc2b30c91021e37980870dea0bcc38b413783ce184a09ac351068904ce25186f680f3052413186c0807f0cec1c1400180f200fc000413186be11ac34983950b8d049e235868882470214223411f854a0d5208dc1a30afd037601d81df01b9042e24384890bdd02f623d84810215022e04583d4815f02bc05e801a800b0504002411786661ae2089c1470f69033e3c080ce8223123c22540fd8676194207bc2050b7d03d624288e2813b02741bf40f18d0a0f7434540ed8062060206fc0c9019a00cc41d40dd88f2232206ac0d50e31) (q (ReplayFast.packedGroup 6 0x191c3b04079818a08440fe847b016a052c00f81c300f2114406a82a50069035622880b50666053c1a9803480f311fc23d833305a2053c1a9853d053e0b9c0b580791171031610980b5018e007c295819f012311441908761057a03ba043c1f9077e050a032c7c50cc6039a031c06b00ca07b202ec61f0c3a035c088404f8c8a06f400d401f803e058c00f815d009e04c41dc404f80c6017420f805d003e03143c0815d013a160c0758163009d017602e801f02f2058c3ce80a30196001c048405d803e05e40ae809d02c6047c027c3210352013c2e3405b883a160a027c6890cb6035418f8692806b016c063805c803f007c0a58175003e013c10982190156013c2c1803502320a7c3b7801f042612041aa83ff075e086409588b902e20b9c09684030716052c08f8087030a05dc2d64119806a013c2c1876f02d207b4035801f042612041aa83ff043204ac45c814b025a100c08f82e700bd041e0d4861e810f021c2cd404f883e007c2fa80b5009e0d5419b876080ab05f400d404f80aa007c083841d006a17d41a783af025a08440278119082e12aa08cc01f0296047c204811900be23d40eb81508233110402f4107883a007c01a85f5069e0ebc096821100aa17cc077c45b01de23043a382f30e1103be460874a813f1eb40ef4055880600d601a8213003e07f410c80c70b061dbc0a581b5023e0154041804b0d4e01c607985a0806b01c400f809f006a064c0834071883e06540c980ef003e052c1de877905b6107425a847908ee122c08c82df056e01c208cc61d0c36185c1ee840681df107c077801f013f027c06381930d1d041e15e807081df007c0a588ef0779033e2d486290b4d027e22b83588133174430a8487013d024630b86150a62187a012c42d0049018e25d841d0131013e3d787b1053d007e00f8091095a02740078118808f018c033816c803f007c02381070431011e216801f803e0244256816707b21dbc007848d0305007e0778091001e12b414a820b032606540cb841d02ca059c02783d9019e05ec3a28047003e05fc26a87310a1a08741284047841621d402387310e76087428d417b83321c1a067c091001e06540b2804f095a059c1ec87070f3a03fc190819902f608cc22d8873019d066614e877d0e7a06e439d4197812212b439b41858926003c0c1c0d7103905fe0d2806b03c208ec06740918122187a0bdc13f0f39007e365801f0e0d009601282188107020c0b6806703d90426158801a81971a24341878f0d2502460bd88ad097612d41c5847908f6084c10a803102120f240658091030504260bd84b508f6085408484ba82f71074109858301320e2c24082190ede05fc14f81090256020c289817a82ff084c2c180990716120403c817f0772060e1ff817b87a205ea0bfc219021202620bdc5fd0c2e186417085a082ef189c30082e10c5505d63eb875d0431033e067874c82e71ebc3f48213113e08620b8c06b0ac505ae35086f88293084c10a803102e9038e21a8238806700cc10c403f89520eac071803e8273202c2cf8894826b123c2488674826305dc15e801c825f182c1a4860c81db09c407640bd84c202f200ec5bb003900ce0198572823f1a5433180ea8237102435f40c5818a06641ab40d184fa1782045c4a508fe046c2d9406981160b9403480d103b5046e168844682331a343d44115866e070a06bc27104fa173a067c1490e910306186845e803b084c10c80c10b65003e45f801d001e001c08a80cf01ae001c0af8130819f035c05c81b7019d035e007800701ae04560a581a881af035c00381670261035e06d80cf819e1214258824107f61902067c0070bf902ae15e81fd038501c62d981c30429003e30a800f003b001c0df400f800e003c0ae81a8801f007424280ab0322064c0ca8071001e035c0fd877b0f22024443f4071803a02ac2e88485032a064c0c88409095a186c1cc800f00aa0c8406b804d063e07ec3c8870500e20eda055c007003a11240d58213043200cc2e28114803b033c2588119003a001c055815d026102ae0038191090a152c2c480ab0bb21234339809e8157121425e850b04821774055847303b9007600e811984f217b206dc27d04f2176200ec4490356007415c848511e6046c31f80db068e18cc1958119054d046e003810d848217f200ec2b9000e121447984cd068e05cc297832d069618f431f81ef003a0c7c16f84370c8103b613e82790ba9036e13881ad068e11c440f40cf800e0f12050c449022a021616885b280ef024c065403988fe00e2017c2bd042d00a621b88ff0389001e45f80070052021401781f900ed00be0148007010a02840cd83b108121124017811f083e1fb41ae408586660e8c08b88bf06aa102415e85f0805322fc0148007095a033c2248409094e160c04b83bb010a0814202831501b5035e0d68604819f129c01481f9000e11242c18193032a17cc10a864d055e230c45580db03c2117c1028109080900a601480a18bda09342d04029800e17b40b38538800f001c45f4017884211f41aa40078052001c0fc801700ef00bc0c981950ea217ca00bc00703f200a420484a70b06064c0ca813b0be6005c15581350f39005e01484a70812001c22480170b0606540fc819302761d742f98207010a019402884a700d206143ce83450272017e04385a0800f) (ReplayFast.packedGroup 6 0x9aa057c79b115a105425182bf069a0af42f4408588b61d0a037c4a700dd010e14280430109028605085ee80ab12dc08081f900aa04f2053c38d014d02ae480820d0f1d029e48082970fc901e61398078813b027430840a18c1609242d1409f892a125c312409d8b5609242fb4067829a1eb43d5823700ce03a2040c0810047008c2fd85710299008e11b82350046061a00ac4a3002a069c07b407382aa0584035c03d013900162518005034e01ac0394005802a080c002409d853e01cc03187fa81230dbc117408f822603a40c383390b1e0d6a039c15b074d0036366872f0e361c743a080730019001600282368117128c23e84810381009641c8024810f09b4262407d84020a143954079892a132405384fa80df2364047814c80d318541c7861680ab1eb411c403f849e033a01dc28f007500e61d1803f07c200e2029c0fb0251012632f838f073a1692000c0cd00010116240806e80730674419402f86b600dc0a2402980aa000c2e640258c6e0cec113838880330cd4418812b0031005e23e8038801703b42a5400380160e2c00184ad02c601a4012815d002d00962568086801f0b64174831a8007015406d800303ca003c02440038052000c005838b00d212b40ae8163002f11ac0128829057e0af40598138800700a4005838b00d20154001801708d601141998099005e0d5200bc0030016015403480290716005c03c807b009a036c2428053005e0d74051807c80a7000c005805500d200a41c5801700f201ec0268053001e12b422d84510e1101e60dd802f013d005e46b815902de0d5c0e48544800701a4005838b0052241414f87b900061024055802f06aa0cdc057835c800712b41c5800f08a2005c38a80028053002c256802902c6021a014c4ad00d2002c0148055090a01e42d8862d03ee240c12e407980f2002a014c201050a212446b854700520e6c41383d880530e2c0b3809d095200a40d7400b8016079400784be808b08041428915008a11dc44a407180e2011610082851092151c022406b828208ca017c409005e01ac055400b8016022a030c061106101c607680708117003c02a808b00d2102405080908157080c06c406b894e1ee42a381b503661d6c0c6818b00d6040c37e837b024502862538201050a212446b80430a8e18dc39186fc8117022c005c16300150266199882903920262023c0470365027e43d811706660e8c04cc04103ce0322005c055001e121429485690ade133c2a580b90015025612685ec811712b4034890501150246242852901da1f9a045c451001e0a7c3dc80530005021e0ae839a810b212446b887711ee08ca03dc595072e178a03cc05502ce197c03bc39d0b4101c600780f4801709e40f8800a80d3015408685ec80cb1d542e94061808201a202ac58300a9017e0d080d911b21584070882080bb16ac03a859c80af168c1a485a480ab004c0df405183e2181a027c3af0f35012e15e81c28057001c015404581f209a201ac105046500ae40e848f092204d412785ca804b0e2c3ed8126803f09d4068401d8d4e03cc025401988aa0f42009c0250056004c3ce80b1003e078c2c140138056058c015801d0816007c3b180130f2607ec24184a1020d004e00f8035115e013c015801d002600d4022816100a2006414f856b003e1e640aa8065115e113c3b184a10816120c10881710aae1acc038804a808b00d400f88af008a013e20e8218808b00d4015801d0642007c4578449106a0e2c22787630942102c3cc815500ca04b420d804511fe017a022c1e50a7a0e2416f83d7012a154c348403580560574083402b8056011414f8167003e00d425481f900b21e742c1804f047205f42fd84090d7e01da027c01f02ce160c0fc81490376106444a4045803e00d4254829d008900d6015801f02ce0ea408340338c460f6c310402b803e00ac2c1879d00b207e425480330f321e8c4568077029208e4215809e8067007c01584a903f201643ce858300660ac402780350bfe17e41df807702921da201ac01f0056160c3ce80590066013c0fc84a9056200d40fc80770292038a027c1f9112a02d44054033805601643ce8583003e00cc2ff80870056160c00f879d016a078a019c01f005607e402c879d0b060a44019803580ae02b402a4033810e07e408d402b806a00ac00f84a1030100ae01a801f0f461e6419082190ae600cc009802b0ef20b943e2805e806b0184027803500ba06440f2809880bb1dbc02e404f806a01840278219042a120400f84a503fe07f407387af032a022c0b28578809f007c2048079006208440c9804e80f3007c10981070176021400f8035094a084c24080d4806b031403c845100c2031c05a807b012208440558034812302441094079818a018400f80790422046a03cc21303fa007c03c82d1038501e6109847f003e12940a58173088e075c031845e80c301e405e879100c2017630a861f0c360e6402e4061803e02f410a821900f21e440ca80a101ae17f430a861f00c2186a073c01f077e053c1688195003502f603c80bd0c2a187c30e861b07320c7c22940bd80f2007c05e80ad0176039c108876307f1039e05d821303fa19341098481003e129416880d588020f1a05ec01f094a01e41df839b081201dc3b180310056120c14f80bd0c7501e60a5877900f2031610a81ff0432))) (q (ReplayFast.packedGroup 5 0x400580a3002600340088485000e12340348017096615a4296834900c9005e00f80f48023004430f400d8002004c006800b032a064c00880bf0ea2012c00b83550716063c01540178026005622881eb026e230404240118002002c251801103f2020402a85828023128c0fc819b0f3a008c0c98582801b160c000400b8f3a0002004c0130001001623e840b0952167c0f4801a8007037401d40018002173400140018012000c45e800102c6000c06d848d000e0004005800d00720012006c0290c1e01c41c580df0091002e001848d000e010c076881d001a0e2c001800100ee197c0058098801b121425e84f900f6013402985a0800b197c03b881c80070004001815f0009000e0018188800b000c00080050cda187a002c5d70a66128c1d484b7096a013c22780a10d3a1624299807f000a09fc435809c8017102443d8117066601042f8400982ce0002001c61f0002058c000866d075205640b4806b0cda013c1d4810b004203b4052829f04fe0022000c00b0002051c00680950b4202340db80070005003600586170c361244003839302a5002e000861e800703d41c580270005000630d800b014a0004251800d0216030c30e8011108e112425c86168023182430e80110bd9003e1ee800e8023122403c400f87ea2104476400d8266002e0c48001814a22b420e800102ba0004010800d115a1e6c1dc8155071611240b0800f00c600f43fd890b0ac208cc0f9837500160f4408781b70216152c2bb855b0a1e01440d6825e8017002c0db80cf099a14bc30a8011015217b2008c8790c31003e00081610f36003445683b902aa128c14f828700da003c07e83e308260092007c021115a112400581b70a9615dc2ad854d00a201d430e400d80021e6c1d280730f360e940108155053e0a1c0b0806d001a02bc00c400d853e00843dc879b08ba0a1c22d83a502aa128c1f3808f002e0c840078015024a0034096801d019d00361ad8639011600442fd400180021e6425186f70f3601f40ab802f00c6003401a81650ff500be3cd84a3000201f437b8799053e003613f80ed0216002604f84fa8003020c3bc80b305120a1c01088ad0f360e2c251821b08ba1fc400483b9019a00bc00b858b023a1de43f8855704fe03b4000833b0d2e042c264854f003a0172000c77904761fc41f68047000203b415c83eb07120cac0068347006500be0728091082a00dc40540098f36117405987790512155c010821b074a02bc004804700c2048401780f1001900be3cd845d050e0a243f880af074a08ac0c3802e8167020c14f4035806a1e6a005c48701650006085800b0b1221ac00040b38912) (q (ReplayFast.packedGroup 4 0x1e00280130a76042c42284b50942185c24580070d020f7413c8322800f1e1425d838b096a128430b8845002614ec085800701561a42003c4bb071612d42508617065a2114009853b0216077400080ab0bca09e405c865903ea126a002c0010bfa00040df86090486168430f80050c360ed420784bb09160a042248086800b1824002861d05021dd42c885170535001600081bf0c12187c12185a1093e12dc1d983ad0c2a185c24380a68007187c0868001800a000c0168000800b0004001858300b2064c00280968007001c253800103f2003400580090be6005420480bb016e011405681090022230c2c1865d0efe03fc0014015881207e40c9876f00bd004622480090002001c253800b001a02fc0fc85f30fd602ec05b8409008a004411a827f0c3e01a43d440118b0607e40d1877f0f8204fa006c007094e102400081f9001601bc0d080110b0600c409d800d014a068c05180090be6024c0848115118603040698609080a00fc065401180b60002006c001000e07e4005806f034202941dd8541039a070a003c0110002003405b858303f21e74058806709461504004800706d6093c04d40078b0602dc0fc879d0162019c003848b0146150425985690a5a015c127812e8023000400680b70b0607e43ce80b100ce128c0048014801b) (ReplayFast.packedGroup 2 0x2000c0044001800a004c2f680010c2e1e64005400191de001c22480010c3a1264233858c800300042d0800502ce186a003c009000e002e2d0800180020222004c005002617b2003c005096a128430b84bb07161e140098845000e190c320831f001d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14513 : (runProg 6 (evenMask 217) (s14513,get4 s14513 0) p14513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h94 h100 h114 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u22 := (R (R (R (R (R Z5061 u20 20) u36 36) u84 84) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100) u102 102)
  have u53 := (R (R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100) u117 117)
  have u56 := (R (R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100) u120 120)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have good : Claims4 f s14513 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1274 121),(R u80 Z2489 80),(R (R Z5100 u20 20) u84 84)⟩,⟨(R u71 Z367 71),(R u63 Z1560 63),(R u121 Z2963 121),(R (R Z5665 u36 36) u100 100)⟩,⟨Z576,(R u7 Z1990 7),Z3503,Z6988⟩,⟨(R u65 Z845 65),Z2237,Z3878,(R u65 Z845 65)⟩⟩,⟨⟨(R u1 Z38 1),(R u28 Z1349 28),(R (R u114 Z2610 114) u122 122),(R (R Z5149 u20 20) u84 84)⟩,⟨Z436,(R u1 Z1663 1),(R u121 Z3047 121),Z5794⟩,⟨(R Z649 u69 69),(R (R (R Z2077 u100 100) u102 102) u120 120),Z3645,Z7507⟩,⟨Z958,(R Z2267 u36 36),(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100),Z958⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u28 Z1398 28),Z2662,(R (R Z5356 u36 36) u100 100)⟩,⟨Z483,(R (R Z1760 u100 100) u102 102),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6818⟩,⟨(R u80 (R u71 Z736 71) 80),(R u121 Z2126 121),Z3739,(R Z7731 u55 55)⟩,⟨(R (R u22 Z1102 22) u54 54),Z2295,(R (R Z4839 u36 36) u100 100),(R (R u22 Z1102 22) u54 54)⟩⟩,⟨⟨(R u71 Z320 71),Z1484,(R (R Z2876 u120 120) u127 127),Z5486⟩,⟨Z525,(R u53 (R u38 Z1879 38) 53),Z3386,Z6895⟩,⟨(R u80 Z798 80),Z2194,Z3831,(R u80 Z798 80)⟩,⟨(R u71 Z1174 71),Z2428,Z4981,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u121 Z1280 121),(R u121 (R u114 Z2535 114) 121),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100)⟩,⟨Z387,Z1585,(R u62 (R u57 Z2972 57) 62),(R (R Z5678 u36 36) u100 100)⟩,⟨(R u80 Z585 80),(R u71 Z2010 71),Z3566,(R Z7036 u55 55)⟩,⟨(R u65 Z853 65),Z2241,Z3882,(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z65 65),Z1381,Z2633,(R (R Z5165 u20 20) u84 84)⟩,⟨Z456,(R u65 Z1694 65),(R u121 Z3060 121),Z6719⟩,⟨(R (R Z678 u16 16) u46 46),(R (R (R Z2082 u100 100) u102 102) u120 120),Z3675,Z7517⟩,⟨(R Z969 u67 67),Z2274,(R (R Z4761 u20 20) u84 84),(R Z969 u67 67)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R u28 Z1406 28),Z2666,Z5375⟩,⟨Z487,(R (R Z1788 u3 3) u36 36),Z3321,Z6869⟩,⟨(R u71 Z745 71),(R Z2159 u46 46),Z3762,(R Z7845 u55 55)⟩,⟨(R u7 Z1137 7),(R (R Z2319 u46 46) u61 61),Z4863,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1496 u94 94) u125 125),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z5590 u36 36) u100 100)⟩,⟨(R Z541 u67 67),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3425,Z6899⟩,⟨(R u80 Z804 80),Z2207,Z3859,(R u80 Z804 80)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2449,(R (R Z5073 u20 20) u84 84),(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1322,(R u121 Z2548 121),(R (R Z5122 u20 20) u84 84)⟩,⟨(R u65 Z418 65),(R Z1604 u127 127),(R u57 Z3021 57),(R (R Z5688 u36 36) u100 100)⟩,⟨(R Z620 u5 5),(R u71 Z2018 71),Z3609,Z7227⟩,⟨Z864,Z2246,Z3886,Z864⟩⟩,⟨⟨(R u65 Z69 65),Z1387,Z2651,Z5325⟩,⟨Z472,(R u65 Z1701 65),(R u28 Z3091 28),Z6726⟩,⟨Z705,(R u57 Z2095 57),Z3713,Z7628⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z2281,Z4790,(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u28 (R Z1415 u20 20) 28),(R (R (R Z2717 u84 84) u100 100) u120 120),Z5390⟩,⟨Z492,Z1805,Z3351,Z6885⟩,⟨(R u71 Z751 71),Z2171,Z3801,(R u71 Z751 71)⟩,⟨(R u71 Z1158 71),(R (R Z2344 u110 110) u125 125),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u62 (R u22 Z1509 22) 62),(R u57 Z2945 57),Z5615⟩,⟨(R u28 Z549 28),(R u38 Z1931 38),Z3443,Z6906⟩,⟨(R u80 Z808 80),Z2220,Z3863,(R u80 Z808 80)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z2453 u127 127),(R (R Z5079 u20 20) u84 84),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u114 Z2596 114),(R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z427 65),(R u28 Z1611 28),(R u63 (R u57 Z3031 57) 63),Z5761⟩,⟨Z635,(R u71 Z2023 71),Z3620,Z7283⟩,⟨(R (R Z938 u3 3) u20 20),Z2254,(R (R Z4752 u20 20) u84 84),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1391 u92 92),Z2657,Z5350⟩,⟨Z479,Z1712,(R (R Z3121 u92 92) u122 122),Z6760⟩,⟨(R u7 Z722 7),(R u121 Z2119 121),Z3733,Z7641⟩,⟨(R u22 Z1079 22),(R Z2290 u100 100),(R (R Z4826 u36 36) u100 100),(R u22 Z1079 22)⟩⟩,⟨⟨(R u7 Z306 7),Z1461,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5447 u36 36) u100 100)⟩,⟨(R Z515 u3 3),(R (R Z1815 u67 67) u100 100),Z3359,Z6890⟩,⟨(R u80 Z794 80),(R Z2186 u122 122),Z3826,(R u80 Z794 80)⟩,⟨(R u71 Z1167 71),Z2402,(R (R Z4940 u36 36) u100 100),(R u71 Z1167 71)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R u62 (R u22 Z1518 22) 62),(R u121 Z2956 121),Z5625⟩,⟨(R u28 Z560 28),Z1977,Z3458,Z6955⟩,⟨(R u1 Z817 1),Z2224,Z3874,(R u1 Z817 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5086 u20 20) u84 84),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1276 121),(R u80 Z2498 80),(R (R Z5102 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z368 71) 80),Z1574,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5670 u36 36) u100 100)⟩,⟨(R u80 Z577 80),(R u7 Z1992 7),Z3505,Z6990⟩,⟨(R u65 Z847 65),Z2238,Z3879,(R u65 Z847 65)⟩⟩,⟨⟨(R u1 Z39 1),Z1358,Z2613,(R (R Z5150 u20 20) u84 84)⟩,⟨Z440,(R u1 Z1672 1),(R u121 Z3048 121),Z6029⟩,⟨(R Z650 u69 69),(R (R Z2078 u100 100) u102 102),Z3647,Z7508⟩,⟨Z961,Z2269,(R (R Z4758 u20 20) u84 84),Z961⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u28 Z1400 28),Z2663,(R (R Z5358 u36 36) u100 100)⟩,⟨Z484,Z1765,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6838 u55 55)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u121 Z2128 121),Z3756,(R Z7732 u55 55)⟩,⟨Z1129,Z2310,(R (R Z4840 u36 36) u100 100),Z1129⟩⟩,⟨⟨(R u71 Z321 71),Z1485,(R (R Z2877 u117 117) u127 127),Z5492⟩,⟨Z529,Z1908,Z3388,Z6896⟩,⟨(R u80 Z800 80),Z2196,Z3833,(R u80 Z800 80)⟩,⟨(R u71 Z1175 71),Z2438,(R (R Z4993 u36 36) u100 100),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1288,(R u121 (R u114 Z2541 114) 121),(R (R Z5117 u20 20) u84 84)⟩,⟨(R u1 Z389 1),Z1591,Z3018,(R (R Z5680 u36 36) u100 100)⟩,⟨(R u80 Z590 80),(R u71 Z2012 71),Z3570,Z7049⟩,⟨(R u65 Z854 65),Z2242,Z3883,(R u65 Z854 65)⟩⟩,⟨⟨(R u65 Z66 65),Z1384,Z2643,(R (R Z5170 u20 20) u84 84)⟩,⟨Z459,(R u65 Z1695 65),(R Z3069 u127 127),Z6720⟩,⟨(R u80 Z679 80),Z2083,Z3677,Z7518⟩,⟨Z1023,Z2275,(R (R Z4763 u20 20) u84 84),Z1023⟩⟩,⟨⟨Z247,(R u28 Z1407 28),(R u56 Z2671 56),Z5377⟩,⟨Z488,(R (R Z1789 u3 3) u36 36),Z3322,Z6879⟩,⟨(R u71 Z746 71),(R Z2162 u46 46),Z3763,(R Z7848 u55 55)⟩,⟨(R u7 Z1141 7),(R (R Z2320 u46 46) u61 61),Z4871,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1497 u94 94) u125 125),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R Z5591 u36 36) u100 100)⟩,⟨(R Z543 u67 67),(R (R Z1923 u69 69) u117 117),Z3427,(R Z6900 u55 55)⟩,⟨(R u80 Z805 80),Z2212,Z3860,(R u80 Z805 80)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z2450 u127 127),(R (R Z5075 u20 20) u84 84),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u118 (R u114 Z2587 114) 118),(R (R Z5125 u20 20) u84 84)⟩,⟨(R u65 Z421 65),(R Z1605 u127 127),(R u57 Z3022 57),(R (R Z5691 u36 36) u100 100)⟩,⟨(R Z625 u5 5),(R u71 Z2019 71),Z3611,Z7266⟩,⟨(R u114 Z899 114),Z2248,(R (R Z4733 u20 20) u84 84),(R u114 Z899 114)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1388 u92 92),Z2652,(R (R Z5328 u36 36) u100 100)⟩,⟨Z473,(R u65 Z1703 65),(R Z3092 u64 64),(R Z6730 u55 55)⟩,⟨(R u7 Z716 7),(R u121 Z2112 121),Z3719,Z7635⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),Z2284,Z4792,(R (R (R Z1073 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R u28 (R Z1419 u20 20) 28),(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),Z5395⟩,⟨Z500,Z1808,Z3353,Z6887⟩,⟨(R u80 Z785 80),Z2177,Z3803,(R u80 Z785 80)⟩,⟨(R u71 Z1161 71),(R (R Z2345 u110 110) u125 125),(R (R Z4912 u20 20) u84 84),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z340 7),(R u62 Z1513 62),(R u57 Z2947 57),Z5617⟩,⟨(R u28 Z554 28),(R u38 Z1937 38),Z3445,Z6909⟩,⟨(R u80 Z809 80),Z2221,Z3866,(R u80 Z809 80)⟩,⟨Z1235,Z2459,(R (R Z5080 u20 20) u84 84),Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1341,(R u118 (R u114 Z2598 114) 118),(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z428 65),(R (R Z1630 u16 16) u64 64),(R u57 Z3033 57),Z5766⟩,⟨Z644,Z2024,Z3633,(R Z7291 u55 55)⟩,⟨(R (R Z940 u3 3) u20 20),Z2255,(R (R Z4753 u20 20) u84 84),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R Z1392 u92 92),Z2658,(R (R Z5353 u36 36) u100 100)⟩,⟨Z480,(R (R Z1736 u36 36) u50 50),(R (R (R Z3123 u92 92) u122 122) u128 128),Z6794⟩,⟨(R u7 Z723 7),(R u121 Z2121 121),Z3735,Z7683⟩,⟨(R u22 Z1082 22),(R Z2292 u100 100),Z4828,(R u22 Z1082 22)⟩⟩,⟨⟨(R u7 Z315 7),Z1464,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5452 u36 36) u100 100)⟩,⟨(R Z517 u3 3),(R (R Z1816 u67 67) u100 100),Z3382,Z6892⟩,⟨(R u80 Z795 80),(R (R Z2187 u110 110) u122 122),Z3827,(R u80 Z795 80)⟩,⟨(R u71 Z1169 71),(R u63 Z2404 63),Z4947,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u62 Z1519 62),(R u121 Z2957 121),Z5630⟩,⟨(R u28 Z562 28),(R u7 Z1981 7),Z3498,Z6957⟩,⟨(R u1 Z823 1),Z2230,Z3875,(R u1 Z823 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5089 u20 20) u84 84),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z1277 121),(R (R Z2501 u110 110) u128 128),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u80 (R u71 Z369 71) 80),Z1580,(R u62 (R u57 Z2966 57) 62),(R (R Z5672 u36 36) u100 100)⟩,⟨(R u80 Z579 80),(R u7 Z1995 7),Z3506,Z7027⟩,⟨(R u65 Z849 65),Z2239,Z3880,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1378,Z2623,(R (R Z5160 u20 20) u84 84)⟩,⟨Z452,(R u65 Z1689 65),(R u121 Z3058 121),Z6713⟩,⟨(R Z651 u69 69),(R (R (R Z2079 u100 100) u102 102) u120 120),Z3649,Z7510⟩,⟨(R (R Z964 u67 67) u84 84),Z2271,(R (R Z4759 u20 20) u84 84),(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R u28 Z1401 28),Z2664,(R (R Z5361 u36 36) u100 100)⟩,⟨Z485,Z1779,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),Z6857⟩,⟨(R u80 (R u71 Z740 71) 80),Z2131,Z3759,Z7792⟩,⟨(R u7 Z1132 7),(R (R Z2316 u46 46) u61 61),(R (R Z4842 u36 36) u100 100),(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z322 71),Z1487,(R u56 Z2897 56),(R (R Z5522 u36 36) u100 100)⟩,⟨Z535,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3390,Z6897⟩,⟨(R u80 Z801 80),Z2198,Z3854,(R u80 Z801 80)⟩,⟨Z1182,Z2440,(R (R Z4995 u36 36) u100 100),Z1182⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u28 Z1300 28),(R u121 (R u114 Z2542 114) 121),(R (R Z5118 u20 20) u84 84)⟩,⟨(R u1 Z398 1),Z1600,(R u63 (R u57 Z3019 57) 63),(R (R Z5682 u36 36) u100 100)⟩,⟨(R Z596 u92 92),(R u71 Z2013 71),Z3585,Z7203⟩,⟨(R u65 Z856 65),Z2243,Z3884,(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z67 65),Z1385,Z2645,(R (R Z5176 u20 20) u84 84)⟩,⟨Z469,(R u65 Z1698 65),Z3071,Z6723⟩,⟨(R u80 Z689 80),(R u57 Z2086 57),Z3708,Z7520⟩,⟨(R u53 (R u22 Z1032 22) 53),Z2278,(R (R Z4766 u20 20) u84 84),(R u53 (R u22 Z1032 22) 53)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R u28 Z1410 28),(R (R (R Z2690 u20 20) u36 36) u50 50),Z5380⟩,⟨Z489,(R (R Z1790 u3 3) u36 36),Z3326,(R Z6882 u55 55)⟩,⟨(R u71 Z748 71),Z2164,Z3799,(R Z7851 u55 55)⟩,⟨(R u7 Z1143 7),Z2336,Z4887,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1498 u94 94) u125 125),(R u57 Z2939 57),Z5608⟩,⟨(R Z545 u67 67),(R u38 Z1925 38),Z3428,Z6903⟩,⟨(R u80 Z806 80),Z2217,Z3861,(R u80 Z806 80)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z2451 u127 127),(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u114 Z2589 114),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z422 65),Z1606,(R u63 (R u57 Z3029 57) 63),Z5753⟩,⟨Z628,(R u71 Z2021 71),Z3613,Z7267⟩,⟨(R u114 Z910 114),Z2249,(R (R Z4739 u36 36) u100 100),(R u114 Z910 114)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1389 u92 92),Z2655,Z5333⟩,⟨Z476,(R u65 Z1704 65),(R (R (R Z3119 u92 92) u122 122) u128 128),Z6731⟩,⟨(R u7 Z719 7),(R u121 Z2115 121),Z3729,Z7638⟩,⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z2287,Z4794,(R (R (R Z1074 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1447,(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),Z5401⟩,⟨Z503,(R (R Z1813 u67 67) u100 100),Z3355,Z6888⟩,⟨(R u80 Z787 80),(R (R Z2183 u110 110) u122 122),Z3806,(R u80 Z787 80)⟩,⟨(R u71 Z1163 71),(R (R Z2346 u110 110) u125 125),Z4938,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z341 7),(R u62 (R u22 Z1515 22) 62),(R (R u57 Z2948 57) u61 61),Z5620⟩,⟨Z555,(R (R (R u38 Z1949 38) u46 46) u54 54),Z3446,Z6911⟩,⟨(R u80 Z810 80),Z2222,Z3868,(R u80 Z810 80)⟩,⟨(R u57 Z1239 57),(R (R Z2475 u46 46) u64 64),(R (R Z5081 u20 20) u84 84),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1346 28),(R u118 (R u114 Z2599 114) 118),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z430 65),(R u80 Z1640 80),(R u57 Z3034 57),Z5772⟩,⟨(R Z646 u69 69),Z2030,Z3642,(R Z7396 u55 55)⟩,⟨(R (R Z942 u3 3) u20 20),Z2258,(R (R Z4754 u20 20) u84 84),(R (R Z942 u3 3) u20 20)⟩⟩,⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z1393,Z2660,(R (R Z5354 u36 36) u100 100)⟩,⟨Z481,(R u114 Z1746 114),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6795⟩,⟨(R u7 Z725 7),(R u121 Z2123 121),Z3737,Z7728⟩,⟨(R u22 Z1088 22),(R Z2293 u100 100),Z4829,(R u22 Z1088 22)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1469 u61 61),(R (R (R Z2873 u117 117) u120 120) u127 127),Z5465⟩,⟨(R Z518 u3 3),(R Z1817 u67 67),Z3384,Z6893⟩,⟨(R u80 Z796 80),(R (R Z2188 u110 110) u122 122),Z3829,(R u80 Z796 80)⟩,⟨(R u71 Z1171 71),(R u63 Z2407 63),(R (R Z4954 u36 36) u100 100),(R u71 Z1171 71)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R u62 (R u22 Z1520 22) 62),(R u121 Z2961 121),Z5636⟩,⟨(R u28 Z566 28),(R u7 Z1984 7),Z3500,Z6978⟩,⟨(R u65 Z840 65),Z2233,Z3876,(R u65 Z840 65)⟩,⟨(R u121 Z1270 121),Z2485,(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1279 121),(R u57 (R u53 Z2518 53) 57),(R (R Z5108 u20 20) u84 84)⟩,⟨(R u71 Z370 71),Z1584,(R u62 (R u57 Z2971 57) 62),(R (R Z5673 u36 36) u100 100)⟩,⟨(R u80 Z583 80),(R u71 Z2007 71),Z3531,Z7032⟩,⟨(R u65 Z851 65),Z2240,Z3881,(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z64 65),Z1379,Z2629,(R (R Z5163 u20 20) u84 84)⟩,⟨Z453,(R u65 Z1692 65),(R u121 Z3059 121),Z6717⟩,⟨Z652,(R (R Z2081 u100 100) u120 120),Z3651,Z7514⟩,⟨(R (R Z966 u67 67) u84 84),Z2272,(R (R Z4760 u20 20) u84 84),(R (R Z966 u67 67) u84 84)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R u28 Z1404 28),Z2665,Z5374⟩,⟨Z486,(R (R Z1787 u3 3) u36 36),Z3318,Z6858⟩,⟨(R u71 Z742 71),(R Z2157 u46 46),Z3760,(R Z7817 u55 55)⟩,⟨(R u7 Z1135 7),(R (R Z2318 u46 46) u61 61),(R (R Z4847 u36 36) u100 100),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1495 u94 94) u125 125),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z5525 u36 36) u100 100)⟩,⟨(R Z540 u67 67),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3422,Z6898⟩,⟨(R u80 Z803 80),Z2200,Z3858,(R u80 Z803 80)⟩,⟨(R u56 (R u22 Z1197 22) 56),(R Z2448 u127 127),Z5016,(R u56 (R u22 Z1197 22) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1313,(R u121 Z2547 121),(R (R Z5120 u20 20) u84 84)⟩,⟨(R u65 Z415 65),(R Z1603 u127 127),(R u57 Z3020 57),(R (R Z5685 u36 36) u100 100)⟩,⟨Z599,(R u71 Z2016 71),Z3589,Z7204⟩,⟨Z859,Z2245,Z3885,Z859⟩⟩,⟨⟨(R u65 Z68 65),Z1386,Z2646,(R (R Z5315 u36 36) u100 100)⟩,⟨Z470,(R u65 Z1700 65),(R u28 Z3080 28),Z6725⟩,⟨(R (R Z703 u94 94) u110 110),(R u57 Z2089 57),Z3710,(R Z7565 u55 55)⟩,⟨(R (R Z1070 u69 69) u86 86),Z2280,(R (R Z4787 u36 36) u100 100),(R (R Z1070 u69 69) u86 86)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R u28 Z1413 28),(R u114 Z2694 114),Z5383⟩,⟨Z490,(R Z1791 u3 3),Z3335,Z6884⟩,⟨(R u71 Z749 71),Z2166,Z3800,(R u71 Z749 71)⟩,⟨(R u7 Z1146 7),(R (R Z2342 u110 110) u125 125),(R (R Z4907 u20 20) u84 84),(R u7 Z1146 7)⟩⟩,⟨⟨Z334,(R Z1499 u125 125),(R u57 Z2940 57),Z5609⟩,⟨Z546,(R u38 Z1928 38),Z3430,Z6905⟩,⟨(R u80 Z807 80),Z2219,Z3862,(R u80 Z807 80)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2452 u127 127),(R (R Z5078 u20 20) u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1339 u94 94) u122 122),(R u118 (R u114 Z2593 114) 118),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z424 65),(R u28 Z1607 28),(R u63 (R u57 Z3030 57) 63),Z5754⟩,⟨Z631,(R u71 Z2022 71),Z3619,Z7278⟩,⟨(R (R Z911 u84 84) u86 86),Z2252,Z4746,(R (R Z911 u84 84) u86 86)⟩⟩,⟨⟨Z87,(R Z1390 u92 92),Z2656,(R (R Z5340 u36 36) u100 100)⟩,⟨Z478,Z1706,(R (R (R Z3120 u92 92) u122 122) u128 128),Z6744⟩,⟨(R u7 Z720 7),(R u121 Z2117 121),Z3732,Z7639⟩,⟨(R u22 Z1077 22),(R Z2289 u100 100),Z4806,(R u22 Z1077 22)⟩⟩,⟨⟨(R u7 Z304 7),Z1455,(R (R (R (R u53 Z2743 53) u54 54) u55 55) u61 61),Z5424⟩,⟨(R Z514 u3 3),(R (R Z1814 u67 67) u100 100),Z3357,Z6889⟩,⟨(R u80 Z790 80),(R (R Z2185 u110 110) u122 122),Z3823,(R u80 Z790 80)⟩,⟨(R u71 Z1165 71),Z2401,Z4939,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u62 Z1516 62),(R u121 Z2955 121),Z5623⟩,⟨(R u28 Z556 28),(R (R (R u38 Z1950 38) u46 46) u54 54),Z3447,Z6912⟩,⟨(R u1 Z814 1),Z2223,Z3873,(R u1 Z814 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5083 u20 20) u84 84),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u28 Z1347 28),(R u118 (R u114 Z2605 114) 118),(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100)⟩,⟨(R u65 Z431 65),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z3046 121),Z5791⟩,⟨(R Z647 u69 69),(R u56 (R u38 Z2044 38) 56),Z3644,Z7504⟩,⟨(R Z943 u3 3),Z2261,(R (R Z4755 u20 20) u84 84),(R Z943 u3 3)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R u28 Z1397 28),Z2661,(R (R Z5355 u36 36) u100 100)⟩,⟨Z482,(R u114 Z1758 114),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z6805 u55 55)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u121 Z2125 121),Z3738,(R Z7729 u55 55)⟩,⟨(R (R u22 Z1101 22) u54 54),(R Z2294 u100 100),Z4836,(R (R u22 Z1101 22) u54 54)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1472 u61 61),(R (R (R Z2875 u117 117) u120 120) u127 127),Z5466⟩,⟨(R Z519 u3 3),Z1871,Z3385,Z6894⟩,⟨(R u80 Z797 80),Z2189,Z3830,(R u80 Z797 80)⟩,⟨(R u71 Z1172 71),(R u63 Z2413 63),(R (R Z4979 u36 36) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1553,(R u121 Z2962 121),(R (R Z5663 u36 36) u100 100)⟩,⟨(R u80 Z573 80),(R u7 Z1986 7),Z3501,Z6980⟩,⟨(R u65 Z843 65),Z2236,Z3877,(R u65 Z843 65)⟩,⟨(R u121 Z1271 121),(R u80 Z2487 80),(R (R Z5094 u20 20) u84 84),(R u121 Z1271 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14513 ok14513)
