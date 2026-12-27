import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s38573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 792710505600253964) (lf 90117)) (node (lf 15369412741) (lf 131954281152576) (lf 15369412741) (lf 15369412741)) (node (lf 130305886871749) (lf 9150666019036560490540) (lf 130305886871749) (lf 130305886871749)) (node (lf 129207851638955) (lf 1080992560946430042) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 106507) (lf 16644104312) (lf 7453367395972985421850) (lf 106507)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 954865381624414266) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 1103490770289606676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879587985) (lf 139647305891912) (lf 7453367404769078444074) (lf 11879587985)) (node (lf 8120606761) (lf 9150611967044938924060) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701855) (lf 9372026958916594040896) (lf 69825498701855) (lf 69825498701855)) (node (lf 210015244697710) (lf 1130525565549002822) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 88521223348365) (lf 139648446742556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276495052932) (lf 1116985074618417192) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029808136231) (lf 8634112166567665778764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457325) (lf 7453277314084833198088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3252619) (lf 8191327223218675843084) (lf 1138823)) (node (lf 57727649128487) (lf 13690945612) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989319) (lf 1144013269854912564) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 8855491123045232099428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049477) (lf 1053928084040663068) (lf 7305793446681575456800) (lf 95118293049477)) (node (lf 62126769446953) (lf 7527082315773431414812) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 9372026955618059157562) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 1130500273828397082) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 117656804606038) (lf 7305793455477668479024) (lf 46732801187861)) (node (lf 17114341563) (lf 9150359772062875484200) (lf 17114341563) (lf 17114341563)) (node (lf 1144037465621446814) (lf 1117010363385823304) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761))) (node (node (lf 14966595743) (lf 139649252048936) (lf 14966595743) (lf 14966595743)) (node (lf 1035941177349128326) (lf 9372026945722454507560) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 8634085149367948017748) (lf 1908841) (lf 1908841)) (node (lf 3326265) (lf 8560181037701221892104) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4630618117) (lf 1105931) (lf 7305793440084505690132) (lf 4630618117)) (node (lf 58827831894059) (lf 123159664394326) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 9371900851529957670964) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1130488177992351752) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044590002182) (lf 1080956278874701864) (lf 999892582073188390) (lf 81605370723245044590002182)) (node (lf 106114751733905) (lf 1053928081825792028) (lf 106114751733905) (lf 106114751733905)) (node (lf 66526426865737) (lf 8633995066380284166208) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147495) (lf 1130531060557086752) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252017190627065862) (lf 136348770959450) (lf 8781695110963702595632) (lf 1252017190627065862)) (node (lf 4765294659) (lf 7822284270745919422504) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1117018059967332424) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 7305586267904576503816) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 12080185396) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 1080958476085690412) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 9372062998708729348180) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244363) (lf 5903624713299868942348) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1071939182068891670) (lf 1122439)) (node (lf 1417261) (lf 128657893703776) (lf 1417261) (lf 1417261)) (node (lf 963886882651390098) (lf 8855473082258443518004) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8855513644349823500462) (lf 1130488178260787212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 918839886428602432) (lf 111056043720742) (lf 1187857)) (node (lf 12148170899) (lf 9150539909450900865052) (lf 12148170899) (lf 12148170899)) (node (lf 12765570287405265141786) (lf 1008911876090445888) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121032793) (lf 138000118448170) (lf 8121032793) (lf 8121032793))) (node (node (lf 102815008792731) (lf 1144050654123114616) (lf 8191327255104513048646) (lf 102815008792731)) (node (lf 46734412161093) (lf 1116985074618269736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603338648727339076) (lf 9371900864724097204300) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277089) (lf 891787497707978760) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 12482986042) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 9150548925446248644652) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465828) (lf 9372062999808240975958) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178845) (lf 7453178237092054122508) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 8560172032700990390284) (lf 155659)) (node (lf 1026919682362589316) (lf 14227767368) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 112713499443340) (lf 8264979113515059462196) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224435015574619766954) (lf 1144046255204073562) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1155211) (lf 756690508633669660) (lf 7969903251635556663322) (lf 1155211)) (node (lf 7449468967) (lf 756690504137375772) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 963872580879171642) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124957360) (lf 1103500665894404116) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1812127763) (lf 1053954472319729740) (lf 891806190077001770) (lf 1812127763)) (node (lf 171531867521064) (lf 9150620974244193681436) (lf 171531867521064) (lf 171531867521064)) (node (lf 69825364418639) (lf 1008918473160097864) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114718431) (lf 138002265931850) (lf 17114718431) (lf 17114718431))) (node (node (lf 86321998758028) (lf 105564391079976) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 9150593959243499175976) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643271) (lf 8855401042256591503444) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244337) (lf 8781442887394336833544) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3449251) (lf 7231817312605183361044) (lf 1204363)) (node (lf 3288670217) (lf 136353133035596) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 8265060178308352278580) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 9150639029324633423974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7526974222789667537028) (lf 774711497837576199) (lf 7453376406470775062560) (lf 7526974222789667537028)) (node (lf 91882494649641645491159056) (lf 7822257242551085383708) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061571222) (lf 963875879145504832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056403) (lf 1130514567479771162) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670547) (lf 1080981567642140758) (lf 7969885249331675054128) (lf 117108525670547)) (node (lf 1532079) (lf 8264952085320225423400) (lf 1532079) (lf 1532079)) (node (lf 1843297) (lf 128649974726728) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 7231754255613330292744) (lf 3293449) (lf 3293449))) (node (node (lf 1302679) (lf 112161729380396) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 7896017206044386557996) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 8855464092651374805076) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408193) (lf 8560199052099731406856) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 11275395112) (lf 909808493958610964) (lf 1122437)) (node (lf 102816082665643) (lf 131955757547606) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901283135817486237712) (lf 1008905279020679220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 1130500272620437512) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 1116987274648551468) (lf 909823886718533670) (lf 1433745)) (node (lf 7084346957107568115856) (lf 918820091930968092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 136904298930391) (lf 8265096213702441074752) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 138001997414438) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 1117018060974129252) (lf 909834882237677636) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 8855301938875533361192) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1144040757645852744) (lf 15772459235) (lf 15772459235)) (node (lf 3211543) (lf 5903651732698609958920) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 12080332852) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333810761) (lf 9150503889449974857772) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 1080981565830021206) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 7231790286609372577804) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061023700435124228) (lf 1106010) (lf 6272613645666841002010) (lf 9740061023700435124228)) (node (lf 164929965760524) (lf 126459138850916) (lf 164929965760524) (lf 164929965760524)) (node (lf 5704818709) (lf 9150449853951027707962) (lf 5704818709) (lf 5704818709)) (node (lf 1974385) (lf 1130500272888872972) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 1116998269764829248) (lf 1071967769371164710) (lf 5435957261)) (node (lf 12550824099) (lf 9150548916650155622428) (lf 12550824099) (lf 12550824099)) (node (lf 745501) (lf 1116998268757950528) (lf 745501) (lf 745501)) (node (lf 136905708437736) (lf 1130512369932877872) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 837756402579759242) (lf 105563585773596) (lf 8560262138778398425162) (lf 837756402579759242)) (node (lf 55531042086981) (lf 8412634124301227360296) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676963) (lf 1035940071327088716) (lf 15906676963) (lf 15906676963)) (node (lf 3227943) (lf 1044909887320277000) (lf 3227943) (lf 3227943))) (node (node (lf 12148121763) (lf 131953878499386) (lf 12148121763) (lf 12148121763)) (node (lf 927853687049044106) (lf 1053936877918961708) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117024664621465768) (lf 1080987063388209242) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3375473) (lf 8191246158425383026700) (lf 548883)) (node (lf 10846892702916925472774) (lf 15301640264) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 9371810779537410097204) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 8855473106447699329120) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 85771235688476) (lf 1044919782925271066) (lf 1155085)) (node (lf 1433771) (lf 8264898035527627112476) (lf 1433771) (lf 1433771)) (node (lf 122610110881943) (lf 1053944574500356154) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 1130496975025029142) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 963886877818667092) (lf 7969903260431649685546) (lf 14161191059)) (node (lf 1414162721943142426) (lf 9150666010240467468316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 1008922871206674504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3252619) (lf 138003608223824) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 117659019165736) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 9150611973642008690728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 1026937269984641108) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391797) (lf 7969876220142187741192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3416479) (lf 6272613642368306118676) (lf 1597587)) (node (lf 15637815465) (lf 123159530176596) (lf 15637815465) (lf 15637815465)) (node (lf 16040845519) (lf 7896161325630509187124) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324271) (lf 9150666053121420951658) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253969) (lf 92368305455144) (lf 8191264183819008819232) (lf 253969)) (node (lf 132503030849705) (lf 7527136358968959959068) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287348821) (lf 1035933474257174592) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 137999447015456) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 125353654517850) (lf 8560199074089963962416) (lf 117110136348821)) (node (lf 2089119) (lf 9150395800859894513704) (lf 2089119) (lf 2089119)) (node (lf 6510223393) (lf 1035951066443415624) (lf 6510223393) (lf 6510223393)) (node (lf 3244301) (lf 7969624018563054534664) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 123156845821996) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 7822284272944942678060) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 8855473099850629562452) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 1044909887320621064) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 7453205264187376533526) (lf 13221601413)) (node (lf 102816082649251) (lf 15301640282) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 1080962874132348980) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 1130514566271811592) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695883) (lf 954862086109429812) (lf 909834881834975270) (lf 1695883)) (node (lf 8855301943827497287824) (lf 8633995046589074866204) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867454570708) (lf 9150539929242110165056) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2040055) (lf 138003608223782) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 8560262135479863541828) (lf 1269787)) (node (lf 14161600707) (lf 954855485617012776) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1117024657037197384) (lf 15504007363) (lf 15504007363)) (node (lf 3162395) (lf 7969687068957837836296) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079184) (lf 128654940913716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 8412670155297269645356) (lf 1663051) (lf 1663051)) (node (lf 128108608659625) (lf 8855446079352376918102) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342673) (lf 7969660049559096819724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152083120300038) (lf 15301927012) (lf 7969714100451206758426) (lf 9740205152083120300038)) (node (lf 15906218155) (lf 139653278580836) (lf 15906218155) (lf 15906218155)) (node (lf 119311307415701) (lf 102260621770810) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 137998105182220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 116557561364552) (lf 130849266335782) (lf 3288604689)) (node (lf 169328347856916) (lf 1080949679992815644) (lf 169328347856916) (lf 169328347856916)) (node (lf 696397) (lf 9371954901322555981888) (lf 696397) (lf 696397)) (node (lf 2089211) (lf 1130525564072607792) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 117658213859356) (lf 1071984262045827152) (lf 18143888236565)) (node (lf 125908377182403) (lf 8412670153098246389800) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 1144026463994593356) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 7305676339897124077576) (lf 3162411) (lf 3162411))) (node (node (lf 11611218053) (lf 112163071557696) (lf 11611218053) (lf 11611218053)) (node (lf 1053955576127045770) (lf 9150593961442522431532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545429098570) (lf 1053967664244621402) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 882782497342275596) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8191264172823892541452) (lf 1138821)) (node (lf 10847144907794593103878) (lf 16643981384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 1008905279020531764) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 9372026976508780085344) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 1008892084880637959) (lf 8781695098869074690074) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 774704902646890524) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 8855473085556978401338) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 1130534358420930582) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 1080980467862077524) (lf 1044928579018293290) (lf 12013756563)) (node (lf 1126002723126591642) (lf 774711500924616744) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862863) (lf 1144030862041055304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 1103509466550960216) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 126455112319016) (lf 6375596055) (lf 6375596055)) (node (lf 127007486173379) (lf 9371981909726180720680) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999238) (lf 1117009263874228308) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3211577) (lf 7453376393276635529224) (lf 3211577) (lf 3211577)))) (node (node (node (lf 872488965) (lf 3441023) (lf 7969714097152671875092) (lf 872488965)) (node (lf 1400875) (lf 131955623329876) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 8486457135990288580660) (lf 62127843434569) (lf 62127843434569)) (node (lf 110620845065368920025317422) (lf 1130480481410842632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253959) (lf 1026913083346157608) (lf 8560262115688654241824) (lf 253959)) (node (lf 132503030833321) (lf 918820090991411228) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769431) (lf 1144019866924679232) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007253) (lf 1103492970118201376) (lf 2007253) (lf 2007253))) (node (node (lf 954862087519248530) (lf 131950455947354) (lf 1071953475720052784) (lf 954862087519248530)) (node (lf 175926222913568) (lf 8486340035802906968104) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062240) (lf 1144037459110920264) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211535) (lf 7305577260705321746440) (lf 3211535) (lf 3211535))) (node (node (lf 10625756967207516225552) (lf 136350985551916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 9371810775139363586092) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454227529) (lf 9150639019429028773972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293511) (lf 8781623031379431981064) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 12886040640) (lf 7969885235038023893014) (lf 73735)) (node (lf 8633859947400709554314) (lf 16643981402) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916739) (lf 8486511179185817124916) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485231) (lf 1130531058946473992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433759) (lf 864793392365174842) (lf 909835981346619430) (lf 1433759)) (node (lf 3959840787) (lf 954848888949997596) (lf 3959840787) (lf 3959840787)) (node (lf 6376087627) (lf 8634040102376557953088) (lf 6376087627) (lf 6376087627)) (node (lf 16577781975) (lf 1130511270018580522) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 1117021359777448042) (lf 8781560015069509140550) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 1026913080728682536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 8412670172889455689804) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326235) (lf 720650712538939400) (lf 3326235) (lf 3326235))) (node (node (lf 1400995) (lf 105565599039546) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 9150539918246993887276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 9371981935014948159574) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408215) (lf 7453160222693544607756) (lf 3408215) (lf 3408215)))) (node (node (node (lf 92368171745412) (lf 15436177510) (lf 84667764359194) (lf 92368171745412)) (node (lf 15906218125) (lf 139653412798566) (lf 15906218125) (lf 15906218125)) (node (lf 1098995421161226388) (lf 8486421110491804434490) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1657386792259289136) (lf 1130491477332590612) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10805715085) (lf 126452897726536) (lf 1071984262045827110) (lf 10805715085)) (node (lf 2023575) (lf 8634085118581622439964) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 8855491103254022799424) (lf 1826911) (lf 1826911)) (node (lf 2007277) (lf 1130525565414785092) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 1008898681950912552) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 8855446073854818779212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 8560054936911655288840) (lf 3309867) (lf 3309867))) (node (node (lf 15369314437) (lf 123158187999296) (lf 15369314437) (lf 15369314437)) (node (lf 44535388921869) (lf 9371981911925203976236) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245347) (lf 1053968763756265562) (lf 131407546245347) (lf 131407546245347)) (node (lf 3408231) (lf 7231889365801174908940) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 8781442889593360089100) (lf 155653)) (node (lf 810742502202294404) (lf 136352327729216) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 112713566560397) (lf 9372026947921477763116) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234498250) (lf 1117021358502264922) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 221195) (lf 16644137080) (lf 7453376403172240179226) (lf 221195)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 8265096210403906191418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 1103492969312894996) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 954875280517398604) (lf 882798990822244394) (lf 1204243)) (node (lf 8120705065) (lf 9371972895929856196636) (lf 8120705065) (lf 8120705065)) (node (lf 69825364451415) (lf 9372062987713613070400) (lf 69825364451415) (lf 69825364451415)) (node (lf 210015244697694) (lf 1130531063107223622) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 720662262378037388) (lf 94569274638376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 1144006672785293352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 963886874530332756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 792708306576998408) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204359) (lf 3375481) (lf 8560262104693537964044) (lf 1204359)) (node (lf 2751782921) (lf 123158993305676) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 7822338320538517733428) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 9150639028225121796196) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 1080949681804935196) (lf 7453367399271520305184) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 7822230220953321111580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068439) (lf 9372062984415078187066) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023635) (lf 1130511268944838682) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 117657073041494) (lf 882802289357127728) (lf 10182836931262867980292)) (node (lf 1581231) (lf 9371720700947792756776) (lf 1581231) (lf 1581231)) (node (lf 1144037465621381278) (lf 1144031961552699464) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211529) (lf 5460866824533992112136) (lf 3211529) (lf 3211529))) (node (node (lf 10671579287) (lf 98967589650476) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575395639430) (lf 9372062974519473537064) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243941) (lf 8855446078252865290324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 909801896888844296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 9060286475) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 125358687682646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 963869282344288308) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 1130491476527284232) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187979) (lf 864785695783780396) (lf 1044928579017981990) (lf 1187979)) (node (lf 132504104607913) (lf 1116978477548503068) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769417) (lf 9150503900445091135552) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 1130534359092019232) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 1080987065200279648) (lf 891820483728162884) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 7896071247040891846696) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1053968763756265544) (lf 7181475939) (lf 7181475939)) (node (lf 3178773) (lf 7453160220494521352200) (lf 3178773) (lf 3178773))) (node (node (lf 106113677893777) (lf 112162266251316) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745221) (lf 1116987273641525292) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1008923970718351446) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 666609713215078412) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 14228217940) (lf 8191327228716233981974) (lf 1237127)) (node (lf 26941055131661) (lf 131956428636256) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 9150666023434607001652) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 1130491476795719692) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1140957193) (lf 105562176700480) (lf 972888576092618790) (lf 1140957193)) (node (lf 1532083) (lf 9371900838335818137628) (lf 1532083) (lf 1532083)) (node (lf 794715) (lf 1026926274868363328) (lf 794715) (lf 794715)) (node (lf 1693419988264484952) (lf 1130525563669954602) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 102814874558611) (lf 92369446043676) (lf 8560262136579375169606) (lf 102814874558611)) (node (lf 55530505183301) (lf 1144006672785145896) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542276) (lf 8855401037858544992332) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293473) (lf 909801896485896200) (lf 3293473) (lf 3293473))) (node (node (lf 11611218083) (lf 123157785346106) (lf 11611218083) (lf 11611218083)) (node (lf 129206375243971) (lf 1008900880974168108) (lf 129206375243971) (lf 129206375243971)) (node (lf 9150666052579048063144) (lf 1026943867054456922) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277151) (lf 7969687071156861091852) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 8781532961585907662860) (lf 286731)) (node (lf 1026919682631024772) (lf 14362001480) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 129756131049612) (lf 7527136372163099492404) (lf 129756131049612) (lf 129756131049612)) (node (lf 9224444022773874507946) (lf 1144050653250650202) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1269899) (lf 774704907143184412) (lf 8191264180520473935898) (lf 1269899)) (node (lf 11879702699) (lf 7527028272577902870556) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 1008908577555562554) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506990739632) (lf 1130522263658627092) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10134659219) (lf 1080976070084001868) (lf 8560181056392919564330) (lf 10134659219)) (node (lf 1531963) (lf 8855491083462813499420) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 1117004865827602504) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443678942) (lf 1130525565817438282) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87971467526284) (lf 11274879016) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687899719) (lf 9371954888128416448552) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 9150548947436481200212) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309873) (lf 7305793433487435923464) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3473785) (lf 7305604288900155785236) (lf 1335435)) (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 16040714443) (lf 8633995059783214399540) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324327) (lf 9150666050922397696102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 774711504212951080) (lf 891800692518862880) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 837755298638151708) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076770979996205891734) (lf 105559156654144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056371) (lf 137999044706330) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 1117010364661170262) (lf 909823887121399856) (lf 117110136283283)) (node (lf 1532063) (lf 8486313014205142695976) (lf 1532063) (lf 1532063)) (node (lf 53332690018385) (lf 131948912263240) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 7305541231908302716936) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 9150395803058917769260) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 9150611997831264501844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 8781559980984648679432) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 11275427880) (lf 8560262109091584475156) (lf 13221568645)) (node (lf 129204361732267) (lf 136353804124246) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 1026919677798596660) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192058031) (lf 1130511267736879112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695889) (lf 864790093830291508) (lf 1044931877552914470) (lf 1695889)) (node (lf 8855301943827497320616) (lf 8265060165114212745244) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 136904298930389) (lf 8412670166292385923136) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114800375) (lf 134703730999334) (lf 17114800375) (lf 17114800375))) (node (node (lf 14429642899) (lf 1117018061242564708) (lf 8560199085085080240196) (lf 14429642899)) (node (lf 14161584323) (lf 9150449844055423057960) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1080992560946430024) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 6272586614173472079880) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 123157382692916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852041) (lf 7896161321232462676012) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807751488355205353373736) (lf 1117010363385856086) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211601) (lf 7305577262904345001996) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 1138778) (lf 7231844337501482516506) (lf 9740205138888510980100)) (node (lf 11879686315) (lf 128658162139236) (lf 11879686315) (lf 11879686315)) (node (lf 12544182333624451366932) (lf 9371810782835944980538) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 62129856913489) (lf 1130512367516958732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 112155286896647) (lf 118753162035238) (lf 2214731785)) (node (lf 12550824083) (lf 1008892084881145884) (lf 12550824083) (lf 12550824083)) (node (lf 794709) (lf 1144019866924826688) (lf 794709) (lf 794709)) (node (lf 136905708437720) (lf 1130514568956166192) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 837755303000948874) (lf 10469572636) (lf 999917870841004112) (lf 837755303000948874)) (node (lf 97926681079912863791333380) (lf 9150503887250951602216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 1053954470105006156) (lf 15369789637) (lf 15369789637)) (node (lf 3260711) (lf 1071931485487153160) (lf 3260711) (lf 3260711))) (node (node (lf 15369347235) (lf 136351925076026) (lf 15369347235) (lf 15369347235)) (node (lf 8634004080183119200394) (lf 1116987273641672748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449384) (lf 1117015860944044122) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375461) (lf 7453205258689818394636) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 8781541968785162420236) (lf 548899)) (node (lf 88859811084653856798556166) (lf 15435874376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 918833285130944564) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 9371981940512506298464) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 918820090991050759) (lf 1071941381092147226) (lf 42334217805837)) (node (lf 16040452267) (lf 8486258964412544385052) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 1116994970223067194) (lf 135804250415303) (lf 135804250415303)) (node (lf 679987) (lf 1130500273559961622) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 116557561413716) (lf 8191264189316566958122) (lf 10403111059)) (node (lf 12550824107) (lf 9372062967922403770396) (lf 12550824107) (lf 12550824107)) (node (lf 123710025162959) (lf 1035944469373550664) (lf 123710025162959) (lf 123710025162959)) (node (lf 3285391) (lf 138004279394384) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 11275026472) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768226848774) (lf 8634112146776456478760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1035944469373599828) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473717) (lf 8191237149027105013768) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3359103) (lf 7231844334202947633172) (lf 1597603)) (node (lf 15637749897) (lf 125358553464916) (lf 15637749897) (lf 15637749897)) (node (lf 1071978770998051014) (lf 954862083089530932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69826438291535) (lf 9372026982006338224234) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385041) (lf 918826692289069096) (lf 8560199065293870940192) (lf 385041)) (node (lf 132504104607919) (lf 7822284264148849655836) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 1053947873035092032) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056518695862450) (lf 1130496975696117792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283269) (lf 126453166162010) (lf 8781560002974881234992) (lf 117110136283269)) (node (lf 1144019870952046750) (lf 9371756729744811786280) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 53332287299617) (lf 1053965465221333064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260685) (lf 5682263782215928414216) (lf 3260685) (lf 3260685))) (node (node (lf 10625612834976808796176) (lf 125355869110316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874311) (lf 7896071249239915102252) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 9150621005030519259220) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162439) (lf 1071931485487497224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 12080734260) (lf 909809593067290646) (lf 1220741)) (node (lf 129204361715875) (lf 15435874394) (lf 129204361715875) (lf 129204361715875)) (node (lf 6107603027) (lf 1116991671688183860) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994831) (lf 137997836746760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302663) (lf 98965106933812) (lf 107757508788262) (lf 1302663)) (node (lf 8855301943827363070096) (lf 8855355975473992138780) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136354006221012) (lf 9371900858127027437632) (lf 136354006221012) (lf 136354006221012)) (node (lf 17114783975) (lf 138004279394342) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 1080992560946429959) (lf 8781695121958818873412) (lf 50031738724379)) (node (lf 15235342531) (lf 963862685005971496) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1144046255204073544) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 7231844327605877866504) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453062800) (lf 131953475846196) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 8486457131592242069548) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 9150593984532266614870) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473749) (lf 8191020978444014092300) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756683911430455428) (lf 15301959780) (lf 765696601867206682) (lf 756683911430455428)) (node (lf 11879686285) (lf 128658296356966) (lf 11879686285) (lf 11879686285)) (node (lf 1098997070630109380) (lf 1053944574500208698) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1657386792662138960) (lf 1130525561656688652) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5436088337) (lf 9060433992) (lf 999917870841004070) (lf 5436088337)) (node (lf 12148170901) (lf 1116978477548650524) (lf 12148170901) (lf 12148170901)) (node (lf 696349) (lf 8634112159970596012096) (lf 696349) (lf 696349)) (node (lf 2056427) (lf 1130531061630828592) (lf 2056427) (lf 2056427))) (node (node (lf 18143888236557) (lf 10469720092) (lf 8560289168072744091736) (lf 18143888236557)) (node (lf 125908377247941) (lf 9150539916047970631720) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229124) (lf 8412724216084984234060) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195179) (lf 7453250292487068925960) (lf 3195179) (lf 3195179))) (node (node (lf 15369347241) (lf 116561118134336) (lf 15369347241) (lf 15369347241)) (node (lf 1679437) (lf 8634112148975479734316) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 1080989262411497562) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 909804095509151756) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 8560199054298754662412) (lf 1204357)) (node (lf 1384489) (lf 17046683720) (lf 1384489) (lf 1384489)) (node (lf 5302214727) (lf 1035926877187407924) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 9372063005305799114848) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 1026906486007955484) (lf 909815090625429536) (lf 95118293082253)) (node (lf 62125695672361) (lf 7527046286976412385308) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631447) (lf 9371981919621785370682) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007267) (lf 1130491477735243802) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1080980468130512980) (lf 1071950177185169450) (lf 14161240211)) (node (lf 1581243) (lf 8486276985408123666472) (lf 1581243) (lf 1581243)) (node (lf 140202699579599) (lf 117653784674376) (lf 140202699579599) (lf 140202699579599)) (node (lf 3449251) (lf 1130531064315183192) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 8855491090059883266088) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108013067185963206) (lf 1144030862041104468) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3227961) (lf 891787498379329544) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 909808493555662868) (lf 1409359877)) (node (lf 32438747504683) (lf 136353669906516) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 8634031088580233429044) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567638062) (lf 1103463281693196296) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 385055) (lf 1035920280117379083) (lf 8781695102167609573408) (lf 385055)) (node (lf 106114751766673) (lf 954848888547246108) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 7822338327135587500096) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007221) (lf 1130514567882424352) (lf 2007221) (lf 2007221))) (node (node (lf 954862087049461892) (lf 131950724382810) (lf 8191327243009885143088) (lf 954862087049461892)) (node (lf 12953460897) (lf 9150422822457658785832) (lf 12953460897) (lf 12953460897)) (node (lf 15101313184) (lf 1035953265466703944) (lf 15101313184) (lf 15101313184)) (node (lf 3244303) (lf 666607517010395144) (lf 3244303) (lf 3244303))) (node (node (lf 10625756967207516209168) (lf 139649520484396) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729259986953) (lf 954857684640268332) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227497) (lf 9371999948313946046548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342663) (lf 8781695088973470040072) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 1105992) (lf 909809593470238742) (lf 188423)) (node (lf 8633913991695816810634) (lf 17046683738) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916691) (lf 8855446060660679245876) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452495) (lf 1130534357481406472) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695903) (lf 102263910105146) (lf 108857020432422) (lf 1695903)) (node (lf 1482931) (lf 8265096193911231774748) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 8855401031261475225664) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 1130512369530224682) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957989897477251082) (lf 1117024658043895920) (lf 972886377069412422) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 1035920280117641256) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8486457149184428113996) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 765686706262556680) (lf 3178785) (lf 3178785))) (node (node (lf 1466531) (lf 12482838586) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385855918090) (lf 9371900847131911159852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506789388457) (lf 8855491115348650704982) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424599) (lf 6272586616372495335436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92368641532038) (lf 15704612970) (lf 1071941381091803162) (lf 92368641532038)) (node (lf 1062946280693907596) (lf 131957099724906) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070629994644) (lf 8633995063081749282874) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132507192107241) (lf 134700106825748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879456909) (lf 128652189450312) (lf 7453277332776530870314) (lf 11879456909)) (node (lf 16510238870) (lf 8855446047466539712540) (lf 16510238870) (lf 16510238870)) (node (lf 53332690034775) (lf 9150639008433912496192) (lf 53332690034775) (lf 53332690034775)) (node (lf 16779215084) (lf 1130534361507938372) (lf 16779215084) (lf 16779215084))) (node (node (lf 88521223397525) (lf 128653330300956) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964839618) (lf 1035920280117788712) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273252903) (lf 9150593979034708475980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375405) (lf 8781415865796572561416) (lf 3375405) (lf 3375405))) (node (node (lf 12148121733) (lf 125357211287616) (lf 12148121733) (lf 12148121733)) (node (lf 42336231399437) (lf 8855491092258906521644) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 1080990361923141722) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 7453250294686092181516) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7453367388276404027404) (lf 286725)) (node (lf 1026919682631073954) (lf 139650862661696) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 130305886822541) (lf 9372062976718496792620) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234498218) (lf 1144042956669141082) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 352267) (lf 17046757502) (lf 7969885237237047148570) (lf 352267)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8412670162993851039802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587504) (lf 1130514567077117972) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1543675923) (lf 112159514902604) (lf 8560172049193664806954) (lf 1543675923)) (node (lf 171528109326376) (lf 8634112140179386712092) (lf 171528109326376) (lf 171528109326376)) (node (lf 69825364451407) (lf 954875276826345544) (lf 69825364451407) (lf 69825364451407)) (node (lf 210015244632158) (lf 1130534361642156102) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 87971467575444) (lf 98967321215016) (lf 87971467575444) (lf 87971467575444)) (node (lf 1026937276964839556) (lf 8634085125178692206632) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798886) (lf 8265105231896812109908) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 7969786148149640167432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3408249) (lf 8781695091172493295628) (lf 1335431)) (node (lf 7046766631) (lf 126457528238156) (lf 7046766631) (lf 7046766631)) (node (lf 7449862223) (lf 7896125296833490157620) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 9150666049822886068324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552966797) (lf 1116978478823964700) (lf 882793493264105504) (lf 112711552966797)) (node (lf 91882494582086001678942224) (lf 810733700873879580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116066455) (lf 918839882200711232) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023603) (lf 1130512368456482842) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 1008923973604081750) (lf 7453376415266868084784) (lf 10182981046450943836164)) (node (lf 1581215) (lf 810740296735686696) (lf 1581215) (lf 1581215)) (node (lf 9371954918370892693662) (lf 123151745499208) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227913) (lf 5682227753418909384712) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 1035945575865442438) (lf 810742495758942252) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500755045) (lf 9150593983432754987092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 7969903241739952013320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 10470088732) (lf 882786896194338836) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 126458199326806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487368) (lf 8855401024664405458996) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507192090799) (lf 137997836402696) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187975) (lf 94567328710700) (lf 1071950177184858150) (lf 1187975)) (node (lf 132503030800529) (lf 7822338307344378200092) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622509781) (lf 7896161332227578953792) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523800679) (lf 138000118136870) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252047976952643590) (lf 1117015862219309152) (lf 7969885260326791331908) (lf 1252047976952643590)) (node (lf 5033746499) (lf 8265006128515753967656) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1080990361923141704) (lf 7181492323) (lf 7181492323)) (node (lf 3195157) (lf 675614716265152520) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 116560312827956) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166948361) (lf 1144008871808401452) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 1035945568885227606) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293515) (lf 6272559594774731063308) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1630343) (lf 14362402902) (lf 8560262110191096102934) (lf 1630343)) (node (lf 164929965760554) (lf 136354475212896) (lf 164929965760554) (lf 164929965760554)) (node (lf 5973385285) (lf 9372062981116543303732) (lf 5973385285) (lf 5973385285)) (node (lf 9372026984762097385646) (lf 137998104838156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731789) (lf 105562445135936) (lf 999910174259494950) (lf 2214731789)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 745557) (lf 1053947873035239488) (lf 745557) (lf 745557)) (node (lf 136905775456473) (lf 1130531061228175402) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6862900449933387776138) (lf 94568469331996) (lf 8781695123058330501190) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 7822338313941447966760) (lf 55531042054213) (lf 55531042054213)) (node (lf 195720049893444) (lf 1008918473160212556) (lf 195720049893444) (lf 195720049893444)) (node (lf 3162407) (lf 74772159709192) (lf 3162407) (lf 3162407))) (node (node (lf 12148088995) (lf 126456320278586) (lf 12148088995) (lf 12148088995)) (node (lf 129206509461699) (lf 1026915279752085548) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080992019110461608) (lf 1035951066443415642) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 7453376395475658784780) (lf 548875)) (node (lf 1026919682631073924) (lf 737352) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1062962225558880396) (lf 7822284277342989189172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177963) (lf 9150612004428334268512) (lf 16175177963) (lf 16175177963))) (node (node (lf 1400971) (lf 837755301926486044) (lf 8560199061995336056858) (lf 1400971)) (node (lf 1450159) (lf 7822176177757792567324) (lf 1450159) (lf 1450159)) (node (lf 122610110881991) (lf 1026922976333479994) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 1130534358286712852) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 8781541985277836836906) (lf 10403094675)) (node (lf 172627285393434) (lf 9150638988642703196188) (lf 172627285393434) (lf 172627285393434)) (node (lf 105784551419033653416149022) (lf 963886874261880904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3187075) (lf 1103509465611436106) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 112161460944936) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8486529186987256873000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 9371909876321398472788) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326257) (lf 7453367386077380771848) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7453178241490100633620) (lf 1597579)) (node (lf 7046766601) (lf 117661971955796) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 9150503893848021368884) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833871) (lf 9372026979807314968678) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980976582794) (lf 810740301231980584) (lf 909815091028377632) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 8264979100320919928860) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 1008911876090298432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 1130525562596212762) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626117) (lf 123154631229530) (lf 7969903263730184568880) (lf 99516339626117)) (node (lf 2089147) (lf 8633886966795087544360) (lf 2089147) (lf 2089147)) (node (lf 53332690018337) (lf 136347495645256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765))) (node (node (lf 1826975) (lf 117659287601196) (lf 1826975) (lf 1826975)) (node (lf 57729259987013) (lf 8486340038001930223660) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243913) (lf 9371972926716181774420) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 972852292208951304) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 8781623037976501747732) (lf 10000375941)) (node (lf 129204227498147) (lf 139652339056726) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901350691461298454544) (lf 1035926877187555380) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735759) (lf 1130512367248523272) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302667) (lf 98965375221812) (lf 1071953475719790630) (lf 1302667)) (node (lf 8855234388183685070992) (lf 8412634117704157593628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867454570708) (lf 8634031095177303195712) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130791) (lf 138002265882662) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429708439) (lf 1053968763756265479) (lf 972885277557784644) (lf 14429708439)) (node (lf 15235326147) (lf 9371810772940340330536) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1117021358502264904) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 7305604282303086018568) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 125356405981236) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729796874249) (lf 954857685043019820) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404901) (lf 1144031961552732246) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 7453151215494289850380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 15033491552) (lf 7305631313796454940698) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 918836583665827898) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 1103492968776024076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 112159514787912) (lf 122052099571750) (lf 3288473609)) (node (lf 1482805) (lf 1026906483659063324) (lf 1482805) (lf 1482805)) (node (lf 794701) (lf 8855446067257749012544) (lf 794701) (lf 794701)) (node (lf 1121531563521933528) (lf 138000521101360) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 837756402512576650) (lf 112160655638556) (lf 1044953867785797712) (lf 837756402512576650)) (node (lf 117111747289283) (lf 954855486019764264) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906709733) (lf 1080976068271882316) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 6494019600652427411464) (lf 3309863) (lf 3309863))) (node (node (lf 15369412771) (lf 139650460008506) (lf 15369412771) (lf 15369412771)) (node (lf 1053955576194228362) (lf 1144008871808548908) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1925227) (lf 1144037459110920282) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 7969714092754625363980) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 909804095912099852) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 15704342600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465223) (lf 954862082686779444) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 8855491120846208843872) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 8191327230915257237530) (lf 80999653353768227677749252)) (node (lf 1958063) (lf 8855193845887406506012) (lf 1958063) (lf 1958063)) (node (lf 119311441649815) (lf 1144016568389943354) (lf 119311441649815) (lf 119311441649815)) (node (lf 1666396739890462770) (lf 1103492969447112726) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 1008922873824018516) (lf 8560199070791429079082) (lf 12013723795)) (node (lf 12550824091) (lf 6862963506918730334248) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862871) (lf 1053958868151468104) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293443) (lf 138004682096720) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 123156577386536) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 8855473075661373751336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1053958868151517268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522869) (lf 8560172030501967134728) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7305631310497920057364) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 126458065109076) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535523156041) (lf 8265096207105371308084) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291503) (lf 9372063010803357253738) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647185) (lf 954855489308098600) (lf 8781559994178788212768) (lf 647185)) (node (lf 106114751766697) (lf 864776896402423836) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882133) (lf 1080969471201968192) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040053) (lf 1130500274231050272) (lf 2040053) (lf 2040053))) (node (node (lf 810733704834072708) (lf 128649974726663) (lf 972874282441506864) (lf 810733704834072708)) (node (lf 1581121) (lf 837761895707918376) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1080987063388209224) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 5903624711100845686792) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164884652048) (lf 126455380754476) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 8486367059599694495788) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273269289) (lf 9371981933915436531796) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227975) (lf 8191327221019652587528) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 12483387450) (lf 7453250300183650320406) (lf 13221666949)) (node (lf 129205167022243) (lf 15704342618) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 1144013269855060020) (lf 6107619411) (lf 6107619411)) (node (lf 131407411994799) (lf 1130522262853320712) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 98965375369268) (lf 972885277557686310) (lf 1433735)) (node (lf 1466419) (lf 9150503880653881835548) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 963875879414054976) (lf 136354476007638) (lf 136354476007638)) (node (lf 17114783959) (lf 138004682096678) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 1080992562758418538) (lf 909835981749305414) (lf 50031738740763)) (node (lf 14161633475) (lf 92365017120808) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 954875277229064268) (lf 15772442819) (lf 15772442819)) (node (lf 3244315) (lf 7305631303900850290696) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8634031084182186917932) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 8855473100950141190230) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490133) (lf 8559955859918876213260) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 15436144742) (lf 882790193923670042) (lf 79174032212100)) (node (lf 15906250925) (lf 131956831289446) (lf 15906250925) (lf 15906250925)) (node (lf 1098997070630109332) (lf 1116994970222919738) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1657386792662138928) (lf 1130534357749841932) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436219409) (lf 9328869448) (lf 1044953867785797670) (lf 5436219409)) (node (lf 134152566751380) (lf 1144000075715526684) (lf 134152566751380) (lf 134152566751380)) (node (lf 630813) (lf 8855473088855513284672) (lf 630813) (lf 630813)) (node (lf 2056379) (lf 1130534360165761072) (lf 2056379) (lf 2056379))) (node (node (lf 2214830107) (lf 123155772080156) (lf 8781650096957661364312) (lf 2214830107)) (node (lf 117111747289221) (lf 8265105207707556298792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8486511192379956658252) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 765686708812726280) (lf 3244331) (lf 3244331))) (node (node (lf 12148088965) (lf 117660629778496) (lf 12148088965) (lf 12148088965)) (node (lf 44535388921925) (lf 8855473077860397006892) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 1117018059967332442) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 76971182964748) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1044912086343876620) (lf 1335429)) (node (lf 3288670247) (lf 116561923440716) (lf 3288670247) (lf 3288670247)) (node (lf 6375989323) (lf 1080962874132201524) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 8855473108646722584676) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 1026906486276390940) (lf 7453250305681208459296) (lf 112710479126669)) (node (lf 62126769446957) (lf 774704903854850076) (lf 62126769446957) (lf 62126769446957)) (node (lf 118211661586583) (lf 8855491099955487916090) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 137999044362266) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1117009264881107028) (lf 8560262121186212380714) (lf 7748434236364146507923)) (node (lf 12953542831) (lf 8633850937998068514856) (lf 12953542831) (lf 12953542831)) (node (lf 1144037465621446862) (lf 1008923970718318664) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3482023) (lf 1130534362850115672) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (node (lf 127008023109831) (lf 9150638995239772962856) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365787996358) (lf 8412724220483030745172) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3277113) (lf 7969885227341442498568) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 7453250299084138692628) (lf 4630585349)) (node (lf 58827026571307) (lf 139652204838996) (lf 58827026571307) (lf 58827026571307)) (node (lf 53331750395977) (lf 8855392017465150701620) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332299202606) (lf 1130484879457419272) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647199) (lf 1035920282600914984) (lf 792726996127137830) (lf 647199)) (node (lf 132504104607917) (lf 85767947354140) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 918839883140268096) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 137999447359520) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 136347495645191) (lf 8560262124484747264048) (lf 954862087519248516)) (node (lf 12953452704) (lf 864783492264230952) (lf 12953452704) (lf 12953452704)) (node (lf 15101264032) (lf 1053967664244621384) (lf 15101264032) (lf 15101264032)) (node (lf 3260687) (lf 5682272789415183171592) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 102266661453876) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 1008900880974020652) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 9150666041026793046100) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 5534689831825006821388) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 1138760) (lf 972859988790345750) (lf 319495)) (node (lf 8633913990596238000266) (lf 125359358771296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134467) (lf 9150593965840568942644) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452463) (lf 1103463281961631756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695919) (lf 1053944576715079738) (lf 972886377069330470) (lf 1695919)) (node (lf 12550840499) (lf 8412670146501176623132) (lf 12550840499) (lf 12550840499)) (node (lf 6107521051) (lf 9150548936441364922432) (lf 6107521051) (lf 6107521051)) (node (lf 2023639) (lf 1103492970789290026) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957988797898440714) (lf 1117024658312331376) (lf 1044943972181082182) (lf 85232590957988797898440714)) (node (lf 46734143692867) (lf 1053934678895558696) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603338648727339076) (lf 8855392030659290234956) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211553) (lf 792708304429432840) (lf 3211553) (lf 3211553))) (node (node (lf 1859747) (lf 116560715481146) (lf 1859747) (lf 1859747)) (node (lf 99740291233317385788735498) (lf 963864884297777196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899561) (lf 9150639020528540401750) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490135) (lf 7231817308207136849932) (lf 3490135) (lf 3490135)))) (node (node (node (lf 92368641532036) (lf 16107233392) (lf 7453250302382673575962) (lf 92368641532036)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9150503897146556252218) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 1103475377126588436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715081) (lf 136348502523976) (lf 7969786166841337839658) (lf 10805715081)) (node (lf 4362510377) (lf 9150593952646429409308) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701915) (lf 9371999937318829768768) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 1130514570432561222) (lf 2089087) (lf 2089087))) (node (node (lf 88521223397517) (lf 131951865233436) (lf 88521223397517) (lf 88521223397517)) (node (lf 954875284410613892) (lf 1053934678895706152) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365639) (lf 9371954907919625748556) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391789) (lf 7231916385199915925512) (lf 3391789) (lf 3391789))) (node (node (lf 15369412781) (lf 126456722931776) (lf 15369412781) (lf 15369412781)) (node (lf 5436448837) (lf 9150638997438796218412) (lf 5436448837) (lf 5436448837)) (node (lf 131407411962027) (lf 1117019159478976602) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 765688907835981836) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 882782498147827724) (lf 548869)) (node (lf 1026915284316078212) (lf 13690830920) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 129756131049668) (lf 837768492777685044) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224444023324234301610) (lf 1117024657037197402) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 614411) (lf 17046790270) (lf 909811792493494298) (lf 614411)) (node (lf 7449468971) (lf 6346436651858344083484) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 9150539925943575281722) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507124990128) (lf 134700107169812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812111379) (lf 1008918476045942860) (lf 7453376411968333201450) (lf 1812111379)) (node (lf 1405189058732654632) (lf 8855473069064303984668) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 69825364451359) (lf 112156226453576) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114783983) (lf 134703731048522) (lf 17114783983) (lf 17114783983))) (node (node (lf 87971467575436) (lf 102265856147496) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 8634040113371674230868) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211569) (lf 8560081958509419560968) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3424633) (lf 6272586620770541846548) (lf 1597575)) (node (lf 57727112241161) (lf 131955086458956) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 918833286070501428) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574827) (lf 8855491124144743727206) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6346382602072256233604) (lf 1144000076588236828) (lf 8560172043696106668064) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 8264952078723155656732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571270) (lf 954868679756546112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056419) (lf 1103492969715548186) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 1080981567373705302) (lf 891809488611885104) (lf 99516339626131)) (node (lf 2089153) (lf 7822230227550390878248) (lf 2089153) (lf 2089153)) (node (lf 1144036915261587614) (lf 126450683035720) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3260681) (lf 5903588682303826657288) (lf 3260681) (lf 3260681))) (node (node (lf 14966579355) (lf 11543314476) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 7822230229749414133804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498697) (lf 9371954912317672259668) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 8191264170624869285896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 891794095449096212) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 128657222615126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 9371909858729212428340) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203907735783) (lf 1130496974085505032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302673) (lf 1080958477897957420) (lf 882802288551657510) (lf 1302673)) (node (lf 132504104607889) (lf 7896125283639350624284) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043093) (lf 954868680159297600) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523800663) (lf 138000520839206) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977422446598) (lf 1080989264223535204) (lf 8560181070686570725444) (lf 1252047977422446598)) (node (lf 13356277955) (lf 8412580081105698816040) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 1117019159478976584) (lf 15504023779) (lf 15504023779)) (node (lf 3162391) (lf 7969669054559328321544) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 117659824472116) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259970569) (lf 918828888023990316) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1053959967663145046) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 6493920523659648335884) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 14362435670) (lf 8781695096670051434518) (lf 1122313)) (node (lf 164929764409356) (lf 139653010145376) (lf 164929764409356) (lf 164929764409356)) (node (lf 48933972254741) (lf 8486367067296275890234) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372022478413690945710) (lf 1130496974353940492) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473613) (lf 1053947875249963072) (lf 1044946171204288550) (lf 3288473613)) (node (lf 1466515) (lf 8855401011470265925660) (lf 1466515) (lf 1466515)) (node (lf 745549) (lf 1080969471202115648) (lf 745549) (lf 745549)) (node (lf 1121531563521933528) (lf 1130534359763107882) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 711654513434574986) (lf 98966515908636) (lf 999910174259544138) (lf 711654513434574986)) (node (lf 46734143692805) (lf 8265060171711282511912) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241507) (lf 1026932871938129996) (lf 15638241507) (lf 15638241507)) (node (lf 3211559) (lf 972852292208607240) (lf 3211559) (lf 3211559))) (node (node (lf 15369314467) (lf 128655343566906) (lf 15369314467) (lf 15369314467)) (node (lf 1053955576194228418) (lf 1035922479141044268) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1117020816129425576) (lf 1053965465221333082) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342687) (lf 7231844329804901122060) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 891789697402585100) (lf 286739)) (node (lf 56628003282983) (lf 15033172040) (lf 56628003282983) (lf 56628003282983)) (node (lf 129756131000460) (lf 9150449850652492824628) (lf 129756131000460) (lf 129756131000460)) (node (lf 15906726117) (lf 8634112177562782056544) (lf 15906726117) (lf 15906726117))) (node (node (lf 1663115) (lf 864776899690758172) (lf 972862187813601306) (lf 1663115)) (node (lf 16040468655) (lf 756690505345335324) (lf 16040468655) (lf 16040468655)) (node (lf 135804653084887) (lf 1035930175722438714) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 1130488178931875862) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1117004867103031372) (lf 909820588586516522) (lf 12013707411)) (node (lf 172627285327898) (lf 9371999917527620468764) (lf 172627285327898) (lf 172627285327898)) (node (lf 105785658228184424395685918) (lf 116554273030216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3219847) (lf 1130534361910591562) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 116559507521576) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 8855464068462118993960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1008922871206723668) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375413) (lf 882780299124572168) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7969687075554907602964) (lf 1335443)) (node (lf 11879653513) (lf 14227816532) (lf 11879653513) (lf 11879653513)) (node (lf 16040714439) (lf 9371864822732938641460) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 9372063008604333998182) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 864783496760524840) (lf 7969903254934091546656) (lf 7527046286980775231620)) (node (lf 106114751783081) (lf 9150422815860589019164) (lf 106114751783081) (lf 106114751783081)) (node (lf 1777753) (lf 1026926274868215872) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 1130534358689366042) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 125353386082394) (lf 8191264192615101841456) (lf 117108525670533)) (node (lf 2089135) (lf 8855247895680004816936) (lf 2089135) (lf 2089135)) (node (lf 53332689952801) (lf 139646433181768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 630578719991365640) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 11543461932) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 864785691287486508) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243881) (lf 8634112170965712289876) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 999873890375827464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 11543863340) (lf 7453178242589612261398) (lf 1155205)) (node (lf 129205167038635) (lf 15033172058) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 1053941275965472820) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 1103492968507588616) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433739) (lf 918833289358835764) (lf 891820483057057830) (lf 1433739)) (node (lf 8855301943827497320592) (lf 8486421093999130017820) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123159866687700) (lf 8855392024062220468288) (lf 123159866687700) (lf 123159866687700)) (node (lf 16712130775) (lf 16844980262) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 1053968765702455398) (lf 1044942872669454404) (lf 963857191810515078)) (node (lf 13624729795) (lf 918826688061177896) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 1144042956669141064) (lf 15772475619) (lf 15772475619)) (node (lf 3293463) (lf 7453178234893030866952) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079196) (lf 126455917625396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57730333745161) (lf 8265096202707324796972) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835916005) (lf 8486511197877514797142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293521) (lf 666609716033650700) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205152082650513412) (lf 15033524320) (lf 7453205266386399789082) (lf 9740205152082650513412)) (node (lf 11611234445) (lf 136354743648356) (lf 11611234445) (lf 11611234445)) (node (lf 119311307530389) (lf 954865381221662778) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 1130514566540247052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 116557292929096) (lf 127550328799270) (lf 5435957257)) (node (lf 3557187605) (lf 1053928081825939484) (lf 3557187605) (lf 3557187605)) (node (lf 794653) (lf 9150593972437638709312) (lf 794653) (lf 794653)) (node (lf 136905574121688) (lf 1130522265537675312) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1286173) (lf 116558702215196) (lf 1071975465952673872) (lf 1286173)) (node (lf 125907840311491) (lf 8265096200508301541416) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241477) (lf 1117004865827717196) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 7231889363602151653384) (lf 3326247) (lf 3326247))) (node (node (lf 12148121769) (lf 12885491776) (lf 12148121769) (lf 12148121769)) (node (lf 1053954476615417994) (lf 8855446056262632734764) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076604459) (lf 1035953265466703962) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 8560009903114404757516) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 7969903243938975268876) (lf 1106053)) (node (lf 10847144907794660253702) (lf 16107044936) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6376005711) (lf 98962086887476) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 9371999954911015813216) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 85771235835932) (lf 8560262112390119358490) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 9150341751067296202780) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 8634112156672061128762) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023669) (lf 137998776270870) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 8781559999676346351658) (lf 14161207443)) (node (lf 12550758555) (lf 774711499716657192) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162911) (lf 1080980466318344264) (lf 123710025162911) (lf 123710025162911)) (node (lf 3318163) (lf 1130525566756962392) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 125355600674856) (lf 6375596059) (lf 6375596059)) (node (lf 118211393151171) (lf 9150620980841263448104) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108016365787996386) (lf 1080980466318393428) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3178809) (lf 8781532959386884407304) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1089541) (lf 3408255) (lf 7453205263087864905748) (lf 1089541)) (node (lf 127555161366664) (lf 128657088397396) (lf 127555161366664) (lf 127555161366664)) (node (lf 53331750412365) (lf 8412670159695316156468) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 9372063014101892137072) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 253963) (lf 92368305602600) (lf 1071944679627030560) (lf 253963)) (node (lf 97318390276241) (lf 8265006121918684200988) (lf 97318390276241) (lf 97318390276241)) (node (lf 53332287348809) (lf 1116998268757803072) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007269) (lf 1130512368859136032) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 128652189450330) (lf 1044931877553176624) (lf 954848892909928580)) (node (lf 4362477601) (lf 8264979106917989695528) (lf 4362477601) (lf 4362477601)) (node (lf 15101313240) (lf 1117015860944044104) (lf 15101313240) (lf 15101313240)) (node (lf 3162383) (lf 7231790284410349322248) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919820304) (lf 128654404042796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745223) (lf 9150449846254446313516) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 8855491114249139077204) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 8560262102494514708488) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 12886007872) (lf 7453277321781414592534) (lf 1613957)) (node (lf 6862972516324592599178) (lf 16107044954) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 8412724202890844700724) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485263) (lf 1130525561388253192) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695879) (lf 1080962875944468532) (lf 999906875724562470) (lf 1695879)) (node (lf 3959857203) (lf 9371864809538799108124) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 8265105220901695832128) (lf 136354476007636) (lf 136354476007636)) (node (lf 2089207) (lf 1130500274902138922) (lf 2089207) (lf 2089207))) (node (node (lf 85231410240267290920763402) (lf 1117021359509012586) (lf 8560199086184591867974) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 1008898681950765096) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 8265096220299510841420) (lf 15772442787) (lf 15772442787)) (node (lf 3277083) (lf 7453205256490795139080) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 8855392013067104190508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915945) (lf 9150621006130030886998) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359063) (lf 8781316788803793485836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 15435874315) (lf 909811792090546202) (lf 756683911430455428)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 1144016568389795898) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792661942320) (lf 1130488178797658132) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 9731940489) (lf 123154631229512) (lf 1071978764487606310) (lf 9731940489)) (node (lf 1466519) (lf 8412724189696705167388) (lf 1466519) (lf 1466519)) (node (lf 12839366270349736509468) (lf 9150620994035402981440) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 2056429) (lf 138001863278660) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 125354795368476) (lf 8781695132953935151192) (lf 15944730714125)) (node (lf 125907840311429) (lf 9150548923247225389096) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 8634085144969901506636) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260715) (lf 7969759126551875895304) (lf 3260715) (lf 3260715))) (node (node (lf 15369412777) (lf 12885639232) (lf 15369412777) (lf 15369412777)) (node (lf 5436448843) (lf 9150620983040286703660) (lf 5436448843) (lf 5436448843)) (node (lf 1630361895557480490) (lf 1144039658134208602) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 1071933684510408716) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1071933684510752780) (lf 1597573)) (node (lf 26940786663433) (lf 117661435084876) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 1116991671688036404) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 9150621013826612281444) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 1035913685531148316) (lf 7453277327278972731424) (lf 112711552868493)) (node (lf 62125695672337) (lf 9150359765465805717532) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 9371999934020294885434) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056439) (lf 1130496975293464602) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 1117009265149542484) (lf 8781695107665167712298) (lf 1220629)) (node (lf 12953542815) (lf 8855211866882985787432) (lf 12953542815) (lf 12953542815)) (node (lf 1008928926440472734) (lf 1053959967663112264) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3383707) (lf 1130534363252768862) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 136350717116456) (lf 1319071) (lf 1319071)) (node (lf 963883583311200390) (lf 9150666016837537234984) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108016365720846534) (lf 8486511196778003169364) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309881) (lf 8191246156226359771144) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 7453277320681902964756) (lf 1409392645)) (node (lf 58827831877675) (lf 14362034262) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 9150539922645040398388) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090855) (lf 1130485978969063432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647215) (lf 1053934681110429736) (lf 909820588183601190) (lf 647215)) (node (lf 132503030833297) (lf 1035913683047874588) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 8265060184905422045248) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817079) (lf 1130525562998865952) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 136348502523994) (lf 8781623053369664536624) (lf 1237015)) (node (lf 1597507) (lf 7527136365566029725736) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1080989262411497544) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 6272568599774962565128) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954589) (lf 105565196386356) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 1035922479140896812) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738601) (lf 9372026969911710318676) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 5682263784414951669772) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 13691347020) (lf 1044917583902015510) (lf 581639)) (node (lf 8633913991695749628042) (lf 126458870415456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1130484879725854732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581133446) (lf 1080966174479351866) (lf 999907975236206630) (lf 7600842271574581133446)) (node (lf 12148170915) (lf 8855392004271011168284) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 9371909865326282195008) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1144050653854679160) (lf 1071965570347958342) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 1080956277062434856) (lf 55530236715075) (lf 55530236715075)) (node (lf 195720049893474) (lf 9150539935839179931724) (lf 195720049893474) (lf 195720049893474)) (node (lf 3244321) (lf 882780298319020040) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 8265105209906579554348) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803241) (lf 9372026971011221946454) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359067) (lf 7305604284502109274124) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 16107266160) (lf 7453277323980437848090) (lf 1138699)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 9371864826031473524794) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 1103478675661520916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456905) (lf 139647037456456) (lf 7305793452179133595690) (lf 11879456905)) (node (lf 8120705077) (lf 9371954881531346681884) (lf 8120705077) (lf 8120705077)) (node (lf 69825498701911) (lf 9150666030031676768320) (lf 69825498701911) (lf 69825498701911)) (node (lf 1720444884563640414) (lf 138001997496390) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 1080956277062582312) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808365607) (lf 9150611993433217990732) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440941) (lf 7305703361494888349704) (lf 3440941) (lf 3440941))) (node (node (lf 15369347205) (lf 128655746220096) (lf 15369347205) (lf 15369347205)) (node (lf 44535388872717) (lf 9371999926323713490988) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 1144040757645852762) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 7453277316283856453644) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p38573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c76a805d24760304926c0f51e292fc65f88f14a35f023c8d7524b80b60502924c211248f1c5c3b65245838e14ea921c6f30d521a7c0d681a9034a067c78f8eaf0a0613f426f8f0f23a612b429d8bdea4771c7c1ea87050be248de41b88039062200a91ac01b005e081a913c76d01821c5c39f420d8dea48d20b6c29104b502e637a86f1017202ec0c692411d8605b491d924306661e1419d870d1daa3bd43b28211247a48dc0ea8ee7115647a20b6d2411d8605b475781951d32018c373821b041a3b541118e5b00a6489a106c21b0d561a6417a8205840a0074106416da4823b0c0c680b701621b9c37a808b02d205b40bd816f02fa006c0178e8d1cea00fc04a872f0e1e1e1c921821b040d490e9208ec3031a02ec05886f50de248ec199833506760a8c77a5241831a1bd40c781911d5e3a6491fc08b246948de37a818d0de2086c91d8333066a02ec05886f305461e1438687650f6648dc068825b1dce3b5491ec0bb017248e60eb8210a46f063405e80bb01721bc491b8eaf032a065c74c8f1f0a4e3b5423e849109423c541088f1d1e0a004c1d8838ca46f0634378808b247248dc2918f1ea477063405d80b9016e1bd437880cf01ba0a4491b8ed51dce3c7c0eb852708fa08443b3876b0e1e1c4c3b9874d048648ec757816d0206044c0a28e98a47705544d752398dea05a40b681c702263b0c0c88e98a46f1bd40cc81971d323abc91ac11302d948b61518bfd81821e145fbc82d0e6d2fc637980f505461e1438687370182104c20a871c963705bc0b881731d1a39d4419c04d014d1c7e3798421083a1c7678291d31e1d01e603080788dcf1b9c38f871d1cb6205e03092348e3f1a7c34c85dd0dd11c76373869f0d321ba437386f30de216842ec85cf0e3a2c7c58b8b23163648e458e471d84463b5238dc83b0cea1bae38e88168dcf1bac37386f1180a1bcc5fe85a1178648dc72d923b0e3e17345fb85450d8a20cc3fd871b10721c02419c5a1245a160a38fcb210de2301460082291dea19d414682cd1022040438f8f151066110c3828bf109f214ea91dc5a10bb617446008bf7247315143628701106620e438f871b10221fec33983b50b0548de464804900f208d477a91a51d860cf419b8bb68dcf168437384af178248ba91ac04900f148ce06480ff24630cf4199522f8de226ea916c3b51e29489607b807497831afc3808bbfa30a1b8a375c6f7244a1bac5df868317812efe79086a70d3e16ac2cb8bbe8dd73c8437b85b10b861a0c3758bf4a44b1a9c34c86f70ae6015c5e18f210dee3c5434183cd1802396c33889a9a33e3bd2375c6a70d3e165a373c69f0d323c744d486eb0dce3c845e183c91e291bae4d486f30dd648945fe522b803e48a60198202a44b16844d48f1d0de22f0c6029225180217345fb86c50a8a48a441c871b0ff6160c1d88f14a4531bc43808c04a44b26a45f586f1180a1684354869f244a19cc408871f100220cc382870109f2140c3468be10be212a426f81a90296488c757522591922f0c78e86f70de60ec41de83cb087e110c7828efb1cb62f245f891d3243a012c20585d101ee01da4d4d21b035226a478e89ad0976269a4d4cf1d0de61aa434f814b244a3c1425389a91e1e023c21483f106923bec1d589a6a44f03f403949a99e3a26bc37989b7134e0f4c26083ab135226ac1b98efaa44b488c75786f323a612847878f1f09be26ba911c6f52443022c0b6521f8d521a7c1d083a3085a12a290ec347074210b429b521b8d561a7c17d46eb8d3e1a6437552198dea1bcc37882950cce036c199521785861a2a90ac6b9098e1baa909c6b90df5484604e840ea41f1b042d886e2a41b1afc381479190621e42904c6bb2411482e364838b0905482616d82f4a40f1b448ff5205a36a00d2901c04f040d480635a8457098e04c423a51ff8d6a1baa8fec1190d6547ee35a85d30d9a1ba23efc8350fbd47e60e3853c8faf20d43eb51f7858e0acc06f51f58cf61bea8f9c02f006215628f8c09d038a061a8f7c1e1052609628f6c1c3013a061a8f5c6a70d361bea8f4c29104ad479e30d8373080d479637f867323c720cc41a8810a3c31adc23951df803600c41be51dd8632476e04681d9052209628ecc4a1093204728ebc061046601e28eac2f3021e04d28c9c34f2325474e0478427069e0fc28e8c10b0269473e8e78fad07663e728e7d1bf1f620edc7cd51cd826a00bc10451cb854a47263b291c7905a1e1218cc6f50631471621681ab0942147a8e1c6f10df5470606580db039946fe1e483b11f4146f6405874ca3770e848dcc5890b1e1aca8dbc0d101ae00d28dac1db03ba1aca8d9c065084e0e7a8d8c08f0de6395c8d7c42907e146b6341868b051e46ae21880dea353044423051a78d421ab425451a581fa468e030807483a7042c09b41cf83a6031c0e746ef8d6a1bba8d0c6b50d961baa8cfc06101fe08bc03b519d80c208cc03b519b871a111c8ccc7b3232f20b43e45195851e19928c9c08f084e0fa28c8ce5109be395a290c065068e0e8228ec52101b614728c7c20103da00d28c6c8250fdb20c43f6518b8c3e1bea8c4c6b10d460bea8c3c111023606128c2c823230720d441951818236059a8bfc45908b600d28bec29d0cf132a665484b9097632b2654cca90986335a8bdc29d04c945e621f84431af5) (ReplayFast.packedGroup 6 0x3b5c0eb82890436017410887690e221cec734808101d21064060818d24364a3c7508197031e3bc49468eb4a51f022c106528d80ba020420c82890ed21c4439d80e9018206343b687170f721d9c38787bf180610a42168eeb1dd217bc1fc8eef868a0f62601c41900ba1bc429185270a6a11f42508eef1dd20ec42c0839297eb1bcc3788bf517f618ac601528b80b600e40718bf6a513011c8d25287a3a63c02935c05b24d51d2e02d80ed0452030439b873b0e1a1c44390874b233b01a40018140963f01248ce42a7854e030258ecb1d1646189c3438b1e8f0f0254151872f105e1e1a039c04700e54a1602380fd00f93406410874a99f31bcc3788d0119f218ac67a528381e20cdc91652818e9649fe410873aa4fb03bc77642a78e7e0a9c93dc7170f1549e61148e40a4ef001c1c752758106021474f527381ea03b472952719d420654749526f9d3e0654748526d811206044194747905a1d1a5fbc06901822fdc390526b81821cec388874b028149664058756a4631bd437880c701f248c292ac3351e1d494e8e482a2a49f0304924c73b23371c443b492389e2b06a490d4ed585023a6602e8753a49203020aec769042102e60ae818d0ea602e41378ee7010a09cc77a827f035a3c7c38f81a91d32016c0cf8ec301e2030439d87110e960694757810902811d163a287649ceb06540a0415d8ea639d476180b904e63bd478a8e5b00b209bc773827f02ba0984114919b0e1a1d9491c8ed4a48305f492c519b845203b402c87210f0a0a8c19a81cb03023a3478ec03b00d13c563a9804f00c2057403a4e759cea035476a8f151e3a396a78aced50ea602e41398ef5043e09bc77381d700ba03c413f82611e293c763a980b904de3b9c0eb805d04e63bd4078827f009e0574130807304363c5619b8f0f854647241084f05905a1d9273ac1af0ea602e413986f50de248c258dc06100e51d4e73a80b913c2493476180e501022c6c7738f05035a06a40d28f1f1d323abc0c381730212016c38f92410de61bc492a80c102821d1c3a4870d0e1e1d6c3a981b502b2055c27e8241161d3c1605c89e1249a3b0c1468e7504c21bd43788333066a3c140b7817324b23aba782c0e5248202040d9875d0e1e1cbc04a80370072467c72d4efb905e1d4a58dc0b904d6278637b86f50de609ec389c08d052208f20aec0b90dee1bd437986f10186031c06483330576057413d823d83b2097a0aec0b90dea031c37880c906660aec07c833c817326cc77380b9047a493477a82631cea03e44d98ee7047a493477a80b904c639d4044804f014e05f4757816f017226cc773823d249a3bd41318e750112013c05381811d1a02ac13f819f010a041c58d815d1d32016c0ca81410e921d2c38787110ea61cec0ac80c10e263c3c2098f1482bb2c6c05c89b31dce08f49268ef504c639d4044804f014e02ac1f9827f033e02140ae87131e1e137c78f8f1513c211f42488f1d1df612847824efb88260d141d8805f071a1ecc38687210f92112414d867100e23c848ce8e5a93c3067c37a86f10a4e147406e81c706651c4e1f986f30de2474c2018f051df63c5402f841506820ea43898f1f0852148c293852908fa466a3e1c82d0f651c4e20a805f032e030439b873b0e1a1c443e487b5088e13ec1c6415d9dea098c73a86f302ba3c3c8e984031e0a3bec78a83a91419057677a82631cea0604746810707e602143798f15082627843e187130eae057411f8a5493c3021437a83db047e2782926c19f0dea1bc41468c9186760cca58dc23d033e1bd43788c9106660a3458d4c91847a0cec58dd24d1de908f605c89b31dce3b0c920924f018e06b40d481a51e3e3a64757871f1636494c084805b010a1bd437986f124aa030411d823d193e055c648875109fa49a638692618eb606d292ac10900b6495292dc08504fe0cdc0789260a49f3b0c37a86f1249e05bc92d9259067a3abc19980c916354926924873ea4671bd43789232a49f26cc7738ed5050a075c02e8ec324821bd4378924f019203841998335067a06cc07f875b1cb61c3411187650421493e4d98ee70172223476a828503ae0174761924124ae0214927926724ca0a3477a488d8dea1bcc044808b030e228411f888ca4cf017410e8337042206cc3b2882d0eb5499637a86f10666037c19a9263882249860d9925f818249765fb875aa49f3b0c92b80e501d6493a92dc16f24b23abc58d817301f639d292cc6f502d3022c0b44b1b963605cc0448e74a4af1aac34f806305f5495639b87390e761c3438787110eb61d4c3a581b502b213ec0a15251834a488a921c74d10161daa917c14100d226a63a38745905a1c82373c82f0e8902e605c86e70d561a6491782f500a63b5410e82231352396a917c21b040902e64d789b31dce02e49174bf1906a206a4d9c6f50de605b6046816c817326cc19a921b248602e40428bf1010a0cd403189831daa01740eb828504221d943b4870d0e221e1439d92551dea4944151525581720b0419d8ec324aa037c2089253018149567618089011639d40c38eaf02e6222a929c0f31e29494607080631dea039c076924f9cea396c91dc04500e92fc613e828d1daa3bd402e8bf09367490c05c86e713661bd4378833304fa0a341488ed51dea3b9c02e81d7042202143b387690e1e1c443b9873b048a)) (q (ReplayFast.packedGroup 6 0x2fe402e81a9160e4aca49ac93501812fe603180e101da039c723923b1ccd24d639d87110ed2085a14fc1a90e1a2c1c94780b9041a0a0c10d829f101217bc5fa8e9d126a3b425fac08500ba075c73482450ece25364178772926b02e410d820d0e1a06a414f88090bde107c04282830de61a9c34f819709be24d46fc8be90b2e175c0f78e030466313c93982ff2459202604281a9160e1bcc8e9928f00c63aa47668f0b032e075c2128ed501c203b40738e51247639ba14fc085160e1bcc8e9928f0506086c404866f053e25347548ecd1e16065c02e8e69084a489a5f3d27f0ed1253637985ef1e22253402e8be71269253610d841f1e2202144a687110ed239a47674bad838e0cf24a6c73b0182065c7554809960e4a3c141821b175a107c2f7863910121c443b4894d1da2254e02e8e68929b086c37b86f312a61a142ea894d17ea37e24a9c6f312a638045face6917cf137c74e4bad810a2c1c37991d3251e0a0c7548ecd1e1601747348425032e1da4388873b018203d47844b07885a300a386c1a9251e02e410686f70d4e1a7c2cf8ed90e1a2eb43438b06975b0a0c10d86f30cde325c14f823f1bf202149518ecf1dfe3aac734842325321da2583c6f50de63a4c713470d9db24a8c34f86a70b3e06a494780b9041a0a0c10d86f7160e3a7473487650e1a1e143438eab01ea19bc9534b078dee3b645f38bad010a4a8c34f86a70b3e02e4106828304361bc43438bf517f22c1c337866d192e3b3c77f8f1303ae39a421182330ece49cc3878ed50ee605541228e2d8c4e37fa583c08903524a3c14186f50de61bc45838e271bf63264716809b25220294317927307da03749504bf9810a1bd478492b71d9a03d433781d71daa37ec0aa8c9897eb1bcc2f784dd1bf12fce7668e511cd203b48e54be78d3e1a9c2cf80b90dee2fca5d6ced925461a7c353859f03524a3c05c820d0506086c37b89e1175a2fd45f3826317e71a1c5f94be7810a39947308e631cd203c40c79226975b083405c8be7175a2fd620c84231dfd2f9e07a80e71ce12eb64f08ed9010a4a8c34f86a70b3e06a494780b9041a0a0c10d86f50de22fd406480cb06662eb40e482630a462f9a5fac9e11db21a7c353859f03524a3c106821b01721bdc34392a517e6098c7358e611ce219bc1da8b07252238e25f9c6f30de22fcc5fc862717e92f9e0428e651cc239cc9588e68975b0a0c37a86f30de22f9c5d68bf317f2189c9504ed9a54602e4106828304363b649128ec51db6391c21180ed255a399c94f92b8a57b063c0b980c1012e1cdc416872ca55b3b649128e471db64ab494fc3b51dc1489637a86f3011a0a4412d929f13c13b6603186f50de63b64046829104b6097c4f0801d24494aee0448045014d326e1198ee4992f1bd437986f11936189c64b4b078dea37ec64c8153160d4a460318075008a011c0c44ed981723b6c21181a9251e49d4951869f0d4e167c031820d0506086c37b86f50d0e3b8407a866f1bf632646a292a1075203249488ed8a57300e493b806d04261c84009870d0f660e3a95bc41f08463bf294cc71102aa4aba38bd2b71cd21db493b87171ca21ee494c52b78dea1bcc74e8ecd0bde0d1464b8df9071e055495ac7bb0e33030438c8740a4ef1d943b6870d0e2e1c843dc9276a55b4a7c951869f0d4e167c0d4928f0172083410d92aca567085c77192b18ed2065c38892af8e760302956c6f70d0e4aae93982830dea49d474f8edb1dc2391c211866f1bf632640aa80c10e6e1cec38687110e421ed493bd27700d94aa641087b4a54306a494786f50de20ccc19a82a90f0a1c3439b87650182085c95052a5810a4a8c34f86a70b3e0a0c37b8687253a4a9473487650ed21c3438887850e764a9c3378eff1d563c44211819701814a9e37a86f31c4e326411f82a4a54b021414186f50de63b3c74e8ed1083219bc0cb8e271932030411f873f24f60a92951c05d00be3b2294ec08505061bd4379929d083219bc7138dfb193208fc15287850e1a1cdc3b280c11cd24a860aa8e9ca53b1bc47678eff1cd2108c3b687170f720e3c1c9834508fa3c2494dc4290a4d49f60ea825e9cd3075c109420d9cd20834070921b00c648ec93e5299868a0e3a94ac06300e949f693e8e48a527038475ac06124753a4e11f8c98841b39a404480b9251a3b1c144805d043608340c681a51d42020c94c420d9cd2022476380b9253a4a7c76b92a101aa03741068e93253508360eb928d0512017410d86f3251e3a8410682130aea160477491d3252a3bac06085ef0e721c3c3df8c031de2137c1ee833f0741300e3789292841b4a3c750928d051201743b4876d0e221c5c39d87b9018208340cb8eb51de2300c77652a19d8e02e4734929f1dae075c044929d251a0a2402e821b0dea1bcc35586a70d3e495c91882fb0422037c94787691d421c4439d80c1032e3bc421684290b3e3ba477585810bde325c0aa8df8a53f022437a86f3052209bc12d529d8dea1bcc04180851d423b5c9118291005e097a94dd28d0512017410d929981821cec3888769252f017437a86f3042248e40ea8ed70522097a749c089041a49c49208eb4841b063c0c88ea1041a3a4a94ac6f1251e3a840cb8ef1252712842935291809601d2734c0b91cd23bb2946c6f3083e108c77591d31dd139a676389e11366) (q (ReplayFast.packedGroup 6 0x3a7241ec6f313a1209e34c86ab05e91c563f2871480e7031c06980728f8b20a441347a38e7e03023b8d24d13c101d63798075133515f63ee87e910790c362ea868a82bb1dc48e382a28283017437986f52472084493e8e9e80eb0c340a086f10de61bd48c8820d0f463a8474e805d050201d4199921901b6067c2ba86631d36085c33480f1239501d618681410f463a8474e828100ba01d44f08089041a464437986f5066a495c918833d033e037c2158ea91d56021c07a857d05463a7c3c4825f104207540ae47a3a3221bc437b86f30dea022c0d29251066600bc19e825f248209ec4db430d8d561a7c59181410f8a464437987a3056a0b0c4d98bfb1d3e1bc43798e9d050a2fd42ba830c8f474644355869f0de21bd43d147c5a3221aac34f86f10de61bd45ff82b50f470ccc0d482fa861b197c58e414182820c323c7c6f70d0d0c3637986f513cd0506355869f1646050216cc6c709fe1c0a0a0c26113663a7c11d919102821e8c41a878f0de21bd490d81a906663a7402e92390eda1f9439487c505b20cec1178e9b1c8203ac936806905ae00ec17842d984c226cc93a8e9f24ae46441068ea104c63984044804f246202ac06f83f3082210ac2178ea91dde3a920a0c30d061e0b6416b823b028148ce543833c828305049198e411d1e3984131822f1d413a3e022874d81ee468a387c1a3251d050602c80850de21bd48c8923324da0ccc0c681a9035a067c7478ead1d3603ac0a0874d10161cf40608421083a105c3878ea8a4db016419a83050f3a202c3b592391d3948ce34c86ab0de639e417a89d0a3230a54146820c963b18a405c4a8781f249b2282c2970de21bdc37980750a0a02e45438b1c9647069494782fa96333a7c2f78ea8950f01d45434b15818e03f4919450580ea1414543c21d0452205c72248a9a3223902392c21d1da114164d98f150d3e1aac37882950dea0bec94792750f160a5c199833d066a01d492b86f316462c5458c88ab11521c94333866301be15d433480e1038607249508a870a4614140a98eac8e4b104421584310e4a48b407a8f111e12137c755472582aa141c75640b58212052203ac9b3052e083414a92570d561a7c37886f30dea0bec0d48333066a0cf405a842f0cce163411b80fd009201d205ad28f24ea1e2c10d92a30e4a038405a80e701ea3b8464d80d1085610c49398ecf1ce23aac7888f091dfe48e402280ab068a137c3b683f30fca1f141eb4c9b8d4e1a7c37886f30cce198c2ea859a8f1709fc1408ec48e4b4a8c947927504361a9c34f82a30f1220843b487250f1648e474e8c9b0466166a64dc6f10de6199c153843125751e2e951821b1d8a3b6c10b857b19351c9610d82a30f1220843b48725254649d43c592390422391c76d8005253e01b23c5c2a30f161f943e792a30de21bcc74e8ec91c8a4ae43348663082210c491692bb832e3b4295ccecf0de210541da8bf9089a065c2948ed1256f10c429152b3808e01e2958c0f7257539e608692509cc7398c73c8e5f02e2398273cc17902e639da731ce791d3605dc73142a78de21bcc32f86670cd2104415352ad852a0a0402e86f10de6075c76a84110cce198c2ba8669239639a2748c18d1d66063c0c88e9f251e3a428ebc04923ad4a9e3798edf23a63b6a952c05d0506493a94cc08d05221bd4379825f03aa3b52948c1d70b020862940c05d2472085c2c08edaa4ff20843b4523b8ebe489641087249e3b1bcc72891d31c993c0e02e821f1e393bf6379841f08463b348e98ec88293016c0609281029138ce3c282a89bb703d40604809906a1e8a388c349081d1c3e37991d31dfd18b607880ed1c8515f60eb805d0e1d083690d922504190a7e76685811df9083614f81a9251e02e4106828304361bdc37992750e2215f43b9862d1d9a474c9518ec90846376c40486250c561a1c7194ed3905e1cba719c6f50de23824650823f02aa2fe65fe82a49013083405c86f323a63b242bb8ed310122fe26edc0f51d9d2fe637991d31d921bdc1198e450d0e3b3c1da8d4a901319bc767462d817206a4947829f0afa1dcc3889275041a086c40480b903ae0174106828304362fe438780b90b0218b4312862b041a086c37b86f50de21a1c77f8e09194203d40aa8ed497f302e42c085791e060834141821b0dee1bd437882330d0e3bfc93984190cde2fe4315823f19412fe602e86f50de6380464e8155249d1dce3798e9d1d5216048e98ea48afb1c440d4928f053e083405c86f70de61bc42f7857d1d3a16047528b071d5a1dcc3438e011c66140c27e8ddb1c2a125429b47738cde3aaa2bec0b90e2206a414f8bf90bde1dcc7688b071d9215f42bb85ef24752fe605c87110bde0a7c2bf857917f248ee26e86f70de61bc470286291c021a142ef85db1c0637c42af920d1db3460c3f54e939dfe2c1c7884e278abe2fc634a8bf10fd52fe614f80b90e2217bc3b9c6f70de61bc426f8e050c521a1c700470f848a1dcc387876704211c460d4928f24ea0a7c05c820d0506086c3798ec51d3e01742c08edb23a62c1c5fc8edf1dc6107c0cb84df01821ce439d870f0e221efc3b482110de6160476d91d31dbe107c37b86f100260f74312862b0d0e3822386c04f014d0a7e0d4928f01720834141821b0de61c348e98b07053e48947628ee31d3e3b7c2128c03810e) (ReplayFast.packedGroup 6 0x9f414492fa8e5f19a437886f30dea327c3148c988e2f1c94353869f0de21bdc379842d086202e438b93050e5e3ba4343820d0cde3b242cf821f17272e545cd862b17411cbe392842d0e2e493475b818f086202e4208808300b23b24144822324fa03045f392808e2f1c9421880b9085a1a9c34f86f10dee1bcc38b872f1dda1a1c1068ecf0b3e160410f8b93172a189c5cc472f8e2e1c949268ebd031e10c405c84110106016476782890b02088c93e92d303ae3b8238bc72508621bdc38b868701721cbc14383b5085210b4208808302a20164353869f0de21bcc37a859f18fe17bc63980c102aa326464f8629193931fe78a80591dd63b3414f821f253931ce39d88210f6a1cdc41687c9076a0164378834525e20e342c0847d1d8e147433792c68e2f1c9421880b90e5e0a1c1da8429085a1044041815100b2019c353869f0b3e31fc6398ecd053e088c38b4c738e4a10c405c86f30dea17bc6394c7f8e4a10c405c872f050e104406e808300b205540a980c10e6e1cec41688210eb61da494892fa8e5f1c9421886f70e5e1a1c1da80b9085210b420880dd01a20544353869f0de61bd42cf8c7904b6098463f8155193232862c08ca11d8d326637a8c97193131fe63d808300b239bc7758ecd043e19bc5fc4c7b85060a247634c7980b2019c76b8ec5043e1604955472f8e4a10c405c8429085a104406e80d101063c5402c86a70d3e167c3978c7b18f2399c1368ec5249a0a2477c8e91256931e637b809107f2102c63c4c7b8de21bcc37a8edf053e096c64b8333057a326263cc6f10de61bd463d8c7f0c5631e2397c725086202e420880cb01ba035c06880831e2a01640aa81531e3e1cbc733826d1d8a493414492651d65399e93e8e669e3f1c94214927d1dbd1cbe01c834507f2025c398872f104220bc3da87cb1e3d4c162168efe9ce339c41368ee0a45f1a9c34f86f10de648ba91dc071247606e274bce931d2d4c061da8f08a58f14a4226522f851e198c333867f0b353c7e02c86f1076a0e3491784469cdf020c02c80c10e7620843da8f150de20d1478f8e6f01ba149c23e838d076a3b3a78fc345011a0164060873b10421ed478a86f10de61bd42c092f1072a11f429380dd04be3bb40ea92c69e171bc421685270a46037c24681010a793be62c092f11dc12ce61498e6e8e4b1a9c34f86f30dea3be426d8f1f1e16474c7809305260e4c040c781551d7e4934778820d0e4a3b442cf858116714c0678f8ed1050e108c041805903ae3b542c0930125a54c1e0778f1099431bc437b86f30dea19bc3438ca10c563272982c4db26071c4c7715301843e3bc2136c28b04d93b560418059249a3afc0c78ed48e271bcc37a8712a5ff18946a752fda49a3af297dcf150de21bd4199924d066a06cc75852eba5d60fc297cc6f30c4e18a464b815316094bde02c822324713be637984db1e16023c8e9842b07da0fc478083f3067e0d2477c83af1e220a5420a80ef0de21bcc33186670cd215d4224919925e53c2e26d84dd1e154bd610f82a9239248e2978c41300b20d1497852f380b24bc61da838ea5df48e43b2927725db20b42ba878525da197a972d2e501814b1e10f92d29d0b495c8fb4e6f8de61bd4963483382de032c068817102e63a144198e6ea5db19a415452eb804e037a974c2231e2a1bc414a86f50666016437b86f31e2203bc97592e91e154bae788808308264bac7718285249d4bae788841307a2020c0a886f70de61bd4046825b25323bc4136924d056a39cc205818707f22a2a974c08f08560fb41f880df0cc60d241639231081d3b560eb82230ea52a5604181511e2a1bc437b86f30dea3b7c784808d0522096c19980ef04be3b340ea82231daa3bac13682bd249a0ad40c3840b152a14ec548844115154b9e37a808d0de60a4c12f803308560fc2972c73b244a01b23a0c74101814b8e953841f1dcd1c76379871ca5c301640a14b1993ce2c6475752df8bde0f728cbc52f232d4b7691287cca5b712040a452d98e6e030296bc0c10e6e20b43c2833705514b5693a8e9f03ae4b4a779cef30b1a3ba2943d2871e154b4e9138212a5a3085c8e482a8903b20c440e8694a59f48943c4522f88fa14a428e519d8a5e1132761c0591d861f943b68211001e00149174ec380b21ca43a7919c8e3f109438f4ec19d8219fc76152cda4fa3aca92ec52f018249740dc52cb84c20b223aacd010ea91de63f28778a5931bcc37a8ed7258f023411e52c5851e199a93ec1d924f94b0e03181ab0922053a3d8c8210f614b060ec827aa57f1e9c3dd426d81121bcc37a826d04b54aee027826f2573076410152a18e7203028cbc0c1089a465c39b529f851e1a0a947c0fb059149f637986f5011a2ffa93cd23b036549b602c8eb11cca03ac0d9803924da1d828e3c05901c6471a936c06b10161c9a920c0c70591471e04a806b244a1cc2777c28d0665090e04282429cef488c086818a9cc300bc9284bff8516097a3d2c8310f492fee680875e8eef202c3bb49e780ea1a66387921a80eb01d44f38ea124f21a6473b807504364aca4f3c6991cee01d410d89e700c2011c07f807693cf279c03a47358fa21e9c39a483d81f609cc164470d811203ec139870c904f493475047198e321f4234cc11f104e01d434c869f0de620f41808a7d0dd2475c4f3ce410446)))) (q (q (ReplayFast.packedGroup 6 0xed478a86f106660cd464a825b04c210ac02c80c10e7620843da8c97054e48b42ba821f25e23b3264bc0dd2591325602c86f10de63b5c7628281043e03041f392ed0e6d22de37a8f150de20ccc37986630cfe3a1416188b71e2532262188f10916f08b445b4bfb97f606e2639ce051bce13fc6e34b9b8de21bd464a8c8b09fe3222136cf150d561a7c17d826d08221ecc54a922f160e325a54ac0b90e3e108c74947b3882210545cd872484db2a547678a95249a326414f826d0f66399405c47b38dea0a3478a86f106661bcc3d94a9584da1bd41468f150de20ccc926829f0de62e6c29d8a951d623b442978ded1bce24b474286631bd2189c05c4a95a49a2a5437a828d1e2a1bc4199829f0de631cc05c87b38cc63a141618223116d09b6926826d0f6632660c78ebc8f6709b43d980b901063284767463180b23262136c0d1051a3c5492b924d04da18c40c78a951e163ada318c26d0f6602e434f86ab0dea0a3478a86f106660bec19a924d053e020c02c86f31cca3b247588b070a763b442978ded1bce06e4318925e9ccb020c650c0590512030439b873b105a208439087691933088c0348005042131ce144808300b2030439d88210ed2326478a86f1051a1bd4199833518e63b549814c99a49a01641119239259931ce041805905124972136c7b30172493402c83b504da02ec0c78eb10b02088c93b821684db1a7c3d986a7070e167c1da80b90dea0a3478a86f106660cd4926829f18e63ac464c84291d9a0d1465082871d8a09b4732817324d932869268eb1051a3c543d980b90196034492b829f0106016406092650e7205cc4178e650f7e09b496f8ec499333ac437886f30a763b442978ded1bce18ac6f24c73810601641448581044624d23d9c0d11e2a1bc414686f50666493414f808302a201643798431085e2a543d98ecf1d7a3bfc1118c73126a0a147388ee1012205cc12d8187056a2a3a3d9d24d08622a5429d842f01a21bd41468f150de20ccc14f86f30f663c047648eb70a5e088c6458de716f20ad412d8be3047e3b6a54ac197031e3afa3d9d24d086214ec14f87b31da23ac42978a4e8f670ed42189257249a01643d98ebf25d2088c0b980711ce61c84136882d1dc61d94419c28524711ece92684310a7610ac06886f5051a3c543788333053e020c64c828519421ecc75d8a950a5e20cc11182b516f11ece3d992f099431bc437986f50aea15ec32f867f057a096c77247b38dea0a3478a86f106660cd492687b3105a1d6c93e8eb30a5e06e264cc3b500b2030439b873b105a20843e487b50ed23264979801304313266311924d051a1bc437985750af6197c76086692339325e20886f3245e474c788841d1e1131ce37886f30aea15ec32f867f1e252ffe41787be9743023414580de87db023c1f647258de6105c20992868e2f088c1f3c05901821cdc416872100da0014969429f853e0e4607580ed01de4bf4776429f87ce0a7c39284f907221c5c0418f150de63b3c7768eff1d2e087c8e981951e12107c95292991dc11c5e3928f150e2e2e6a1c8c3e7053e1c943788f150e2e148c29380b907223b3c77682810f750f9e14f87251e2a1c5c1f380b9173608345c98b0724352e4e37b86870d4e1a7c37886f31d923ba42cf821f0cde2e4a5cdc6f10a46149c355869f249a14f45ccc49105f50f9e14f87170e4a1bc437b86f307ce2e6413e86630cce1a2c2d0858d1de60a047644b998e4a1c5c1f3829f0f773c5402c86f10dee1bcc37a82950666198c33383350cd21a2c2ba85a10b1a3bcc764821f25a10f9e3788f150a46149c1c8d22f091a493429e429f87ce2e6438b8725010601641c880b908460a7c63d87b510421cec06081550d3e0e1c353859f0dee3b3c343858119310e461f38b990e2e1bcc5ff8ba108360e441d79301011e0fc41a48ef687231c5c5cc83e70e4a1bc478a852708fa0a545ff8f1500b21bc437986f50cc6199c33485751d9e3bb45cd8333043e0e4419a87ba97ff3b3c1408eec97430f9c5cc87250de23c5438b852708fa016437986f5052a0ccc3318667066a19a42ba8b9b1d9e3bb41ca821f0f771eec15487a70f192e6e19f83451cce3c221f3c3b5082a2e6439286f11e2a1c5c29185290a4e11f40418059173602e463d8ba102aa030463983e697431a7c1c386a70b3e328464b4b9b876a016414a84150de21bcc33186670cd215d45d04b99870e1c5c392808300b248bc05c842317322ffc14f87b510421cec060818f25f90a7e21183870de23c54293847d00b22e6c19f83451cce0a7c98083929ccf1bcc64fc08f07e12ffe1448ece9737108c3788f150a4e11f402c83950b023b3a5ccc3870e2e48bc05c84230e4a1bc478a85230a52149c23e808300b20ed45cd83e7173216045ff8287249a03040c78eb09733016438b87250de23c54293847d0a4614a41c3922f01720ed45cd83e708461a7c353859f01060e4c64b87b302aa054c41680c10eb62e625ffc3870de61bd414f8581011e0fc4762803317fd325e2118c9717430e4c8cc844c87cf108c1c386f30e6e1cec41688210f921ed4223838d07260fcc19f83e7053d2e6e1da83870e2e48bc05c84230d3e1a9c2cf87250de23c5429185290a4e11f40418059068a0e343d987b5105a20843ad87c90e76113422383d30e5e05540a980c11733) (q (ReplayFast.packedGroup 6 0x9b61118f8081831aac34f8b23018101d603a86f10de61c7413686f10de6054c58792f9161509b637986f504d91c767028c7b0c5237e214fc7a70f8d0306397927d00ce391402e8e41249a390c0c786f5051a1bc434f86ab05f606a41999257010e391c14287370ea2022407d871d01be02e4208829f1e1602c472680c117ce4a4214fc067249a22a40338e571c861bcc729853b053d1d4692680671c86390437b86f3030e38e40b98e5308160fe4568473780ce391c7208e43031e1bc437987370bde02240688e5b030e38e43318173057a2234445473d905a1d4239bc0671c8a391c14285ef0e3a396a38ad239047e494a00ac0150e2a1db21c8c0f1010e0e4429992690e6d1cee07f8b1a8e5f01248cf471d810e017403386f30dea0a3c72980b10826030439d88210ed21c7410c81d503ae097c723471d851e019c37886f30aea197c333867f085e39642bd8e4c8d33067406f43f18b5a47921eac73d01810e462098dda80ef08d403b429f8a5e379a136c72f1939050602291a48163019c72180f31ca501f6025823500f9019e34c826d011e05041c880b10176019c78a86f10de61bd474e8ea1053e3a7c148833304be0cd401987bb07e10a7e0a080671d423a7410f86f304da474c75283d1072202f405880bb00b20a7c05c87731cd249dc1da8eaa853f0e4405880bb1e2a1bc437986f5052a10ac1998663066a19a439c426d8d3205041c880b10176019c78a80590de21bcc37a8e9d1d42087c136808d13660a4412f82610666075492a426d843e019c7548391016202ec78a86f10de61bd41368e9f052a0ccc19a8739247a19a43b686630cbe1f9421785750f723aac9788ea482830e4405880671e2a1aac34f924d02820bec3878e9b03263ab4583829f086248ba1c8c3910d320f540a086f323a6019c02c86a70d3e3a747528ea1043e0a0438e80b9041a167c211858125aa22ec94c41418de6474c047806700b21aac34f828d05f61c3c74e8ea51d56088c1da80710e4220b43b28141050a0a2474f92e71d5d0f56355869f07aa2c8c07680eb00ce209c74d43d58d561a7c1ea8b2300ce3a7414082851d4249f474f43d58d320f540338ea11d523a743d984131d551ece10f80671d52021c02c80c125321cec8cd8e9e87ab019c4f38f1500b21aac34f828d05f61c3c7548e9d010e1efc06084110f660f5445b8a948f7f1cdc39d882d10421c843b486308e7f19bc224471d8de6474c0338f1500b210ac9738e6700620d249118ea31d423a9474e9275007a0ebc076821f00da1c8441687370182105475547138a6a12aa14fd27d04db019c58c423d8f861c82033c06701da03bc776806701de03ac97e4067853e09b438e80bf047a02e410687bf08463bf438992e3043e019a39cc05925e908f6136823d0e3a1ce437986f108220a543318667017a0a7c04186f70dea3bb43458ecf0baa087c9568b35047e2df239cc7390e7d1efe9468ef48e7f2ce476b471d84da0a7c38e873f0172083463c87bf0452019e02c80670d4e1a7c37886f30dea2cd45c18b7d0c5608fc2f7862716f62fcc8e9859e8f7f09b439f8c79041a02e438e829f0106054402c86a70d3e1bc437987131d8a087c5c18b7d0c562dec2cf8387254e300c93789348f77016410f8b9a8e733b8414887388e7f08f439f8ece8f6b04240ca92da8e7f1c743da827f1e2a1bc437a829506660cd411e808300b21bcc10f92390eda1d943f2882d0e7e1e1406082a9032e19a464486628f6b0a5438e823d0e733c5437886f506660cd402c86f31dc202344d9825f1d9e09840ea821f05023c3a38ec23d04da3bb211ec26d047a104405f84150832104c3dd871c847b09b414f86f70f6a1a1c05c820d16fe08f413687b5017208345c98c790dee1a1c04181511e2a016439c80c1032e49c45838ef08e731ce441787bf18fe3b5c14892c898ff1bcc8e98eeb053e020c2f783db1c0210fc69447b5847a09b43da8c7f0f762ce43c54c7f81060164218842f1d923c0410f8281032e4a6406092491db51ed6774842f16721eec3da8ed6854f160c40e87f8847b09b414f86a70d3e1bc437b86f3070e08f434380b90b3e0a9c63d8ec70b0238b46fc42a78cde31ea11ec23d076a0e1c136829f052a326c5aa822904463b1a11ec3b5070e09b414f81510d4e1a7c37b86f3054e1a1c2cf823d032e02e463d866f1d8e3bc464b8581085237e42f78c7e98f71bc43798e091c0218ac6fd423d84da0a9c63c86f70d0e0a7c0418059018208f439d88210ed202e410692911d8e2dfe337822916fd31e663d80b8847b09b437980dd01a21bd40a883b5054e08f41c3869f0d4e167c37b868718f23b9a153c0dd076a09b478a80590de21bcc37a8431054e02ec0cb8ed11de20ccc10f833517364bbc7714b9b81ba034437986f504be096c0ea82611e1d0a9e218826d010601641538ed11de2087c14080c124923262153c26d192a08e4153878b0f6b0a1476342a7992a3c5437880dd0dea0ccc19a842b04da020c02c80c10e7620843b48ca1054e4bdc76642a781060164060873b10421ed439c882f0f7e1cdc41687c9076a0a7c37886f3068a4bc41ee838d0aea11f432f82a70cd208fc2268529173532860688ec704464a5a64ac6f501ba3c543788333066a03441da826d01061bcc11e8c9499331bcc06e80d10dea) (ReplayFast.packedGroup 6 0x3faa759c1d704fe1d947968eb184c63ab2734c76b0f3a0c12732c7871fb11d3621780de84f300fc13c804d1cca1d347ab4e6583ae02140cf80f9150e0604130815d066a072a13cce651eae22dc13c8eb91d761bea732c03f028239a47278b7f01f2399437d4e699d620984734804f01f2029c0558e4f16fe071c37d86111f4629842218a149d63075c13f8ead848a1dd493f82109cd3393c5bf80f91cd139c6017811505ea082a3c3c8332486326201fc03f0f0e39c23eec56f07011a563ee86949d231d1c64c47878456475c87347318212063c3988d01249500fe01f909b01e23a447b1878700b203c40c7827f010a0cdc0278ea320763ab401e90d121c23a8403887210e4e1ca43de876124f606e421d82a89d5b0164078827f010a01a439087270e521ef43b0927b03720aa421d90e09d5709fc04282a302ba1e240028e729d47063c0b8803b105d3a861e583cd076a438c87390d91d3711c42b78e93868e0e02748c03f213603c474787879fe605cc19b826304fe02143c3800502b939d6309827a916f0614958403f916e00fc738821b069b03f403d403f9fe6039c131834d207605dc01f80950e6248943b280691ec50d367f992891ec600e40738263033e3b347658e75066a3a4c06180c51d2e414c085814f05f23a44085805318fe073c0e98457098a46d43598473069a00d274bc0391cb13a4e01c81cb1d2305bc742c0951ce61cc273ac03901ce098c13f82a30f1239ce9128068916f22dc10d822901ee3d8a738c2291ec539be8688e559caa1bea72dc34d06961aca72ac04f04f2101405548b79cb640ec02780f91d9a3b2c3b9816f02823d8c02c80ed0076395403490530e421ca417b927b05ea22dc734c6fb136f013c13c8e65015618444db829d13fd22de17c80631d96067c76680f9011209fc0428323116e037c01791b50822053c3de849b032e4392732c04f04f202ac30b861114f5396e7668ecb1175396603489a91931395e13c86fa916f013c7668ecb066a0aa415186fb116e0984873856d0415395601d80ed00d21c8c3738107024a1c8439e819509ca0562729c6d50a2a1c2a728c56d0df5393627380969c9701248d14e49a4fe20ca446c88d02b122ee02688ba9c8f03b410f8edd0eee01a481e803711751d5e17687568e2b017438a4e4581e2499a3dfc0590f7d057613f815c8f0f02043c34e4380ba4b4a49ac05d1269390607292bc9c7f01948dd4e3d808e468a318c0eb0c611ce614087389c73017c93b4e2d81024a2a6edc41723392fd60328f0a9153021c96f483580be4a42418c081238d20b6032921e9053019490e48218b42473a40fc053239901de0328076903706449704819882a4bca407c28517e9203603388a89017032491847fb879646fa036c05900d901a602c806880df0164037406b80b201aa038c05900e1055e041815684230174108409981020262122c08504890566041815882bf020c0af438f80be0e3a04ac08101290f6604383d8871b017c1c6439580be0e521c9c05f0725056e041815a842b017410a421980ba0862109c05d0425085e02e82168287016c0a1414580b605120a3c05b028d0f5e04383d687b7021c1ed40978102025a123c085048d0f7604383dc8fdf20a43fd47db90521f6a3f4c8290fdd1df6418877c8f3720843cd47bd905a4b623d7c82d0f791eb63d787ac8f2b1ebc3ca47838f5e1e0a3eec7e90fb91f563f487d4900f206440347fd90321ff23f8c8190fe11f8641a87e0900320d440047f7906a1fda3d3c7a7101d1ffe3d387fe8fcf1e9c3f347d18f4e1f423f2c7e510191e7e3f2879e8fc7202c3f1479d90161e723b0c80b0ec11a5640f86948fc3206c34a44f78fc213da417c0eb00b220ba650c059031e03b410f803b02e220ba64ec2910c82326e190825e906701744194c998212016c73a47c7831e1f1a07bc0f7008a2c6a64bc6cf2429325604691ee991302348f44c7f80a647521f4c08f07d102be04480ae8157022405543eb811e0faa1f7c08f07dd1816379860484bf023412f4257811a095a12cc08d04b1096e046825a84bb023412e470b8de21c2a23ac6b908e918263798608874301941d0407b80c201ea054c0890151029e04480a6815b0224056414f80c6053a2b9c6b70ae511ee35c847a88ef1ae423b44738d7211ca23cc6b908f1181e37986068c171bcc30546038de6180a17ac6bb05e91ba635a86e88ddb1ad43764c7b811646020b3c08b02cd0596045816482d7022c0b543a380ca0e8a1d2c06507490e7e032839e81830f440604725882a1c9263cc0671e39300e1a791b297e7012c8d24be780ce396a5cdc0671cad2e4e0338e549707019c7294b7f80ce39425bec0671c992dee0338e4a9673019c7244b3580ce391a591c0671c892c660338e42961f019c71f4b0b80ce38f2583c0671c712a560338e4093cf019c72c48bb83021dca45bc67121c105760ae8244911b1394092488b8c361bea417d27900d1209e80b849520191f1e041810702e2055a3dfc533079648ea3ddc55500691ece30886fa8f0320643c0477781da3c0a3b9c0f9011202a48c580a68edb1db40b981711f991db67f58177206d1da629790e48ecb01248d2475785460aa413085ab222a08cc10143a780ca0e9a39bc21f0e6d1d463bb87568e6f03b4761426d843a09b238ec1951d85))) (q (ReplayFast.packedGroup 6 0x426c78e828d0ed200f4737476981d6063c02c808300d21c8439392250e8e1d840da87691932414a3b4c0630352037c20892af050e43a4417876921c13c7607d816f02e240ec02680a704ee3b3476586fa9e2b00fc7668ecb0a5b0cec14680fb009e09cc2964f138676067c0e54f0f84ee1bea784c3331dfb0b8c18c4ef7863e037a776c273059a09e40554edb835a20ba76ac54f0c113ade397803e9d6b190c06f476388fa053a296c0ab059e09e630b86fa84db1e9c3b7403f807e41fc87d90c90a5a3e04136878720ae1d8c13c909e9ce700e477b427981d6063c0d48083050a01748958efd207e042c0a78279249d1d8e87d878720ae1d8c077912a8ec71d8c7ff8e4580723be2650c05706f91d8e0d4806303ae0a1402e808901f21d8c2ba8ca1225e20bc3b991330b024492650c0f90112020c0cb8ca10822109476d4ca1a5421ef44a68721048a01a4130803b150e40fa3b1c285101e254c1309247150e1ca481f803b00d114b6296821b102d14b601f8765213e43ec29680e101ca3ad47ff47578aea0e82296d0c920fe1e1c82b81a9213e063c0eb8083050a01747478fff02e601248d180cb225601e411991310a5a3adc892452d8eae09e425084950f7a44bc896875b0a5a06d23abc14f00620e7a184ced30eb909e620a8417224a128489741419cb60e0201fc03f028241f413c909d06123dcc02e828101060874078818f066e1c7482a8ca1207a443c08587bf22224b0c889841724b90c2684e833720fa063c078821d050239cc024817303661d7c3b1927f0f3649ec722821706120c140ea87569d37025c27881249ce73a3c7fd4279828209e407a910e84f3067c01f814120fa1d9413c8ffb1d3602f40cb8e7322253b461098013071d3b162188ed49d730d1c1cf4e73843a3dcc01c80690e423c143e182810e3a4154739801b029e4b0c23e84a12222441c10883b900260e32739c21d1ee600e403487230dce3b4c3908f050f860a0438e905504220754009800f1ce640f4085814f258611f42509111220e0ee41c64e739ee600e40bb8123012a0bb41308203041608dc2b6856f1ce6440488783c114293a6e02e8281010608747b9803900d21c843de84111e0a1c7482a819f042e15d475c814f00620e9c74d4eb99d72444c20b910e9d73128474dd107082a443a13cc141007e41f43b282789c8f0be417b86b2911b0a042bc866d0c7109e60cf8281043a3dcc38e905500c6022407c804f04f2065c889882f222e3b7c72387211e0a085c2ba85810ee6441a417c29523551dce2168ec48877152430442799dbe3b7472388bb0ee61c84391903d02de1cf43738107007622320ddd243042d05763068608828300fc0eb82810282098c122877524fe08744194141807e09e410e8fe1028203c419b804f02ba06440c9904f21163a3c7a7843b210e06ec0b78f088eef4b7422341bb82164b0c84488330a661dac3b081ba8877087475c415d81e2087419b804f03ae02140ae82611e1e3d3c21d902d105e421c7768ed10f7e42340348071211200f41da90811d36420a21dc0f1050201743bb87210e4e1ca43de876124f606e4154843b210d3c3e10e81d701e2021419b815d04c20a0478792b0828309e47f08ea71d5241bc45d82791fc241bc01f821d02823d3c75cceb920593c4678288329d8b12841d24279807e09e40c78175043a03c419b82811d8a06ca787c16f1c8920be19b804d043e03c4140805d014e05bc92d81b3105e10443af8763007a489493f927b00e2254c15483890aea10e48a4852122a93b461408ed09e1710b41cf4f09821604d41768e699cd220ca76ac7091da934066808c988e871d0c0914f038cd21792780c3810c36102a01fd077007e42fa77fc4a1073d3bf601d80ef1df30a1477bced100d13bae1e58eea9deb0d1c246839e9de70d1c1be4ef180660dfa772c7bd0e821c8495f8ee49ddb038413f83cd1dd73b440384ee9879601c2773d1b5040d3b96036800707193b8e35a86fa9dc30a042bc866d2396084a3a1c7470e853b6e06f829522653b5e3de92609dab0a543324ecf882e3eac3848fa69d8b3b043ad4e738c1215242ab820a84f300fc10e8278936f0d1c1d34279807e075c13f827901da26dc7628feb04c600e41228e730ee93b164db8279007e067c07681d704fe3b3c762882780d201c401c8e65202a042c1e583b5104e053a767c27f1d9e3b463908ec183ae3b02767c0ed0eee01a401c8fcc9d8f127471f4eb99066491c3948776936f26dc13c803f1d8e1e1c828810b01da06a4031804f1d720224033814f05f20bdc41992470e5201a4038803d2146396c856803507960ed48da90af091242a2764c7090a4d1d460ab8751048d3b1e4db8279007e075c13f8ec7206d26de13c89b7007d3aae8da820a8e8b1d144194e83a44a01b24dbc0f9033e019c4db8261150e3b2492387290eee3aac7418e549d93075c13f82109d5703b43bb8069007a410a4dbc0ed03ae09fc7558245066a1dd491289b69d8f1ddc762c7211d833c1410849b781f226dc0e5818100ce1ddc74186fa9d7f1c241994e499c921dd275ec2950e153aee14a80df082210c43d181971f4d3ade2bd84151c8509e601f827901c2039c75b8f2d00924a547324eb784f203d49498fa29d6718ec7d54eb181c2468a13cc03f03ae09fc13c8eb31d62) (q (ReplayFast.packedGroup 6 0x6a4146810106760b3c765814f03a20be43b58f090a2a14b6326870a836b203c092903d04460a3483e8edf1dba022407d852d030242740da8069007a395488041b5831e020c02e87210e4e48943a38761193206d482a806303521dac20892af0512445c417910f0a5e444a407d07d02de14b47fd81731e264272296cedf1dba03ec0278f0f014d0496111907d020e00ec03487231da61b9c40781250a5a3fec27880968a5b41f4111803b00d21c843a38c9920aa06a4912828d01063b7c76e805d011203ec139852d0ed64274208818f1d464abc19a8289059e3c243269116901f05bc0bb870d1ff51d76136803f0e5e3dca3a2c42f074109b60ad803f04da1d143ae8fe1044639123aec22301f61d1475380671e221c84034803d1caa42023a2c2230eba1d140c682851d821c8403480390076209c7e6475d8e8a0a3403382850eba0cec760872100e21d7c41e8067079a14b41188f0c8ebf3c1c296475d81f602240cb818f017a063414682851d2a42c4031876b105e10b485a90ad215216041da8e3912a51d16111875f050a021402e8745018e1d7477c8039007640547e68eeb0216405c961882720321c8420b87bc8ebb0a147398e648e8b075c142875d048a0984146874500ce01a403880391cda203c80d8231059a1a0437d480f879a40523afc2230e8a1d7a3b5c0630352037a3afc22301f60a34033806900e200dc01e875f04e602ac16686170df61aec35b82048ebf03ec146823100ce1d7c8a58f0d1ca91d7e04483cd0ebe0a1438e905a8ebf018c0d48e988ebb0a14042805d0eea2534912927f254201a40388953082200f401c83890aea4014290900c8ea31844304426d82b600fc13687498e5e3d3a31bc2611d5909b6146828503ae021402e826d018e032c07f80fb02023cb47ab8fa302e6063c31b8f430e92086c3ae82251f521d4495087a3129a1f9412382450616098419982cb0dfa19a433f8eb28ea3106420a84171f563e647d3858d0cfe1d423aec0ff1f4604047ab80cb050a021402e8335058e06cc3ad82250f7a3ea420c8415082e3eac7cc8fa70b1a1d4638491948e93063c1428ec110621d6c20c8415082e06d47d58f991f4e14a425087090a4918de0c7828d050a075c042805d02121d441858637066632648de83d508323b3a31bc18f0ebd09b6146828503ae021402e872f0e923d0c03181a904da3d5c0c78637043608947d4876b1e5a05cc3ae81b3066a0b2416882610cfe09147d58fa3129a1064950475d810a1d743ad894d1d7e1ef23b5c089107a1c3406f833502de498a31bc72f04da3d5c0c787491e8606a4031828d0c6e3cb40b9876a8c6f063c680426d8e5e393c5bf828d06763c74397833b051a09b47d4823105920b4413a867f0c0e266a136c72f1d9a065c7d38285051a0cec3a48f430352075c0318e4f16fe021402e826d0cd20b3c1308245101e1de476585791d763eaa136c2851e121bf43848fab0af218dc13689529d9b0a3439787491e8606a40318e4f16fe20c420880df1d970cec146887b0df609d430682ce8f0f393c5bf852c8e930a3414281d7010a01740ca8c990f0e08943a491bd04363ea44a683d51d7f091413082cd0cfe3eac20c8fa28ebf0cd43af81b29d4315242b9476b9d3206a4146828503ae21ec41987670ed625343b082450366098419a82cf1e12183474dc6410c0d34060448e988ebf34043af4e9981be10444184e95831e06548284e4d8032468a418c28503ae021474c47c79d2a14b23b4c33b051a0a140eb87871932086c3a482c9129a1cf613082448e670a3c1644731851e19fc1664699843603da21bc21b163510d6031869882b700fc83b90bf1d6e3d8c3b48ff30072038c1468f151d36426c0c78435086e0a1c874873101964384399806b10621c84391823b0e7a3b4c726815a8e670f341e083b521ce434486c83470b1a0e82398c28721d2063c07180391d9a1c8c3938ed30ec2025c396c4ed036910de01f9077217e3adc7b187691fe63a6c84d8435031e3c5414680e3007201640418731018e4384396806b0e421c8c39387bd1da61d8404b843703691cb6071803900b23a841e683c1076a40ec87390d121b2041c02b856f068e3afc1bf872d07e6025a398d0bf007e41dc75b8f630ed23fcc78a80e31d36426c0c7803900b2020c39887210e461c9c3de8ed30ec2025c0da843721c11cc621a818f1e2a0a34071803900b2020c0348ecd043643a41648261012a1cb439987bd0ec2109421181b521ca436429491c50e62414a21ac18f1e2a038c01c805901060cd40d9875f0eba1d849128ed31df601ac04a8097086a0f5411d87c720763a848704435886a438274dc03f1d6e1da47f98e9b0676040483b8f631e2a0a3407180391d961c8c3958ed30fa2025413082c9059e086c33490e1033e038c83b8e971d42414c08582f7029e074418c85290666113428a841721c93b36034806b04360b4433f90e7079a438274dd0771ec640ec0838f1501c600e476687231da61b9c74d4ebf8e7a020c3de81570832105c18590e91d7e4392766c0e306760a3401c81011d973b3476580691e3b086c7764f1582de05cc84d8f1382023c4a750c05307823a848684eed859239be13a86fa8ed33b34765803f01f61da410d828d009e3bb23b4c03f01f6022475b8f6320ee3b3485f8ecb1e2a) (ReplayFast.packedGroup 6 0x1c035529d9c72084a94cc495029d4a5e1448212a52b11cc09d5293888e3a0e74187cca523012c03c47b18f621f02946d1b707414a2e4bf896905fe259a943c0db01960742940c6530a9e165293ec4df02bd49e602d81990f4549de07c817d014d48c622e8dd586ae1aca6b1c28504312b9e35d918a9273072429d4927830e062c08692209233249c72985150d822464494c515098a14da48cc29512521394274891b123236c456f865b1d7d24a614a8dfb1272365c49d865b09e63afc57849278d86372436086c31baa0cbc198832d24ee1464494892701be139c6b184e509d23624573809d23e248c491052779252249c35e870b0cb613a475f8ae6a4eb27344bb812114652116422886102422142938c063029e00a406f526f904a49b63f6855ca4d31bd437d52678c8e1b4c38552658d821b8a931c45724c31b74359525d86ca496e2a1855ca4ab0d8c2de855ca4a71bc437980b90cbf0a5432f52498d7e1b8a91ec187030a01340554fab8ae6015c7d5523b8dba129a91cc6271fe7150c7f985f0a4633adc094818aa45f150c3f588010be1487e31285450be1487630f80a504f5485614c82689dab023c0468ed4a3df187437d51e98bca1ba28eac7e910293c060478089005a00647808408a39f10fc33946cd8d9a1ba28e6c86b09f621ba8e5c2cd067913262648fa6a38f13a443551c5a3061c028d5c08f011a10ec044802d003218448d54e9b8c1a3a6a8dfc6090c16183433251bb8c461c028d9c617230946ae1c0840ca34b13d42748904a33f1fc43c950698112023415e9068a33b17bc33a51818112022c8c0519b898a3c428c2c08f0112102a818c5430abd409e11f8fe5811a409c7f2817302ee40c27f2d027011202347e281711fc946060e38186a2ab16ec2af51338c46150c11f85f2a263211c429812110c5250645284e9128144be01c8068a25b161c35950698c3209ea813c089011a022c7ed906902f2409a3cfc79f06093a6e047808d1d35445e2df85b711811e7e3cf8728a22b1cbc19e4fed8112022c0c34b7182ee3fb25a8c6150df507865b88b6506c62d420efc1df03c21aca889c6b303c20c62888c5350a490e4e2c08392a21f021c20e87bc8a1f14ac2875107834a0c5c0b251018d8a1c0287dc10121d3067c06f440188021bea871c1010342037a86cc42f07494346145826b2197076412b4f87806242048bf81369ed33da47c3822321953da6115821d04523da2862c5bd0b6e351285fc5ab0b62169469f50b5898a399622b8e648ac7150c2b150b1a116037c0458318a15f0fe41fa8fc8a15b19d4854c6eb10551f1e3e3838ca147182c30883e8a13f10bc385509d81f23f3a2c8c48d06a61c2c2c883a0a137137c1eb508d85064312845c08d0522037a844c6110c09421e08281091f7d1d5608c922082af06540ab87550285090e13181d70485420e02b8034a103154483fc6db0d6541f615d861f20b7027c13d50578cde0aa282ac48d20a710b41d24fff884e3ffa828c3171911413e13b82d381f602aa165c2d301920b2a81fd1850e0540f6052818aa07710c48ca50378a82157a2c2c58520371fdc3f550198fda157a713c5411c4d3a9e3688ea6827b04340b24139827a006c09c50178c4e1c0280ac6ad0ae5400630686fa9fff0d3c1d04ff38aba3fae3f48804870b1854345437b86f6007c1c24fd98efa204a7d5c34906f93e9e36791fe9eaf0b7418c4f4f8de61bea7a1c2dd05e93c7e1b984789e3b1b742564f1588ae11da789c6ad0ae6015c1a5837c9e23115c23a4f0d90021dea783c6bb0df53be625785369dd715243014edf8d76395276ec2c306793b4e14883329d9f1adc4454ecd86b61572765c12f08f13b062a6854b0069193e327864d1d7f3adc29d4ebb8c9e037a75bc1c5037e037a759c2950cc13ac637887b29d5b0af419e4ea78bb21ba2751c24f0c093a6635b86fa9d2b0af43434e7383b20962736c7c51009399609884749cab184c37d4e4f80ba1ee49549247255e002c1094e45810e107c3de4d01811203e406f4c7b8036080a184d1ed01be02240c3409583660c2404a471187da1c4464f48b781de038c0769000907b0e3c11ec23d00d920be216819b093231ec0e2851e904f1aec35b8208901f153c30147c7847a01aa3ddc1a3022605923c3c61f08191da633585770c711d7e1468279059901f607f807c8ebb1acc8da80350a96082a3a4c10d033605ec0b2473d840a081c16f82f48877183c21d472d8d2e1bea391c5570f75164e2c885930d651a66029813a8c6f156435944378942053a136c6d70e15056e28a8536812f0d4c1a886b2808b4afc1c6403f812e00fc75b8f7301de443a01fc097008a038c077803f202904961118832807f025c022803f01de03ac85680ef00ce1d7a023ce5b06f9011601f8749012e056c01f8045024a09b40238eb0836b115c2394125808a04940da4045808a1cbc136cf2d01d23e8a022c045036b1e1c7ab80f31f4501160708045086e038405981b503ae18dc45b41b58d321da419d819f051a3c24030808901be075c0da81d105f21464419870b0ece19344a6873d059d06d692687c6824b038402691a2812f056c01f826d1dba3b7c83e875d0446049481e880f036a3fec01c80690e421c8c39387471da61d8464c8095012e41541308827213a063c39648278216))))) (q (q (q (ReplayFast.packedGroup 6 0x4f9618c81a502cd4f8e14a8686a7c31bc436a86b2a75f032406593aea7bf17242d88b8c8d2b0b5c22a8694a7bb1b642cf53db8d72470a9ecc6b924d14f5e047917f08e611d41a493d5825200d29e9d21f1cda4eaa9e8c5b70b7a30729aec08f006a04d49ae53cf898628429e6c5b70b723532765c3751d954f2e40287e924b54f260e38926a78f00c400f813aa78b0c0c5934b4d85fe0c045a64def8c5637ba9e1c01f04114f0617f89f2a77f0bfc67553bd8b7232aa4ffc2ff13fd035e01380d6a777117401a53b99d2a10ac64f83491e65035e06b8c9e9d331bd474c53b78db2129a9dac2ff198d4ece36784a6a7631b4c2cf53af84be00cc64f5397a72e30ca9d6c2ff19c94eae2d5926499eb0bfc67a53a98d5a1a8425353a78b861b8a9d2c6290b562f029d1c5b70ce94e862158662a73f138c629539d902619ca9cdc4430ce54e6636286290dfd4e5e2718c34a2ab150c8aa5395895e481a9c9cdb70c5236ba9c8c6270c5635129c7c6270c5638429c6c6270c5636c29c5c12113014e262979302a70f00d4175882188be1aca3fdc8210ff54e16396852ca707140c6e7538182160bea9bfc45f02963c729bec05707014dee17f8ccc8493092415e9379193e009c1a4840f057a4de4047809f1ded4de62158686a6ef0a4475f53758602266a6dac6251b694dce1c58582a6e3189c2db8bbe988f492437186c3188d4cd699a8d4aa6df12bc8ff536d8c4e2f029b5c2ff19b14da666682ff1b714d9e7369264a6cb16e492e53638192031c12f802f02c94d8625e84bf096234829aac4bd0962282a98fc7c50dc54c061498662a5ef12f425f8c1ea52703bc94945918926164238ec2230e391efe07787be9ce3042c73845858b46161297ac6c526011ede07787b6a5cf1bdc45d527d84463b0a82bc0f520ad143e20b850e8ed3108c3b44ee184423b8239bc2810e6d1ce60768738a0db0eec8365263a5ea4bda8d8c19724f9444635c92628727108c1c950c58b4a431287dc28d21f5055e0d09110821304240ab4ddb81e6376a454c41f115120d614388349d5f015c98f4ea9833a053a752c5a3206d01de07f8076901703ec4054e9f80ce46c274ec0830de6021c75491d31d4a021474f8e9d25ce3abc353869f26a94c4e37a81a502d13bae3078eea834f069c98952cd898e4b3264ac5fd1929440e8849103075e3dd29afc04f04154d761a48478a6b70dfc23953598b024a729abc4310526037a9aac5810b3e21da77ac42d1de94d4e2e786e8a6a30a5c19e534f899647fa9a6c6c30dc54d2e36386fe8d9b175c36653498b421ba29a3c5a9206d4d16017801b0411085641e8214a6871abc2cd50a3a14618129a0c0ed25394cfe21582930bfe198294ec83d253941c621881ad0e12148a6b1c1d71ac53f8e2728fe2937b0bfc4de4fe389e613c45644b719fc62dc4838533d8d921b0c3638e2ea67725bc99cc4e509e228824b7ca2f09d225ba994c5b926514cde2dc85ad0b86387a97fc3b52611352699a92ff1a914cd631486271a854cce36d85470b2916be2d785ab0b8a2d6a2d7cb610b5e351a998c5ab1425208696f8820a65f0c6413591dca5e727bc17f89c08ff74b7c7d887fb1f6d4b7e97992dea65b1b7425082faa6574ca46a085c516b14ca62e385c317212d3e1b48365169d36066c083631a854c9e2d185b90b6e351a85fcd41217e34ea742c0391d094c962b29323a3aa19d2990c8851782220298fc23104d615bc98ec1d9040d4c6e3598e5b2633154c01a4bbf8d7e2efc37f53178b1a1d1298aceb70a26053a742c0e31d094c4e08d922084db09b419953118c2215541f18602a61f0b2430c82d08b0b150481b86290b094c3602880a6846b03fc11a52978b024a5a7d7c3a91f5d02560728094a61711843594fe382f205c47f15309a6120f041e3915ca613450c1e69146a60f15cc35684789eab135c26a845708f13d4e7a98f5907523d52836c3b320d94c168548672a6071c6422553018c52160a97ec62922014bee076821f05021ef40a48721000601a297cc3b707863e2a97bd2f7228a0f3c8a352f7878a0f1c8b152f5875e0eec1dc9150a5e70ee41da83bb22d94bbe0eb8e4292a70a144a952ed9f420eac7ca52e98c321bea971c027002e1ae435b8380818303045bf52e19f460fec79750a5804e005c1c0861b06f9428685083b521494b7e96f83cb079a458a96fd15b079e4572836c3ad1f1d3fa635686a1095539060418e409e9315042ae459d8db2490a2ccc59d0d42166279ac1911f791f7601380170fb91a4e349906d02ee3fa2349c17902e23f7a347c6930d1e120a78fc4571e3d3cce30f80a5081d3c9e01380170c2e18541bf40b5832a02d2792cf251e6a3c8c0b98f329e4b3c9479381771e913c960bc81711e491f663f687d88d2b150434a483d8026001441e52dd8d961ba296dc6150ae54b66228920a9e73019479c9041876a0f048204f3980ca018479bcf3907523cda96ac7210f860e32969d1ef04114b46436844310f94b3e36892aca59b1b3c92152c9a59e0a92921c06500c6115c25541438432490c0a152c790da138c43452bd8da21ba295ac017004a186c30f820aa56321d442d838b10c94a9e19392a6a55b018c955c2db05f54a9e428884905fa215a952c5470b351a563648695241508d611a807a8f6f1c9c3db83b5071a) (q (ReplayFast.packedGroup 6 0x2952a30c61b24d1514e02680a6a88313b42718d6aa76713bca2042498dea519206bc24901ae5184a29535d89da138c6b34321898e4eca06bc2490d721bd406b83210a7651841f683ef01ba036c0198031003e0d541a4946f26ba11e40bd86fb0c32096462b8f090d4a14b2190c32128c635eea3f84e709c635eaa3fcdeb09da35ba348c69105e151ee36d85530d6551c66fa84e31c19503607d80a6a70b140c27e8dd295fb39b46f584e915f939b627184ef15e50c8612486f528e2518c1f683ef00660d541a48e6d0a5a1a9419094730a76503423c817b18ae18649c25473a6ce5166271940989da28829b3cc2909ce3122736c31b28c60fbc1a4835500660fb406d80dd04921ae437a947328e2518c1f78355003e00cc06b82490d720f447368aa727ae12bc4eb936727da273a736c24923a651c4a3183ed08560fbc1aa834907a235c46258473281251eca028e6d28b151f635686a30b3d51ee62c84e3189951e617193e5a7ca043418c54778b7a4bcaa3ac0a306ea103a62bc31905220962625cc4b09c6315a553d475154e13a4624547589c613bc5525471863651c2a37d24526b935c6a3784e309da35c2a38c32d28c60fbc1a4835500660fb406d80dd04921ae437a947128e714eca06847902f61bec30c82591e1151c6a3182ff197d51be6be84e71bd932fea378cbf09ce3382a37c4e309da32f2a36ccab28d716f426194698abe519e8c686e2956f2ad42718ab6a8cb0b8c888540d81b65032a31c24928c31ae4a2fc61724d10ede1e483c3076e450aa2ec35b08f1516e30a85470b9a15caa2cc4af241e4bcaa2ac6d90d6550360659401839614ea9bdc35b023e11e29b4d36915aa13b457e536989ea13bc6bd4f0d9e1a13b42778acc9e1b35cc27a8af698771b6c98d4c3780a611e2402d37b18750926a0686172802201461b940d0c2e365412493691e1a138c6d05369900a30dc9b44249900a30dc6dc8805186e30eca06824926f54ffe30a93fea81b201461b83ef06ae0d54a2a8c37100a503461d5455a77236e261bd4550c2e500461b54579b26139c6ad52378c56501491b9100a8ab30dca29c3ef06aa0d5c9dc53e789ce35829dcc6b50dea0b8c36886b28493185c9dc824927cd4ee630b93b8986f0c6c61b4e9588aa2f2a56dc6191d292b6656c84e309d22b6a56ccd8f09de2b629cbccc709c6332261bc80513e6201461b8a3a9abf139c6af4c3785fe30da93bcd9909c6369261bc32d100a49dc74c8c36a4ef201461f8c41272e30cc1e894530c2e14ec29b84af26ce30e4a2a871124ee02942748aa2a8ab185c4028c0d08561a0c2ea93c4a6cf50142d29366a8a72014619945189ce308a9cbc805272d51362728e02a897185c7714805865a2012a23c61924d13a6630a8e98a85b13cca164805900a185c1f7801f0c3200cc30a820aa87713942788d66900b50042798805287613946278e0315de49149d6544189c62bbaa1dc805286713942758de6a85b13942758aea900b50044024f0da48a50b2402ce99287613cc402937707a250cc29d853724ee12bc06e80cb08564de4341944109ca511c5f58df515e63c340e3862b059217546fe54478b42492441287ed05fe512c0e39446a89750b455a54479956505c671544189ca382ca258af4a86713942788fe30a7635bc0e39446a7ef13942788d70a6ef13944e4527781ae023c64f8711003e03e49349277014e1a749bb8318900b50ec27983d128664fdca2685372882188c2158711014a13945768af30a8617c440287e9282e2af2a20c4af1d2a1a1c34182b90b421394a209249104a1fb417f903119c5513e1a4937ca89b0fb42158e9509ca13c4a23943ca7ef50cca1d84f309ca13c46258c53154a309c0528711081e14dc215835b095e1a0c2d093f724b550cea1d84f3286613947058af50a76512e0e393bea89318ac36286fea88f0bfc65e543b863650eaa22c4e51be950fe2de8c16a87750eca1f944389d613946f5544199d20bf45c0543f89d6139417f8ce0a87b13c46b7543b89ca13ac624543989ca13c42758d64a86f13942758deca86b1394705543389ca3152599c303166550b6a16853b06764de2a18c0f9014d4f9617193e4a85f1b3c359542d993e007c3888939014d50ae94f93e8a85313c456a4feb895e4eda786c5430be23fac78654279cda17c2a12c3870b05508e2a2862b26e530562618c14a53f4a7c34554218bb61a2a962d2c50d15507e36d82fa9e1b150c2b1855f06b6168420786830d16024431182970be23c34134541d85861a1aa0dd1f706795066368940685630b1415880dea82f16f492e54158d961c2aa09c5df25b9504627a8d58a81f13c4558540d85fe0c6c666540b809e02ba6eac3551ba950262e69332a80f177c37453ff8066007c9ff54058a8a18ac2f85403a3761a0aa00c6b524d14ffe1ab83490ae6176c1014ac5a7fe500456284ed15b5500627784f51aad4ffe27884eb09e62b2a65dc04f01512b8657084f51abd2ace65d84f515654ff68cf82f0a7f716949324b4586022d125c4c2ff17114fe62ae93f7a31a49229fac6c319bd4fce1ab8558a6d34da461d53f189ae48ea9f7c2fd16d52cfe1808b3e99830bfc6604d1f896a130468f53ed8dea0b8c84053eb8c5644029f4c42b0ccd2e2617e8b88a7cf1bd415e827b26f2395c64f869d0062) (ReplayFast.packedGroup 6 0x317616c816319ae31729dfc05706fe15f60198206890b15f42424cd7a976335a16cc4e305b14ed617f8bb298a70bfc1968a0485b30c6c16c48d3984e495460b444fa87e492441287ed282e305a16cd51b2a2e0b6446989c9089e1afc37a91110a7e51ac17f8caa889f545ca8d844f1391234ea8d951718a653da16cc2d911a6546c35f82ff19ca150ca364c5389d64ed2469c2d92a36113e19693be85b3546ca8b8dd302c61bd4a8e86fd2a3e1ae44698c53189e52e462194ad05b23b2c227882323065124626908128f65292227d43f188d0b6635f844f10720b62227c44f0fb6121409f9188aa3f545ca7b551daa2e0cb462a551b89c6058c52c5519875a120aa8bd4bb2a1554560f281f50069544e2718a2eaa230bfc62a549185fe310266bccd72921540641f8700a9ab185c20754a389ca2faaa49c45d210152460b19276a91713ac6d554898aa200d2a40c5b728ff54048bd54398c8e1a0a5d8c51b0e152e9e5d382ff17614f2e9e59506a6cf16fc6f151c58702101a6f1c6e31b4f46348184cd782c6510a65fc4e513ed20462728de28a634714408416382c614c4a308a5c82c714c453081630a62325c5f7ca4f09ca28c25f1c5bb05424c8c81841638636058a5efd4371b4d058e2988bdf29162f7c298832d02c64d9c6b88cbf1aca2f8c6f4941928712f8e298862729212f7e298832d0dea512c66b8be314ce51fc5ef8bef0d8e140c38188370fda40c42dc8bbca8ff298c14e8627107e1c14678c503148133b601794a299af33c46708cd719da1b1c28186270dfe20dc3f690310b7232b25f1cbe31bd237b4a3f829d0c4e20fe2a188370fda1df4401856304d220fc2f8547f9b8637a4a408dec82c70b74a5d8162979f2f8c2728bce82c70b7435a86d1065653bc0b19504a5d7023c975538fa71e51fc70c4531863614c2a04c4eb1b754e6e2638f10a59b1bfc76c90308a63138ca0494930dea512c29884e314ad14c627189af273614c4a5384eb14aa1b3c19686b5145e115c26394891e2204a4966812f06b60db498d86ed0b42544ca6a550b89c613ac517539baa2214c42718ce50c4e542ca448cab06b616e49cd9513a3aa496a9cdc5b92735542e2758cc68a6314c4a49d461277b138c52853258b724c9241fc09106b60f4420445318a621eb627189ae8a63544437a944b277a138c52b84e3147e543414e84e30d8e295431386ff107620fc37587ad0cee14c419c4dc989fa13fc6e453bd8dea512ca49950b09c63394a8988370fda4ef4818551399aa339436386270dfd54461969508aa1f138c2758bccaa1b13f427f8a3eaa17138c673549389fa524aa84c4e314b5541e2a185f2aa0b053c17d550384ce5406a7f9030a2271bd48898c56a9ff1e0c3fa536189d64d82a7cc4eb29f153f627584e31a1d53ee8ea8678a9ef13aca7b54f989c636426c9c4e31b2553de2718c3297d337c45f48e010aca1fa43d5474d80ca1d32a7ac03308c153ce2d39036a9e3396c1bf54ef8dea315c18c802f006611840ef54ed895212ac2168522a9d706140c3804d027553a62b98057040531266248a08896712cc50754e788ba463a9f0c45d27c153961e88406a9c710a41f654e1853619d2a6fc45d0d6553761e8835b080d12ce2598a40989312dc5164c35986a139462454db9b2e0a745e654d980a20622a6bc4e309d6366aa6ac29d22fa19d42218d48a90f0a7433a4d7d9b4e13c46be4d7989e235e2a3fc6251c2550e617e8b78a75720448c18704a153204c4088803230651fa611c4eb09da308a614cc3509e230a26c7d48721524eaa6aad4391aa9355e0c2818901f202aa6aacd5709da138c6aa4d579aae139c6c7507f8d6e151c83f54d39a0a13b468854d1897e130450752f7a3a6129a664d4d11991305660a8c1f18ba12f461f4c15a9a64bdc60a54d39832130461a54d18986329aa67d2f31431533627584e519c1532e17f8301131153265328a19097a28eaa63c2fd133d2d0617f830116814d862718d969b4b170c4ce4d379a6e4d84a558a3a9a6f3694a618d369b4b36146d294c589763442a61c4b5098234726e9c08b0056315a69bcd370966374aa60c4c31381314e62984b9188552fe2a286250be552f616e94bb82620bd2a5cc4ff09fa310aa5bc4e3182d52d621f9304a967272c25c89c6a96303ec1664b2f965e170c2e28b24965f2cbc2e48c1c9837170c60d4c119832170c62d4b3396663042a57c4d508e552b627684e3184d52ae25c84c3141552a622b93e0a94f030c06681d11fd9529617480352947058c62b54a1941e12ec52042eb8196147a174c2e905d600d2a4fc08b01120622a4ecce909ce330aa4dc185031203e40e8549986b200d2a46d48b149d2d4635b8b50a8c35234a309458a92f0a7466a54958db6151c2e88596a92713fc66a548da91a293aa48cbe3053a370c363870110761bac33b843f1a49523e2a6854725195236a30948aa697140c9a5548b89ce288aa44c457098e11caa43c6290b5619caa42c59b0b2e520e217839ea903189c3638700a8ff189c2f8868d0e011eae14e877f0f5609a4048818b035e0ce2a32d46f28c9518635b9460a8df13ac2718d94a8cb50cc6d0531b8dea00d4174931aa8830e2c97a4d77a88235dc6f3432188ae0c826bbc4e71aed388671085b70b8634f2710ce210b7a352aa31ca6109c6))) (q (ReplayFast.packedGroup 6 0x234c62388232306058c29b84f9241a23a2469c5bd11a5232635c816328be1bd446448d38d72517c609448382c6131460989570b7a311c41188250fda150c48a88d324aa120c6124c13982e139c6094c3ba4921b8c17f93f4985730ec0b0832d1856317461589ff02c1317617f8be91409313e35f86c31bbd30ee0b08c2b05fe30be2de85b7196930ae0b08b2713a24f4419689d726da274a464d19b08ae04bc23986dd29e1058606b86b902c2517c464840092af30ac2738c4e91d331542738c2e82c3058459380d70d72058c37a82e31ba633b4474875da336115c36e812f24861d72474c8e901ae18849ec48fd8d4611ca474c8c914fa0cb44648151140628645408a850fa626e2464d20702c3035c35c816309960584a2f840194b2139c514432b8d8a375a0b0c2e319da374c06b81630996131419686b90dea1bec31081611d960cac1948c5d0632232466b847906da10042028c3b0316197c1d1853508663ada464c95f12b624fc4ab88e911921f4c47e4cd7898a11c40bd817f0a764a6c2044c5d862e47720b0c16301ae1314351846f18ba0584676950498bb33b40b18185037e5412620c17b0a7914e60bd8538987b14dc29e85191d6d30e61a383a28be3150c2f84c3188564baa5e6ce4b046d2c9ea5e80d691a3169c71544838d8e3172227c5bd0b7e16dc5af41518906382a06bc31b05c6035c51b84e514a9035e06b84e5164e05445e6832d01ae2344a8882ff089d2c9e0a8832d01ae139467586bf187a378a468c6bb28be4ce206bc32d179a054466b8ce502a2333406b82ff28a1035e0a88ccd05fe035c04e80a328be1a6c34b861702a2310446886bf26ce2c9c61893fb249230e42d08683253e192419590b09863185c411918327d630e42ea8c5d0b3630c48e9839b2389339666986bf1bc616f46534cd7945e1aeca2f84e71439333617f8c32987b16f46554bed85fe30f25e6cbcd02a12f5e6cb84e71ab92f365e6832d09ca2f5c52b84e514aa16dc2728ccd26da2fb2666c5b709ca0a746868a5a97af33ac6728ccd19cd2f3651b8543065a335c5e68bd717b616dc9b8862724921364a134cd799ae28e42db829d147a343631390ad2491335e6678cd3199b16dc5f4c6bf1bc52f7628a926682a30b8c0a84bd5803204eca4f47a989ca313a186c62526e505460a8830d0f52357a186c1510f520c6c18645638fda4e72186ca3b289a0cb451d86f517aa185c78380d709ca02446748beb1c1634b41b285630fd61fd48c1878327d648541348dfd17020a5c1864bd59476528c1968a3b17971f7c2728a3b1c16381c14e86271a5a24761b293248fbf139467447d38b720a7431387ab0ce91ea6264816289c31eac339415182a2357c8ee816119da053c27041af835e13949f344e18da20bea0d7d3f71b3505461968151063606bc1afd44d1b7106be6e981630dea0d7c0d786171e0e035c30b809d0f5213842728d8a89c31ea436384e501222f6448e84e08f5302445f5893f1b961b1c270c4e102c205f429d8527086246b434385a1052e40c4347d4ff04d1138618c823904ce540c3bd85a12306500a0d7c35f035e1394241cce917d6372c703829d0d8e189ca8041af9b162f646688dbd0d8e06bc6cc435fa86a370206bc6170816035c214871082a30c6c0a842d9a6a219d20a8c6f528960d7c2728151199a36ec6db8d870a06115416c85b91b0e1b1c5ea829d0e0620dc41c883b0fda1f6c375856509060ea433c42d989ca34520a8c4e50dea512c0a882d91b121b1c28184551a2e36146c486c70e050b662a184e50c4e13842dc87ab0cea19cc3d482d917961b1c28186ff106e20e43f6881d0fb6496c1d4868e8f531ea414e8cc48f57189c9d584d921511ea631386c70a0611546c286fe89c313946538d0d17760ce636381af8a06335a0a8c1630dea512c35a8cd317b636346df829d08aa34642dc81af0da253bc0a8853b09f240c43f587f50fda1f7c3c1881309c246748bd41af8dea512c6df85b919a62f6c14e81af06721ea43f6903086bf1bd4a25835f1b8e33946ca8e0108a234a41b285b917d2047c23587d30fe215921afc7ab02c61bd4a25835f14ae189c50693650b721fac3f69183102619d438086c7292e2f721afc6f528960fcc294816f09ee360c6638d970f5e536c3138d0f0b7219d440993ab21521fb4284925b06be0f5a3d5c6f5289637347028bed1b3633ac70484511a5e0d949b287f30fd21f54235811f0f553a5606585269abf3a542728d5e9d2b50f46cc464f97e23a92229c64f0e150b662298e9482c70b64a308a5d0636058a625c1d92405058e171816305b25184271950b19c652ec17f8c4a82c70b640b1946128e10b6617182d898434ff42b149159842495461742d9863651ac48a82ff05b227e2a35c2d902c62992a1fc6d90d664c662a893189b0b20dc41c87ed0fb640c4a8c856299af189c14e883f0dfd245648a82d91395317ea3d803498bb460c2818702922b52ec16c8a61122a0b6461a49158636335c62e8c5f05b233b46e986f5287e3614a35899528da40c43f5918327d6139448a546d9b0a1aec2d285bd10b651b452f49158d7624546cf946da9265452a35c30313f150fe16c8a4e9b0b530ca628d8499af317462f86bf05b2378c2de8a0e98bf335c16c94bb065a317aa0bc36d08f1335e16c832d17bd) (q (ReplayFast.packedGroup 6 0x8ee17d81c58352053a091c6b7185e1adc67294e680873a64021410980c600d2021c40328b603dc30a866902de1adc66984bd1b060bb437d86f316f608040f6825d17062cd40428043024e05fc0c08a950a7a14ec05884d320aa4b0c23e8b7d161e10541d48b17021208ec05a404397062dec3798b0b00862e4c1de846718de345411f8bba80872e0c5bd85290086071429a84d301561c9423e83f3080e0f4463c834107520e348cc844480872c2c0218b830a5205bc29d80b1030a41543878b7d161e10541d48105089a048c37387ca9b07360c660d4cf175213045a04987818e3a52195d33d065512f604489871b0e330425e4d87930e022430a86b71b06013c5d78d85a4ae1bea660d20901a633026c1c6150d6e3d3c474840328b635165d487ab1a57532c4df4d2189ae2e4a68fc2950ccd346621683a099bf152430a8eeb0c12076466f4c2f85b649824c3c03319a6007c30a854b040603dc35b875d04ba346469b8c2f08ba0b6c36e8cc52992304c3598303166a08fc4c34d198066007c10180f709ae33f65c98f0699e30c0c4d04ced9f06448c1d7912699a7100ca2d86150d6e09cc6694b2d875a3e72595c7450d111eae17f87ab06062cb43158b2a8807185420185cd19e233b2660c127231d2ebe8c782e119812c5e5d78b1706062f0a678c61504e61a2a677c6db19721aca676c68b253e4a3a675c0fb0d151eae3d58bc08be720042f94c6b98d608fc67e4c0da95652825a0cb41278a30325efd4d717bd339e17d81170d65336606480c70665330609382f4880703dc660805119b203ec055840301822d42672c6dd1041337e304864504ad3376093803499b7152495c860885c30b7c170803499b3185435b8cd399a61a1a66bc6bf207e492265cc2e51971034e06a80d299a7486437d4497892e122c3594ccd8192032c3334cc98a2e14ea662c9ab29913306139856f0c2a1adc6594cb985ce00d265bc6670d1132ce37d92190d09317650484bf141d314e02e92fa98932e4c37d4c4589fe372a60ac0c10df52d36148825e940713ac2768d608ebb18543ae417d82fa280a474c8e9169a2e8c17e8d02974f1b7422f82e70d652c968bf8035025211d23d5c30305fe2cac2d88b24897b30bc60a82ff182a30bc5d387ab05fa12f45b04c43974e3342620c0a5081530fe5028a8505fe275a617cc2f196e334425e8cee985f332426084bf1959305e4e48503138d2fb665f89f297c354346788a4e97974d546244bb394b613ec5264ba993aa531c5014985860626125d3cb7305fa30fa5d2c14d1e392e267b4822d045608947ae410f821e04443594b4596e613c45b54b3385fa2812474cb3318c920fe2d78b5f1a8a16cc6a8480583a2060a3e9c10d030d1eae5c48b4519dd1d7635b8f4e81a7034c19944e18136061a232ceb701be026c493435f8a2e053425643398d82376218ec31d1ded09463098f4e82fb23a425a89f482a30c6c06b84af02c60b8c6e98ced02a2185ca2f853d0a6e1a5c0df8c2b02fa0c6462b8251004a4c5417d415181ae12bc19c846502a20d7ca5e89d105fe336425d8cb286bf035c2578151240e29f20a8c0d7095e0ce4232832d02a252f43ae835f09c212ec17f8ba889c30bfc5d2435f976612ec5d741518a86035c257833908ca0cb41af920717c22f0c0a88c0518021b1c2dc85030c4e138437f83bd24da20da232c6b905c611940b1475d8eba1eac17f8c45097630723d5c2ff13ae1eac62184bb182d1d76617875d0d7e40c43f59183202e32d425d8cda8ebb32e425d8cde86bf058c06b84af06721ae4171835f08cb466c22b86dd1882444a1afc35f19822a021afc35f065a0a746608151150a1f4c3138d21107e4d2a1afc0d7095e0d7c9038cfe86bf035c19c835f02c612bc35c82e319da374c37a875d01ae1194313832d1982054465b8cdd0b721b1c28192cc88cb12bc19692071a050d7ea5e833981ae0d7c60983390dba0d7c232944d26de035a232c6dd01ae12bc8ff8db886bf035c1af89ab095e2014260832d142e16dc65f829d08ca139492d8a5b0fda189c40993a2900b0cb46298ccd100a2fb4667480599ae16dc66986bf0f5340c43f59183202d0d7e19c86dd01ae12bc1af87a929461b749b747a9a3fe2f621afc35f01ae0ce436e832d26de2f2a1afc0d706721b7425791ff14750ce606b8c5d067233041af8805096a4dac3d4433981ae31741968339198a2e9c25a93b51751331666284e5096a310c17f8cd4998b33346628bed19af1eaca484cc58a86334c6678cc50d7e16dc31385030abe3b6437f4ccd999a331a19cc0d7065a0ce49ca815109ca2f6219cccc1065a0ce427281508f570a7431387ab27450ce60a88dc119a236f419c8d8a99834e5406b4c5d895e314e0b182e305ea31048ee4c2b88161c441ef91ae984b139469549ab935613044d34c13946e130450a4b27935612d44d64915922a234a4abcd1f1a2a12ec6c3491589ca282425d8a2c91d3329c25d8cc491a7234c26084b51a35234e6c184bb1a1d23261b691b70a6e06b429344838db2165a0b0ca5909ca28ea06bc31b05c6234c48a848301ae30ac0b08b27119223a248ac48301ae058c6158161164e131446988e98d72517ca3b88e9275a139c66048e99b4e30ea469c6fd0906314c0b0448381ae1ae4615945f02c22c9c19684831192) (ReplayFast.packedGroup 6 0x15c373526196b62d743128b5ea4870a049a0473f81ea1cfa648c19f1921490602c92e4a4531f443c6521788360d141c652158bfe4c02901c5490c094716076806c9d2f038c74b51ad875e453a8cec4f919ad466629f855ea227018c858c6af0d420bea856c2d70fc142a681b918d24c942062408010a0af1fb481b503f8db64ab2751c6131d453e1e1f686170e21161636285849ed31be49734f5d8506415a6dbc60d1b6d1e1e052878695b31bc45a8481ba85a2b623e3c10b1d511c560198f868483090438a41098dba339c17d898502111ede1e0803d00d500463db83b5237a206c00880030f8d02d604180b49d7b0aec15680de9d7701548ef81368d971b2c75e464d8c9a3aea664c28f21c51b86962868288cf2714180898e880703240658662837f036406d86628087010c0fb84670086176c30a86b724d232cc20180d306e606fa201c615253e1a0ca2d8573080e15249f441bf8c2a010c2ed8467080646cc34582c5037e4a7c34181f903ce0dbc01a84d30dc2144c217937e837f14dc29e81bf23591b8675b8cc901bd100e021846703f218542ed81e70dc232cc20183731c0215cc356847902523d3c06980349e9f0224047840c8807010c3708cb301a61854233840328b6010c2ed880509ae32cc0fc840f1d1e3d3c69b94cf165b498c7c88b2d1f6d3d3e0f385730a96103c0448035100a135c7a748059ffe101a201c04308ce32cc0fc85db03ce0dbc201854710093d3e0a58fe8900b1a84356880509ae361c69b851d0746533c61f8be122e645841d9916a9b0f052c2558d190951100e02185db03ce119c0fc8cb306de201401484d70d6e32e47a784031a6e361a7a7ce051def1b6c74cc14b05f5361e370804303ce119c65981f906de20141b786b709ae00a40fc8cb908060e8c28e85db187e533c66c8e4b17c245cc8b083bb1f69100e22f86dd0296100c6724d1599723392402c035175e022c04480c3019a2012659c5db0ebb185490b46e188ce1adca2f4467808607cc021875d0c2a176c68a8e010d6e49a423386e11b0e32cc74ac5471c0932ce35b86150bb637ac6594d878d6e18543ae92690086176c0f3846704ba34540fc8e011bd6034c2628b25011603340678f088ebb185402185db1a2a485c3ae81e703f238046c34e7785fe214a6c3c16301a6529c01a812919b2361a702c6db290938062a583710ae534560218d151a133424a2d4deb838e3b7268ac6b70c2a010c2ed921724d234543708cb399661bec11780c09baf139427889049b8f21bc261885c9b0f02ac6ab818b03360742195c6bf065534ae0e3818a9a2b18542a48fab19bd34262ed8547188a07e47794cc5835a0cca660d4d309d613c46844c458db6166a3d5c1c30679010e02181fd0f55310e0cd92209817062c0c3810d0d312ebe02a813a97534e146228dea968311741ac49858dba537a19cd33d0671010e02187ab11d304c490447ab998a076e5d48d2b29962612021ccc500861eac474861528b6015c2a385cd0d6e361c41681db04061b6c1b7802500560bec2cd8597290a053424e864b26360cca59fc201175d1eae0218cc50f5623a630a86b724d21bec10080791a2a2c1a3d5ccc51982331402187ab0c2a102c207836f1b8e399c5a847ab998a1d743d58c431bae302a3d5c8e916821eac2788b3e9baf13c49f78c2c981713c46614b3f967e302a6bec18b030e049c6be4dd385b6420268acd831a29373611f830e84cb08fc1324ceb967233ac5834dc799a64de26e0c37108b211e26dbc63f0c091b869ff83ee88cf1b84868846690431b644104d7d811600d2501ca031af91b9e04786e68593030c06782c89b4f0a2c12d4d9b8df639dc0c34cd381ba334a6ccc28b051e18126cac28b04ad36363118bc09b0f361ca2d4d8b8346053a66dc54919b6015c2b94d8981b249026c3c05724520df26c1ccd9051a0b22399cccd0e65334e06582c8998b010c30a86b70df6331435b86150df6334c0e1807b1a8b2c1c9268d15967233ae4d9850504c62cd2669c6b70e8a1bea662c2bd13c1119e66f8cc508cd076e35781db29d1331630a864326f23baa63dc523247531e60d29220905b00bc63d4745830e39e40c546e7869200d2253c4a713ad1b862a486150c0a18243218467a7fe0fa2021c6150d6e022402184670dce1b840e386fb24ae491429e84d30a2e144ca0d46e78c2a1adc09886fb0d5211e4100856f06e607f467580aa8dc33a6423380f703da07f430a86b70df61bcc12e8b3509ae2e4ca648cc5182608fc4f184bf13b9119e02186b70c2a119c37d86a901ee202c370833b030211e42b7868a8dc34aec59a8085009e1bcc3348b191d5a0cf410180ab006639841f98b2301822a5402e8285193e3a7c0c78b83016210449c444a786022682233c04f008603dc30a86b70df61bcc23381c71d5a0cf41018033248a46bc060446780861adc30a86fb009e03dc253880b01560af4756868b167206042b784d716162dec5c98b2308ce08744c744a780861adc30a86fb009e03dc0528203005e00cc73084d7172634dca75833b2992129c37085cd13cd129e34f86a90d0e41c43a284a6848b17bc1224403905a12aa021c40300861b9c637c131177711e458bc6b105e91b9e021840328b6185435b88e90df61aa43798473095e351225ec4792336111635186b108b6)))) (q (q (ReplayFast.packedGroup 6 0xa400c884f10aa05bc09a876d10b2185c48388730b7a217242fc8bf1bce22e242cc7ff011a21ac42f83d310f6379c42c476d811e0224045876d17aa41bc0bc8fe090ab2304044808b030e211a427c2ed0052006409d8855125a23043ff808d109e21664398db70b4a21e242ac2ed11820064014813b125a1ffc6f3884f8112022c0c188591d5a0c6c423887b109e409c42a4bd5811e0224045876d205924b646087ff10fe170c46a85c50112022c0c382ed003200a409a88911bce3f9442c831b10f6212c42a823f03e6213a483c3731e9d235e3ff88d70b862332460c8c10ffe21fc2e1885c91ab21fc3ff85b710e5230646080cd018623540e881cd20d224140148d4517a92416496890709c62412496c4e709da24b26a2c6b90186022400c86170df6468c6a248d591821ffc6eb8930919f235427388ce90b30bfc42c4e77803200ac99c82089baf375c00c802b118241a41054dd7918200a400c85a11bae071c09a8ad9067618546f391b301a2033c01680190d0a199c2a3945b06fa466c7024dd791821ffc498ce7710b1230646080cd0186072ca4f8131126246cc48949318ffe24c443985b710fd24c606680c31182072ca4f81310d763d5c48980cf019a186c8e183329227375c48984e71205230688b9477067624c40fb8615118124c600c802b040e030c2d08bcc913b24c4274889ca8ff24ec27488a2a8ef030c04480191e0e0cec8d18cea91831ffca3b88c10b8622c2a3bc7ff0b8a21fa88bc7ff20d207f40f79117117217144a35117a22e1ffaa36c1371afa04ea73ac089011a39d299cc2b90415243e27a890e8ef7184c76a45f384ca08fc2f9877a8fff4ce444145cb8072172c81787ff0e554c262d083bb261151ae06880cd0996131c28f5343803200ac9a18208972b186c8c246938d262e529a1c089011a187413d51bf8d4a4d0a726c0c31c993dae06880cf011e02348df4f5b9eb617bc7b5546183de0b3c11b4f57811a022c7ab48c7918e255411f88de9dfb022c0468efca767186c2b94ded8c323b8a555c4ef09d62b72554caab09d213945544aab955613cc6404aad955a322c2778aaa955b13a42718aac95eb2bd42778dec99c3103c205835b07a248e255bcab709de13a46704de7811a023c21d4af9a7662be42748de6a5f716e497d424f9e86014c127545f8b3e300c30154518a5e064c0dc544d8b3e1782a1ec6b50d72134a752d18d1d4950d64c585bd132d50b62cf85e6a84f0a04154541b8602262aa01c30113294ffe1808996a7ef13044e04bf197e215725fec51b0a592f8625f8a5e8c97192c3424bb397c22ecc533448381ea2ff2188c2d7047e0c4212ac5eb0905093e1278255040d4fd611f947ea7d712346014f418662053a37ccf4114ca1ad437c4f598d720bec0d48ce72222053a7a0cf410d761be637c91c299e725d42748a4e8df3523430f89b10c22298437c8cf306b64fd453193f714ba468453285b71eb2496a37cc4af27d61be453253eba91a187c4d8861114c24fd453193f714ba4b742d090311eb31fd43c1832713f245ec11f832d13c5077e0ef825899e74ffc5328a0f19e61be67ac899527ee29749fa8a630b6e52343088a610da61bc4437886d1bc61b0c52086f91e83272c17f8f408df31be416d920903ca07d417d810b29120422679ccf309824faa9ffc6d323fd4ff62788a309de3007477853fb809a02ba9fad267035a191c437886d27ea26542ea832f0b3210b406f82c50d114fd69fa85d325b94fdea4693f70a8e186c2b9837317dd4fde2e885cf132a4fd67ac8a64a7df0dcc23953eb88e628c268acd1500694fa632385cd0c2a1a0a7acc3031e830c9c4fc4cc988623322679c4c1181a115c5184c67a9f61592186c5ad06192ed65da8cf3047e319a381c0590e051ec607680f101ea3d62381c05b00be3d02242c6c7090a1c0a1b5c34307b21ec41b553e7a33613149ecc05508e54f4621893ac9b6f153c6db533f8cfe4cfa9dac5a30c521b148f253599db22a12835c57b26a940e664482591e863bac1054c7188464d62636c23f18da0f4c638502f81c601b27f3c29304bd3f761b1855c8bbf177c37741719fba05dc0b88fe69fbb3f740bc906a972b2e547e5502b9fa240bc0b99038972b40d40b9902a971b4ed49e88b95171e16ac5c64b958b4a16dc5ca53d18b6616fc2e28e1ca76b4ed45b08b910b722e7a9dad3b51aa24f162e08e24a76b171c2d753ad852a198a9d5c02d06fd4e760ef8256a72b132c903538984c609fc1515385a6262a529b9cb0b0df53d7604280831fb52ff61418bfd1eb92fee0c88bfb24954dc63098ee2833b526c0ce81849b17044c6c5536f81fa07429b5c427069e0e9a9b3c2db00a60bd29aace4f071e003600680131c854d464fa81b112e14aee30a92baa407183c90152c981da4b24036534b882611229a0c05704154ce62d092bca64b15441cd859aa6371b0431586fe964f2c9c4dc4dd38d76374a98ac6f30c223b8a980c6270ac640c297dc43f06c6475633991d50ab9405e41b9016a5ef16dc1b284c10aca46349d352eb8c523a948ea93a2a5cf153c2cb52e5a2fe11ca966c7fd10754b168c192fca5770b0c2ed8684a573188c56d4ed9a5fa3b64752529f8bba4af2916c0f5082e48b2947c5430fe2157a16cc6270d7e405c41d86eb05b146be8d792f6a4db) (q (ReplayFast.packedGroup 6 0x10b43b28fc1000600840c681a704fa0a040d6d1a51f8d069e68c8575085a0e7c23e84a11f7a06440798ffb016a3f140d38fbe828f3f3c3b28fc1085a0e7c2508fbd032211f468c8575017e10647eb93171faa051c0c6c2212091000ea5d80031f9e03cca508fcb1f86036c1e583c1079a3f447e48fd50a423ae477a858d08fa12547e98fd71f7a52b414480b5294500de98b8fd480073f3c0018417292d000e7e780f3033e3f040018f2303523ef40d68fd30a5e06948438bfb066e4122001d4b91f9e03cc7e180031faa089c4d44003833e3f047e780f329423f2c7e180db00063f5c2c685211f9200dc14282811f8a3f1c0d6933f1fa61edc46f852f0eed00de7e780f303763f0c0c6871680073f3c07994a11f963f0c02e818d01b60a2495792250f6e01ac7e4803700060d1c2b7839f1d2611f47888149041f12547de40f381de03cc8cb41bb8aea083c79194a11f96036c06381bb0741083e2ba94a11f963f0c0c680db041e0e847ff83471f9a3f24043803d04464902107cfc3041e26a64d4902aa943530ca5054c584464a72a61d4c30902525aa61cfcf033e3f040798415034a3efc05a8fc305023f1c7e7819f1f8210540798011297b1cbc79154bb9e46031c72554b98106528aa56c4211f96109420e94ab9fae3f341a79316935326a4038502b835206948158fbca94b0e947e554a3834a3efaa50c1a91f79525e0d68fd2a7d73f4c9f58fcca92309ac166488d9d723f2231ec0650042037c845828d1f8a3f0c4468fc68a030a241138411085a109c31e8fd31f9e3f341e680ef07ce1404226548996363c8aa3bc42f074d08561dd82270af60852a36c1010869518626f815982b213d41eb545181de51428e4d1c910654ebe1178fc68377007c8d141478376051a9c5cfff1f994d8e14a9317085e00b406f41438a4e3f4a004c0090016050a9a5cfab1f8504667de81951f7e0a347e382951fae1b6406e80d5019e397c72e84ab073646d401a81191c7e22347ea52e7a3463c8a8fecfcf0826105420b84191f9a3f2c7e98fd7069e1284a4151979f821d947914ec9882e465a1c8c1ad1d91069e03281ad085a422c07081a71f8e03fc791927d1f85069e18b81a7085a06b48458e5f1cba0e447e68c03275e127c910860123f90e469738317034e10b40d6908b01c20a4402d8e5f1cba021c2098741053e0e447e88ef5091a3f24857839f06860f6401992ef8bda097a1c8c05b062e02341c8816f220e4d8c00d80310a9e33ba973c05b1ffe346482a8fcd00623f44883816f072146ce1da82150aea15ec332867f1fa9469603080ff01bd420e72d9082a25b06340c8818f1f7a3efc2488113029d06ae0d5814ea22f0a047e1506f8766475c7ea505181de01b2115c22b20931cbc7e3502d81ea19c42264bf3876a0ea47918bf31f9140ae64c8fbe80970d0c0258fc8a04f020c49a4ffb810a4bba7f2cfab1f9d3f6e2c08423255249fc1c78013252d3eae1158fd51d06475c7914ee1a392085a741c0f50512087c721c3b518e1096e078819304b5375e20a8fce8f7703d47e7409b81363f144a9876f0f4e375c31c409b885a06b40308e5f1cba0a44845831701fa069c7e081911f7a1eec17c809b273922362bc822112a61dbc3d3888d1baf17b42f791d31f9922364468db788323f3a12dc66d0af20884140873f010a020c0058fc51f7e3b841098317052209843b7825b0f4e17b431c473f8502017472187a317f207540eb87e504c23f1431c9051191217b41898c5687cf021c20983e68aef397c72e86fa845708ac2bb83b30cde03d420a8db7071e4aa439f4db78cde03d41d984151b6e1cfe3e6873e9b6f004c141857724fe084c7e1473f8e7e13b42264d7d85520cdc7e04d678cd63f3a6a2c5810682108c1ca47138e2612b22c5c58b2259026e04d818a8c9b19343434c5d98ba3e441da914c98bb0ea41d78fac97ab53245b8cc5d29a2130c5184b03a41224ee0298136925b13a46b34925960613a46fb41b38926122435940eb81d606ca460c8c11479245e25286b292230534483c6dd0951239e51489c305fe27c2470d0af2089237e46f904907f63f3a46fc3ff07ea3f3246ec0ef1d06233a46cc5e70d0514b628c852c91af015c1c147cb87ea233c2f787cb17fe0f6246ac22300e1233e1fa934a8097012c58d48cd86920e02463c63f25cd230e0d2831891834e2c4eb41b1932a26240d8896282cb04640b248b9876a0ea47ca48ad877e456a455cfab06f522563798f06911f13cc27a8d5a91130bfc456485f88ae515242cc131293d213e06780c328c11ffe42c88c28edb1db425a84bf12491db648884b9122d0086010884f0ffe24ec2e188f480431db4010884f0ffe3d5c46f85c311b50086010876d909e1db446b40219182008418588951bce156c42787ff03fa223c2e281f70112022c0c188891156409c42f4021909e2304044808b09d200840c388a2804313a43b688c10ffe0084044802d0052006401585c328da23340988890912f186c4834895909e2352447c0890116060c45188c71fc9216644788e711ca23840a988d8909f23043b6884e82a708fc0478089011a022c0498ffb1fb60f4c0a988dc90ab2dc4815484f8042022401680190056213c42c8d7d112e139c42a4859a366233a42ad1b31129213e8d991a48edb24b417688c10ffe) (ReplayFast.packedGroup 6 0xc472f8e5d1ff63f1464f85ed0c0218e43598d67094a3f542c783a685f305647eb807d0052008c001804b01be03847e181131f7e020c059858108460be47e0818f1269050e0ac8fd700fa00a401180030096037c0708fc302263efc059841f02863f2c2c082f91f82063c81342f981c21d9484e829f97e631c47914143809600c41cf81430dfa05647eb841f0052008c001804b01be03847e1805d02263efc0418115016611f48ec8fd3032e137c1ea87e30a21050e0a5829f1f9605647eb841f00fa00a401180030096037c0708fc302263efc0598031074e15d42518142853f05647eb8fc30b02106a0acc07d0052008c001804b01be03847e1805d02263efc0418117022a02cc0188e5f1cba0a7c2f685fb1f9a1c1c17c87590d6617f47e2814b03ae20cc3b3927f129a2ffc957824702aa0562383ce5d1cbe045408b829f0bf63f342ba859308363f2a2fdc5fb05f21aca14fc29f0096045c08a80311cbe397468f85750b263f2c20d8c9f1f99106e03e80290046000c02580df01c23f0c0898fbf0166106c813818f1f821d9484e8bf3253a3c8a251c08307b7065c49a429f80fa00a401180030096037c0708fc300ba044c7df8083022e04540598103006200bc72f8e5d0dfa1c1c38486b31fa6065c38c8fcd083a137c1ea87a30e8249643f19247053e46c4288830b08fa056412f88331f8905662f6854f07ba51dc1a28fca80fb00a40258fc3022e04540188e5f1cba1dcc7ea807d1c7e3f2a03ec0290006012c7e1807d1fae3f947e391a50ed101f60188113022a045c02580290046000c06f8e5f1cba3f0c3b98fd50b161d64070805d1f7e020c059810305f21acc0ac87091fa6065c1ea874124b20a7c03e87191f990566332867f043a3f1a03ec197068a5182025cfc300ba044c7df80830166040c208850d0946012c7e583db02b1012e251821b1f86143403e8fc50822032c02e81131f7e020c059842d084e10bc7e98fcd1fae065c26f8741053e22a4025876984463c8a251cfc30a1a01f47e2841100ba044c7df80830166128c7e5842d1fa6065c92744a39f9e3f0c286807d1f8a104402e81131f7e020c0598103094605667eb843108563f4c7e6819709be0d141ea874124b20a7c0ac44a383ae10440898fbf0166006c94b85810ede3fec95f81970f923f4c1a284291f990f6e7f28fc7044652f203ec4111f86044c7df80b300fa065c0c78fd31f8210c421687651fae3f2c7e78f230b022fcca62407d8822032c7e1805d02263efc04180b30036397c72e83d50f464abc3a09259248e1f94954829f09463f5c1ed842708523f2c7e98fcf0b021f240098341252e3f2410d8fe51f8e20642f687690c723f54334807d05a206ec7914819806200bc12c918b07dd1f26065881925cd0f6e0898fbf010602cc2088fc300ba0f5492c8741053e128c7eb92af2552032c081801b005e3f341ed825f061646c47e9842d1f963f3c2c092f125cd0f6e7e68fd70822020c059805d0e820a7c95792a90f461f942f68eeb07b6137c7e9842d1f963f3c2c083450c720e3c21f83d887b71044018801b07ba0f6c1a183f306fe3f22251c411020600bc217843108563f2c7e98fcd09be46c41a284a28ee7000c11082271f8e469479147599cbe39743ac8fd3084210747e58fcd28ee1dcc48b47598eb21dde6eb8fca8eb31284a3b450d81e63f3a251c3dd06164bba1c8c3171f7d0ba61da906f1e4502ce018801b004600a47e18281050a3f1c7e280b305d20c5c9978fc3050a3f140598317006200a4011801b05d21f241448fd7005e397c72e85fd0a1a3f4c1c8845f270e128c08e450d9f860a147e282891fae17fc7e685ed01660c5c7df830b05023f1c01487c9004643ec7e08fcf017e02ec08180310a5e137c8d88759053e1f9c1ee850d068a11f4a418fca81673f0c1408fc7000600a413e87c9234a3c8c01190fb1f82037c7e782851f8a0a247eb80bf016600c40178e5f1cba097c64485fd05763b4c1738ce50e121ddc3288fd3022e51dc7de90811f951f267e18fcf050a3f141408fc705123f5c059827d020600bc0018e5f1cba10c47e987c911d63244199825f05ce3f0419a85fd0a5e339c17c8bfb1f7923ae1448fd708563f342178fcb068a10c47e98023050a3f141408fc7017e040c018801b00520c2c17483171f7e137c8d88759053e0f742f6932e8f930a247eb82851f8a0a047e3827d005e195c13582588eef1c1c2fe86b28ee710ac38cc5fb193d141e295841900b20f2c6998e531a92353c694844d0a0e1c623aac1931d9114062bc8289044e084c3b787d10f4e140238bc5ef1f890a0e172947d28f506e627781b8848b087c8e24077885e000c14791a50032008403b8fd483770cd4079833b1f82064c92f9450835b0a1c12241a79f8615d42c080f19d8a3f5a05ac0b5034e3f5400f80771f8e445c3b28fc101e20d3c7e68087068e3f241a880311cba3f3c20488df082606b47e88533077a111c47587c90f7a06440c78fbd1f7e1dcc9f68c78835b445c3b28fc101e24154896858d1fae3f0c337805d0f7a0cdc10e8e32834f02d41a783471f923f3c20488df077e281a05ac0b51f85051e001827d050606b205ac42d073e12847de849908fa34640018e5f1cba3f3c0a380f3034e3f542c68e3f1fae0a2405a8fbf062a1d520d3c1471f9e))) (q (ReplayFast.packedGroup 6 0x434203bc3bb253901b601080091e46000c1478fcf01be10ac7e6842f1f964bc43dc9247082203cc7e18009042a3c8a004c0771f96475c7ea80210eca3f047e1857b0012032406580e101fe1dcc7e38fcf016a0a0420a83b300da3cd49aa4077a3ae3f5404d8fd700ee3f1c7e786711f860a0411081470f9e49ec0ab4147828e475c7ea809b1fae01dc7e38fcf0ce21eec217818d0741051e8eb8fd501363f5c03b8fc71f9e19c43dd802100c200342ba8fc3050208840a387890f1a49fc3e8821303aa012401a818d868e0d3c7e48fcd077e233a0a3c09b1fae01dc7e391d71faa3f0c11082811f9e19c40ab409ba3ae3f5404d85791f85026e7e7809b1f96475c1158fd48137026c0658009801201ea04dc09b23ae3f540c68fc281373f0c04d8fd3084a475c7ea80210eca3f04001825b04323f1a04dd1d71faa00840a387651f820a7c05e818f1f7e359c04d429fa3ae3f540108147053e3f1c3dd866d02ae01748eb8fd50042018400687890f0a49fc72282131f9a07541a7804900690a7e8eb8fd50042000c10cc28d234900269d78fcf1f86475c7ea867104361d947e0800d00060a040048fbd00da02d47e581570f1a1f4494c8fd10792376c21b8fd282af1eec3b28d7c816b0a0420a83b30af640b43e692a924fe3b42004c2810f76086c8eb8fd50eca3f040c880091f9610541d9906a80131d947e08191050201748eb8fd50ce21eec10d8009016a3f4496b8413082e4faa05ac0090eca3f040c8828100ba475c7ea86710f760f2476480b51fa500260438fcd0eca3f040c8828118063ffc23e8575001105260068003029d01b63b28fc1001a14bc299814880233f2c7e1828100be03cc20880cb1f563f5c21584311f9a3f4c04382e900224d543d187bd0af6491c3908fd500da2c7c7914011832606647e08fbd0eca004479192170f724afc923872b00d905267e892c31fa5044e140922524fe0512081c3470f7640b42268fd50cde4c5c7eb40b39faa16347eb406b9f9200f41e5821f01e223749c5405b9f8a441c7df404b868e4c5a008c00d00061d8a006c06b1f96375c7e7800d1fae0be4286805b00963ef4059810300223f040c88148802301ac7e58fc317e600a4011800d1fae106c7e98cc91f8e00443b28f23248615ec7ea85751d8a19ec2bb4011801a3f5c7e1841b1fa6008c014821b00223f043b28cc91e46087c7e340118a1a016c0358fcb00963ef400d801109010036286805b00d63f2c0258fbd0036044c7e38fcf001a086c0ab8fc100221cec7914157801a086c0ab841b1fa6008c0898fc71f9e016c7e180b300d63f2c2c0802921c60cec0808bf30852334c16883931f9a19a43dc87e504d61c5c31c400d9f9e01ac7e58fc30b02143402d804b1f7a02cc00681911f821d9414f411380d6044c7e5415780d63f2c14a8fd7051a3f1c089d34b1f9d016e286806b1f96012c7de847f1fa211f47e1841b1fa602cc02d81911f821d940ab8f231fae3f3c5f9822318e1016e0258fbd08fa02cc081844902263f0c0358fcb00963ef402d80b30b020e5495792a924fe3f9410c8fc700260e3c7e783b529790e560358fcb1f861604311841b1fa600c401180290006021404388771f8a3f342148c9f01be261c30093b082273f0c20d8fd300d63f2c018800301ba044c04280871f8a3f341498c9f1fae149c3008581276221da089c4a31f8e03247e1804b1f7a016c059801b255e49fc1ca8fd705263f14089883289473f0c0358fcb00963ef402d80b3051e0a2c7eb8fc50b0202149138d62890301e479144499fae0be4935415788621c240ab441b9f8601ac7e5841b1fae16040258fbd0332120405981030a1a00240a4441b80963ef40cc806b1f96120405981030a1a052417cc02f010a021c7e28fcd05f20f562ff8fe6872b01ac7f28fca85f30be41c8400d9c9e00341ca42f98a1a020c0258fbd032a02cc02d82f907aa46f4081924a85f301ac3bb424584463f0a078c6690cde03c20acc03d01e623742248fcd07e6464a08ac3171f8901ae035842d1fa6012c7de841103323f3c07981030166109c7e6808724d501ae7e78031074215d41cf80b301e605647e9848d1fa202d4791811507961d3c8de92470e4e3f0c0358005043105660798031074215d41cf847d00963ef405981030332105c0a480091f8501b60a1806c828b087c1228143800a084208ac04b1f7a040c23e814480fb10b42138fd309be3f32025c04b00fa0a547eb407d809601f41468fc680fb3f0c02580c9003601f4089c21b043e522203ec14300960374059803100fa3f4c2128fe51f961d5c3dd8ffb05223f1203ecdb700ba1eec0a1804b02263efc0418117022a02cc01887a3248e037406482911f8a075c94b807d1f95050e02580dd0192044c7df8117022a00c40118029032e063c7e98fc11db61d9487d8fd71e463f1c7e1807d1f963a0c7e7407d8006397c72e863d09423f548dc83a68097044c7df803100960be47e5807d032e3bfc7e9407d8052008c001804b01be050c7e0909d02b23f5ca368fc70cde106403e80e11f86044c7df808308361cfa0a1c1591fae36dc0a1441b85f23f2c02580310ead050e0898fbf031e012c17c8fcb00621d5c7e1805d02263efc04180b30052008c001804b01be03843d187e505f23f2c0a18fcd02b23f5c03e8117022a) (q (ReplayFast.packedGroup 6 0x3d0c0c181db099206c2022cfc300223c144198fc521a2001a009cfc300223c144198fc502921b74007800702023f047e780c900123c8c72f8e5d13120aec18d8d95273a075424582111fa202ec3df40119f861c840048f230446003c7e7814901c200247918ee91fa212547e583b500e1001e0a480071f9612547e880091e4600441e58fce802305240038fcb09423f4c24a8fd100123c8c7e38fc3001e038408987cd1f9e105c2958447089a040c81690af0cde52ac7ea4007829211f400387210f8600447e38fc305020024791821f1e0a3f3c20a838d00260842008c0091e460ed47e7400780123c8c7e38fc3043e052423e800f01c2001c7e984911fa20ee4038400785020024791821f001e108400881931f8242745f980ff028a001c022876e8023003c07080091e4601647e783b51dca000407f400f801a000c0088fcb001e01ac2168fd303323ef40a7800f00223f2c035842d1fa606647de839d00f901ae0358fcf00ee00447e5806500da3f0c14080091e46087c001809b0e423c144198211042e3f140028575011a4dac4db80df1f9a3f2414980b51fad026e0358fcf00223f2c0048f2300da3f0c10f809b111901ae7e780111f9601940048f2300da3f0c10f87bb0006422c7e2806b0aea254c782872101e612547748fd081e70024791806d1f86087c7e7800300223f2c032908b1f8a01ac2ba89531e0a1c8404d8fc9001e3ef40ca81991f7e3f4c0458499091a037c02b811880d7003c7e780111f960024791806d1f8601f47de81991fa612347e8852100d501f67e7807700223f2c7e1806d0f760024791849509423f447e983cb0a563ffc0898fcd0f9a111c08190ae801f3f3c03b80111f9601940368fc305020024791821f0f76000c0798fc5001e3f2401e83c100fa4902007c0f31f8a01dc0088fcb00ca01b47e1828100123c8c3dd805900060d1c00792af00fb021c7e684272115003e0798fc500223f2c0328003211649fc7e7807700223f2c0048f2300da3f0c10f87bb085e109c7eb8fcd0cde021c00783a30aea1cfa007c0091e46016403687bb00ee3f0c14080111f96109c7e6808725423bec10f842d1fa6443c3c28fcf085e3f5c33782a9066a03cc7e2800302861bf4769830b062e08447df800f00fa057a0a1c47d00da3f0c14087bb00123c8c02c807700223f2c2138fcd010e1d043d387e7043e3f3c2178fd70cde2fe4130842d1fa603740798fc51cbe3974287863b1fa217b4244849303bd03ce03b806d1f860024791821f0f7620c204dc03d0782414203bcfcf00ee3f4c0088fcb00ca10642098fd71f9a023c76d4077882e3f3a008cfcf070e01b47e1828100123c8c10f87bb00063a0c00883b5082a3f5c94e85750af63f5403b8fc5011a0a4c06f80631f7a026c4218059255e490493f814280ef3f0c0048f2300da087c14084150f760ed494e857b1faa15d47418fd7070e00440eb829500ee026c7de876b0116023c7df8fcd032e0d147e987091a3e044c2f687750f82091c0aa83dc8137397c72e81991fa647d476240779f86075c042841500123c8c0368281043e1eec02c875280db3f0c0048f2304463f1c079806500ee000c0d38fc512a61d9c4a681ad00da3f34047809a80db069c7e28fc700ee254c3b3894d035a051c079806500da3f5400183d1051a037c45e85890b1a182c7eb85ef117d06b60eb8285010a051c7e78fc701e60024791805901ba10442168427085e3f4c7e68fd7035a06ec96541a7828e3f3c7e380f300ca01b47ea80091e46000c5d082151d5e109c3348fc91f9a055e01e83c111b9051e7e3806d028d03ce7e580771f9e055c7e68fc300123c8c97892bf0e560ed407988d482af3f2c7e7841500123c8c1da80f300ee3f0c0d38157041e08647e2420f851609ac167415782ae000c0478fc31f9601dc1078fd7051e037c01282211f8a17fc64d9214844310540048f23076a03cc10cc285298908561459490834f3f0c7e78fcb00da3f540048f230cfe069c7eb420f80123c8c0d3c2890446002479180f31c850636004876882af0024791824500da051c7ea8e5f1cba055c737873082af10447e580091e4601dc7e780f3076a38e441e8fd7252e3f0a0a3c2311fa903fe1da905080ef01b47ea823100ed02d61e088df11ba0d0c82886250e421ebc1ec40779f9e01dc72f8e5d016a0a2c77640b581e601b47ea8077016a3f5c7e185811f9615d47ff8fcd083e021c14480091e463f140eb85ef01fe3f241a385210746346406e8cd31fa64c3c1308607035a141c3bc8fd124f2083a07fc5ef083e00f41e088df06860dac3e5855b1e0502d633f828f05a101de7e1857500da3f5405a867f05663f5c7e782890b023f2c0018db700123c8c02c80771ffe10b47e68fd3010e06ea05ac0b5051a0b3205acfc3055a3f3c0048f2300b202d47e58415034e3f4c1358fc5010a0a140dd40b58aea3f0c7e780031ffe01dc21680b5085e3f5a05acfd31f9a104c04380091e46016414481ba80ef019406f802d074101b67e1806d0042000c2bc857b1fae3f2c147874c80db01b40048f2300ca3f2c1dd88f900da019403185a1237e507a036c0091e4608b40368fd70042000c7e1807701370a3406f40778512002479184110a1a01dc7e5842d084e3f3c7e98fcd0cd60f341f38501032e075c7df8fc5062e) (ReplayFast.packedGroup 6 0x1bf630a94208d2f0ecc45c46918d72217a347c0e7271105462ad815081af156c06b41b98d3606e2092c529024919f61378c4a8c8b2784675463d8e124f4231dc617080d18e637993708c0300e481745ff8db24c922fdc42b24290cae37e832a86731b7c19c404d8302013203bc17b00ed17ce3078ea08bdb1b545fe459b81023d722c7c45727cd068e0d1923e8b131bcc378869f0d4e197c2cd857b885e4eb22bcc02d0e2915de21087b48ac70b9c673454d803639c2299c6bb185d14ae498888286731afc19c435f8dba0d7a290c91502c114462a5948e8a1f0b94a3d450d8b7a4f7a283c61726f10d461a3835108f1140668d8d2f09fe3492189c053240901f6031808d03b2042c0298035052232240d48e73062601f40a740b3816631741dc83b107563e3a059c0b30a020f141de8f9a8a03450c1e58f8a816702cc8a241b98d421abc35381b889bf04bc09493188967188ca4a44a58c32484a251c47f02c5128630d83731c024b6c356854d08f23b2c9ea449f85821eaa174c2bd05d1124e30f9212891b10c433144898a062e6a240c10306fd11fe30f9268889b4c149d344498d7209e221bc5410b4e160a20ec363002502ce059915a8837173c95e43fb8abe467c1ab43e787ce38ac3158e3087cf189c3148e2887bb38bc71b86251c690e5636c84aa83270a6c0c943938dae3d0417d43918a9e154c12f438f8a824e6496692f4870f189c2b1925a86d7182430182930cc901b6314806c86c32f2c2598a30848f11c4123435785ae0bc21a7c4cb0ddd0c4622c845b231d048e16d81228617184493442f98fda1e44348855e85d30814104861925810aee38d8704856704bc2389498853f1c242188ec502aa347a145c67d0df5099e081855923e6007409a425b8da6146432d870a84333e3c1fc8f8c83c308640f08b68848f01549e38380848b025c1cf423d803a00bc09b41e183c208641b08b58845704b40939318844301540a04219969e078210bc979146a04844e74211875e084210ac41d213503fe07f841525a9084e029804f0311084611e9216841f08fca5f41df82224eea0eac2db1ba6317a0ddc10d02cd02a67f783fb214d01de0868076809b03e402680a88373025c1d141a79752386a003c007266e069c2de85b11c39069e99b81a71c4906b634b869f2315069e2ad933711a1004e00985bd28cd066e019825704ba0a4c98841938b7618a49919346831b1a3c2af417786ae0fba0afcdf71bde37c20acc45708b238120aac6f32001052630c82bd0d15051e3228eb4828b0dd423c4143824a050c36086f91bc904960a181251ca61b0c51f4125824a050e35f8a5a824b049437c865b0cba050c0a289290a2a0c9c47288e3198e3afc2798ab4828b050c361832719a9050e384865b0cba1bc436186bd0a6e14ec0cf8143020203f417f8303139228fc4c986bb05b608dc17d848b0b15050e36181431242248c06f4143866a24a40e588691d6e3c0448941258d82294a08cc4f11a1d04562788d68820700c400f813481e72f8451a40f189f6377a075cdc509fe379205ecde91b92382205dca1d144612fc51440b78602274a05ac6b723dd02ce62e83c11f39026e2a785490bc101f62aa898480ef066c0b34071810209fc1318bf880db168c2a091d480d70a147fd406985ae0c4411f826702ee0bc202dc45727dd011637a86f123220cca01bc2b50679004e2de8564802300d48bf9416801f510c93b400d8c3e3102005c6250a8a17ca004c29521d1001e85f90c5264e3542002c65f0cca10ac30440038c22203a000cfc30006000400682851f8a00147df818b220d00160038fbd00020a147e2800f1f9e0a047e3800500123c8c0708c991cb246f401e87271f9201c475783cd1fa9001600482451e45000e000800f0202445c7e340018002375c7e580bd000e3ef400780e10196032406180091e463f0c7e7841908263f5c7e6834f1d861dcc01b40019f86001c7de800f01c200247918003066a0004390872700161d847e08191037203aa000c18d001e03840048f2300d20114000800480173c143a380071f7a003c0048f23001a070c0928c9900b5000e0058fc7031a001c7de800f019200247918003002200140ca819903223efc7e98fc1213a0114390872b1e0a1f440098fcb1d063f5c384833310660452009c00f000e3ef40c88fc1213a06647e981951f7e063406580c501860024791800d1cbe3974417801300d63f240ac86710cde02cc078406b80ae0d1c01a81d5236a084c24f8575136d004e00780071f7a06447e0909d03323f4c0048f2307820f2c0098fc8808b003c0038fbd03223f0484e81991fa603840048f230f6e01c47e48bf307963f2c009cef51fa100160058fc7031a001c7de800f01c2032c0048f2300b21ef49578bf718a61c8493f800508fa01c4109838b0aea5292008c0071f7a003c07080091e4602dc761400b800e3ef400780e100123c8c0808fc1032249f2003d1fd00223c1400780071f9e052407080cb019200247918e5f1cba1b747e1801304360adc41980451f8a0b8c00582891fae325419686b3236612747e5400b9f8600447828013043620cc7e2800f000e01148fe81011f8203840048f2300b2084400587bd031e0e42009cfc300123c8c1118fc300223c144198fc500260cd40228149001e001c0808fc1062e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226e1188686911b15549f0436986d2281a442c017187911fe23f830b02a1220627284f11a0d21f627984f11571114e00b86d708a521d635d815490e30a1c3de464f8a821b24327486d8c3e470a434c2fd1315219627284eb1a49218637888a890b71bc445e48578a9e167a422c8451411213635a918a907b20f48184849847e5202422c4e514190a669a38299107b20f43fa484187a63fca413c02f29e9046608c8d0709ca34123eec4f509d2341a08cc4e702311f1635c81548e97183c93447238d661af600b87228cf3005ca8a459d9886062a18bc61b081d0c361b6847284870c5c0b4421983b240e206ace490485034e00b812d19b901969d385c329690096085814e8047086479440178046005c456802480c70ebc86940278a8a0c32012d207002f005c03180d2802f034c00b8025038e12bc29e402590da220401380d3004a0b0c14b887d10b64b442e184c30cf220543e29249064e2212011c02310c1018e19391130b39008e2728868802f005c069806500c60c9c8c491130dba167425784aa802f220400b802301aa04d40698063064e4624889859d095e11d43a5459d81a6009401382c300ca21d436d859f188a188c2d0932081ab00940fb8841207e035401380d3004a0b0c4ad894912be3b644a840d5a07e210435e802701a600941618874804b009442440c58c223c1a030c54127f1009e01280c501aa018435c80631092482411b8027231211e2013d257004e005c2b7837f256a1bea06ac0251092035406992c7175a005c01180c5026a01840fb9257046e1ae481f85e104f224fc273890c81ab031496380d324ae0184011801701aa12bc29e81c7026a3c1c11b856d0b3a1af642d84bb10c916762ce81b51e4e178206ac0c5258e034c0308023002e0354922813518fe07dc11b85a10d72018c17d903f0d7a17840aa888d125e13a444d40d5a58e034c92b806500c2008c00b84f9175a08dc09a85a1067a3c1c0fb853519ae03540598f27207e178206ac84d01a5031606280d30046005c06a8bad026d035606a88ef09ca23ca06ac06500c2135c06a40c5818a0094032806109ae212442d82370fba02ca062c85b00ca018406280d581661f743fd40c581a62eb406a8845018a4b8c8528d8481ab034c032806305ea0cf435886a50e26134a062c06500c23ce48239045075e3cea012c21b24ae018400b8025018a2e2441386fb0ada22fc2f540c58436495c06a80c5002e009443888571e0d21c610d887090eb220443e8885274a21d245fd257002e009443888a9040d215e13a8857059921c600b802510e2080a45ec6171e0d22e636387a890e3495c00b8025104e4b4a42bcb51040d21461d790aa909b0c9c47f4841864e034a3a5c865096a218231ad18d1e9118ce31294868bbb04c423d457f8c46521a285c61d1dc5034e28585dd01a6215c44092ad0dae1af481f8303095e1aec42d8875110a21242d893a503ee21f443881551119142e2ee80d310ae495c032806300c2462488992ad0a6640fc36b88810606216c420886510ea4ac44428849097616c47ce90dd20b207bc0fb8bc119ae213443886350c6615fc285874b1c5a06322eec85110ae034c17f888081a74b3c368806323124af488993b901a60bec16a885b2342168496384c909964a9c2ee85d710ea21c4432886108a21b242a0836517e122b626592c69153186478348a38c4a19ca450c5410b461572270c1c309c11e5602a94d880d31fac3fa88090f061e54034488d8dc620943f68de3206e253a2dac88d0b6a387c2e08d468b6b16d42d48d40911b2d845c885a7172d1a5e34b8fb1235a457243bd0c304463de234bd2ff0d2e3e8242fc61b06e64c1a421c11b1aad19c606580aa8cd719ac338913e8907388471193cd1c61106620c8482907b1e0c132444f907a113c9958d3f0b922e3a41ec83d1aa24f145cf483da6524cac2dd8b609063024c000441f8832109420f9166905f13ac6c943ad875a22b240cc72f069a0cf2043d15122c60ea48b640818102021c7f047e59142228c31388a68e6b03347ab8332888f1b742558fe90d521ac43f240a9815242ca1fcc2990542300204cc41307f2111c39a80988fcf45fc23c47e5930a34522bbc0830aed0d561aa8dd28fc7105420c841322b11f3e5cf8b21053a2d2a0d0c53d034214da3e4c7c919691f3650082ff13a51f266a882ff18391f069c78e148f7f12d451c4315811a4d5a0b2c1a5062a05923ddc3b524851ee627e84fb1a451ede8a991050bde452a3a7c74f234d1ed627a84f115751d0e57084f3285104864be812113a519b68b7866d22690416082874319310f9e6068a1887bb0f9c1ee47ab8d16102c07d87a28f4f116422d95148f47102c98684068f1b169c2a08fdc8ef31b541a3851b07411dde65c80350aae44423bac01927551dce1d08ba48edf145c488476b86660a349f14769852a0cca3b3c6af0d5a1d8e0a5811c8ec326f44f547598b7e17246574757968e16f459e475389d227da3a7cd191fd11d360678cb90e751d0693d92788e7f078c0f880348e771b7417d40e381c644ba398ca3b12fe04844ea472ba306440238dc71b13f51c86500899d05fa274a38dc99705fa273238cca6f0e2f273417f89fa8a37146c84f47158ca2428a383c4f515d51c165d48e0a89470c2c251438f8b460e3a121c2810485) (ReplayFast.packedGroup 6 0x15245d34d05a0423ed48318e9721293406181896299d700842d0885f094233aa677c6dd1b0d328665092da99d7042c029813499cf32ec13d4cd5a41204ac4674cad8b2e3354656875d03ee339697985b119bb273c17f89fc8ebb16843ae4cd5995a16ce66a85b30b92284a66ac98b0b622662663c373202a4fba65cc8cf0a96048a657c6152425312635b8c488e9f152c3a74cad8b2e18542d086db0a8e32b466e8cad0dbe165c30a945b195e303426a8cb900ae1adc01085a11a123c4c8ef8079172607540ed4caf995a331c2cb4cad8dbe165c65c945b00ae151c36d86150d6e00842d0880b195a32bc700845704920fa448a8cd90d16468c0604cad9972516c02b802106e60dbc47784d717aa32b437a8b9319b2392a656c6db0b4232b23b5c6150dea399c3b58385081609cc6c44cb98a8e1b6c30a85a11972335466ece0129093356663945b00ae1b6c2d0837d19930d1c9524cc7a8b6151c36d85a106de521265cc5470db6185401085a110160c94468868a995f17fc1be4cada0fe2fec17d4caba3e6043a242c4851485329651a84b51489326e5f9861728561eaa64ac4eb09da356a645c5a10c2e008419885ed05621a2a59fd1f3174d2b76019801f040d2ae66c884e915b925367f194568eaf25dc27994108b4b006c05545978b2e169453485b1142116962d285bd142516fe2788d9c8a1b14344a6850d15722d622dbc32301bd165e3ab83250b4216dc3ab8c8b167e05249598c950b2e16fa405c649073a16522cbc6db0042168435d82db26ce48d449882fb0b2e31141918bfb0c92164c06f88d11016191264acb3f0db616fc16d8c4a8c9700842d088d10c96037a648c32501bd2d9e27584f116cd322e59f92090b7d317e306863f0d0516fe4e685bd0b7e262a4e6d3ff13993176060864498a71ae445f891487230a441c84c4f865e037a2bcc01f0af1312e17d8c4185b6053c08582f4987b1ab42a88ba108e92a2654484e916a930be25d8990974304cc5d04c198d5a137c23a4bfd89ca13ac6454757967e1d5c181943497e7185c3414bcb81a648225d2c58f17f91d669ec84748eaf1d643ab4b3f8b6e16845f985b717962e942d082db167e191c933932d0b31220626088809803163c2628bfd86fe06d25fdc6ad093a31125fbc31308f12f2e2db8bcb17ee2e9459fc6db0b422cfa5fcca4d096a28f25fbc5a117e70b0c11b8be18eca3b725e5c6db0b42191c9338bbd8b2e16642a88f0a974b1b7ca6785bd0e2d2e465a782fa967f0b6c59f82fb19b206a47778bcc8b6f2e442db85bd142d2466086816a8eef246462744478de61dda11ecb03047a052c2234b91972229b25d0c12b00692e462e18a10890b12d4519413f8a06115417d813f09092e3e27984e515d92da632e865b01bd2d3e192814e969704a400b4b4789da13ac6ac4b3f83ea07bc35d82e30dea00842d086db05f6153433c8931012e3112592c2db24124e0433c4b1f8ac608ea57bcaab09e62bda575c00d289e3cca560c1df28a92afe22e892e957b072454cc2c10679254e16e81f523ba3d0c43ec10d026d1f763ee895315791ed643e87b493d725ac2798a0893b7185c345495f898a06d21fac50109fa140c68e405180a202941fa48f78a9e4222434c6f3018921163798ede8c9f194c32a80de884f194c9408427101d0a66193832d11ee21143278aeb14222c7c4f582990c9b21a44f74299a40e23a495e84c70ba619344af89db167e2c942778a9915820a6455f4b3f96ae13bc544464d8c82183474d941506621932592cbbd1a620a646994b1f8c9e504c47b486990d22702575c84512fa23de19388f695c3015c45f49499292477255dc6f1094927ae3788845094a193a47bd4cf11ee27aa55cc5b31a7527ae42288e912d526f616082af01bd26de3f588012a0d26a622b892e93131ac47ac495389ce2ae24a8c6d312621aca327c64f11ef13a4506464f8c9e25aa15bc47908b611640fd81e900690aae15582b701bd161e2c38f5887eb11d422d859c8047008c97083f507fe3cb23cac8f509c623da2cec59d0311014623a847b08b611641bf879500a21672327c327065a193a4a7cd0b09ce34b2327c9ef142e21144a88a1113b6253c16b82fd192e262c50586cd1426193c22a8a0c929f253c4a98951108a25f626591a08f2b1e541bf495f995a138c655495b994a13b46564953a96e30620cecd8b033925464a794ce82b31ab40ac494f91d221124a6c5bf0b4a2d6a4a4d23502cd1f9e07d80ac8f6b1ed4682464d8a3e032c669864c802f005c3f34315802e0c52223c017088d1dde00b87768627005c18947a7802e1e9a39fc0170e7d1d3600b874c8623005c18844df802e137a250c01709410ac600b82b08567005c15941df802e077a49fc0171d7d24c600b9318925f005ca1f422b802e08aa0eac01703a9051e00b81469247005c9b14921802e420a48bc01724d9002600b80088023005c008464d802e193248ac01719dd244600b8ec0921b005c97248ff802e3af2373c0170dcd23e600b8b3e8247005c091431d802e0c72479c01716490b8600b82e091df005c65c4465802e1192475c01727ad15e600b857891cb005c87d48e3802e340246ec0171d6d0c2600b830891ab005c76d48d1802e47da467c017231d037e00b80de806b005c01a48bf802e45fa456c8030ff1)) (q (ReplayFast.packedGroup 6 0x2e82335c66b0cd91f4e0e387d31a55210e37b86b3021e210a5b3c1ef02c52d9652e84ef12ed24b65b38b6f09da2d92055c1c7175a2bdc15a82c10062007c31080ab1e0e49440c342d384e60b4a325c64b09ea24b23dfc7bf14912b2e30d8cc68b63138c56545978b2e16c2608cc1115be13bc6d14c1189d613cc57d4b479d66394a4a4c61919cd13f6a1d8d5909ce3642075c0eb09fa4e0a14fc29f0d1116fe5a385bf1ae5059616e8948827b05940d2813d05e92fde6118c28977331ac5dc4af783ea0794571c2e101a60bd2559cab315c613c456b4ab389e613d46b04a8d956613cca07493b85ea48d449d4a8b951a13cc5454aab95562bdc6ce4bcf89ce13b46f24b498c2a0dcc4ed8b3d8e1a103a597c6b70c2a470c0214aed81f209ea56cc1311b822fdc23a4ad3a336040c5d24acd959a2b4c2738af0959b13d42748d6c9353261c29d495b8a8e2a4a388c6b913511c26984906d1f160efc7cd42b180421684158465d85c2196e5d082f48c972bb42738acc8b63357427a8ade8b5713cc2728af08b2f13cc2788ad2870b1a7c78342bf898228ca147c4e519c506fe0df85b10b2e0e1414741bf8b5616c42cb81e7004207e445f81f7057e06fc37886df0b42151ca4a8e050c96478432e865b002e135408188dd0e1214ea147c1f7037e0c9c14745ab8b62165c0fb81bf0e220c9c672428f8b560a3a3e4d50f179d1de61ac88ee8ed70dbc9d947118b62165c0fb8597037e1c4415f85b1292a1b7c26987090a6d1c4601081bf0b2e4fa42d885a10dae4a942a386f10d6e158c60a834727660c9c38882ff18463042388c95b0b8632d2342c10f026d16c60df8385064e16c41818b3c8b93013c029818a8b67151c63045b18b62170c3884385837e2b642cb42bf870a17242cb85b3057e07dc14743858b2e16cc0df8331070917262cb85b3037e1bc435b80210b42151c5d385c88b6716cc15f81bf0de2165c35b80210a8e4fa45d38cb9165d0afe15f85970d0a0de401081bf0de20dc4477856b22210afe2cb8b49057e06fc36b86f10d6e0084342876b0a2a1de49bf81e7182a248422e82f71e390e1601085a10bda0ac615883848ed70afc3b587c89657117c677476b837e2d246458d548d0b165c5a481bf064e0afc34285ab85da0bfc3b585ab0b8632c2342c0210b42185419885ed25b607e4158854b12221a14595870926fd2d2615f85b28c970dc43254a9386e64eca15fc5970d6e06fc3788547174e00842d082bf0b9317fc60a45c58a2a14ea2d8c7110b922d222bdc6b70c36470a15fc597037e4fa417f8301064e2a4a147cc1d0b56306a0dfcca10af6170c2d585b10b2e16840df83711d2a284a0dfc597057e17142d8857b0b56170c6508a130b4217cc35b80210db6151ca4a81591c0a4a942c48403037e143c00f839901be005c1478c248af70afc66d82bf0b2e16842e2857b004217cc2d8860f1c021bcc0f3864b14e932b622d8c148af715ec15f8cea984b38f411b45b1984a16c42e18a08984b16c46128d0b0b8616ac6564c258b6215ec68445b1984a16c415f8a16984b309468582bf14e9342e2cb85a10be6152465086db18c34a941a38e04984b0afc2bd8c611a1616c415f8c249a170afc2728dfa98c336c42d88d168af7171415f85970b421b6ca4a857b2549307663085b1183933d615a8bac9943165c15f85c5194233d4684c5c3266133d62e28597057e3284675ca7519b716c450b4cc9a6c2298a64acc951aea13c46cf4cb5996a368c2768d5c996b13ac6bc47c98f9216ac2e18d13195b139469347c98f9216c4a7e8d348f9320bc708476b8dbe1f242d8876a99431adc2d08547292a17fc2c48ba7004230560f381f900692fde22d88ce97e713942788d6c8b8b0afc5f985c516792fce4ce85c9142d2cf66d2898a951b2d9427a8a8c951713c45454a938e22170c5a4485fa766202c42f488f81b2031c166480b8d421abc0e2c2fb021607123b5ccf518c11d7624e82fa8e232cf42e28cb48c97151c1bc8c52858f4f044e242bf8b2e185436f85a1057e07f40a4868b0572076a15fc2bf0dbe165c0218cad0c2a16843458683058e1d74162864b01b610c4a00464b8b42185432586b71991192e30a8711004216840f388bf0eba38043b542c78b42165c30a8021057e380466a8cad0b2e0afc36f81db0b421854341868b0d6e0b1c40b880b0c96223c2158c14911f168430a8e010dc20fa466d471180360de4388464b8c2a168470086db0a8e1924325863f2909202e30a85a106e633ac85885728f5713a427a8d688ed71adc01085a10a8e381448a863f00891c462d08e010d6e00842b986ad0d4e1a845fb463f88ae13143b742bf8b2e0afc0f985970dbe010c15f863f0f56202a31fc5a10db6516c2a38d0906de1c44a4242bf8dbe165c0218cad0b4218fc3b5888f0b2e16842a38ca1070a165c2d0945b068e4ccc3248021057e239446a853a8ed71adc5f989db0ed62a4a664c1550dc12a4e15e921904f11dae4ed82bd17e61adca2d864906de1dac13c463f8dbe165c021863f1992223e3da85c90b62223c5494cc98b2e1b7c021863f0f571adc2d08155193518fe2d086db28b633242a386150b4232845f989db0f5618fc324870d1f0d202e3da8fe30b62515a388c5a10c2a1a2c3868c5f0dba151c4058ca10e221eaa683c6b70de6) (q (ReplayFast.packedGroup 6 0x14043dc8d389a1f3ecc878909320c2342e45b871c9a132f5c17d4b53a45e40c21d4cf5f07523d8245cc29916be2d8c5a988b916b133ae7c485ef1ed9018e03183c1076a433a031c06321b533967fa83c11fe1338e7948f2f07523caa66dcf771f7217bc7d24cc79efa0ea47bf4c239a92308a384cf5b1ec51a5e384869686873e647cf8f4d0686085265ecf6f1f2e17bc7c64cb199620f041e69008996340741e3900699571aac7714ca5a20633b43478f2e877332941dc83cb01c6403a652cca107623cac7bf868f1ee132867d98fa30bde3dd2646cfa91ef217bc7dd4c8ba4c64bb2642c621281a102263bc3b522e131c68b291570bde442a630cb8316f60ea45be4a99950e2a640534ac986da2b2225bca65096e292a61ec61b242519ae3359177227a19bc8b64c3381ba032c8e091ca81e3189c3128dd8817b03c405e45538d5e15442a9410fa4122c0c36d810e984f2dac1e98b808b8f171c2d68b96915b13cc2728972841f009c456820e98474e446a94bf389e6139457940bd9ba2386428180bc81e3372407880bc854f0e2c1534bd785ea014c0e94bcf8da20b6c1928c4a978f4cd46a74b8f8a2a114a56fcd9709d22b7a567cbf317ad2b1e48888ef22212ad643384bb10b92ac65e78d6909c635d23d5c7ab159d1c1e27684e70e0d2a8644b83730c363704207804f002e07ac05380cb193e479a54ec9c309ce27223bbcaa109ea1dda54dca9b09ea139c54e4a9b953613a45e341258d86049427484e7158d2a9655a8cbd09d22ac2551cb8f154a13945514b8f89e613a461945f18fda200c92d94dd0be12ae664684e519090a3e1478cca8f5f2e3c55c44f7985614da1ebc4f70f5e0f5a548ca9109d22de2608ca870a792f160ff80169693186404680891cee09ea55ac4f509ce2ad2408cc2329f22042550caa109ce2a92592c627239d2b962a18bf095b3020c4674ac985be0bd2510ca210976287c2738a3e9443281c2738a0c92db25b427a84e9144125b64b984e712d927be3a7896692e32b942748dc292d725c425d896a93bf271425f89ca9367151c348494798de21641b888f885c30dc417048a3825e04a448846e79e661b9c006476b995604da090c12114710fde90f83f711451d3e27489c88b6316c456445918a36164216fc6b105bd12862508b488b6b151c3a7450d8a1a16d2121c85915b106960d282428a371b5428d40838a961daa040c08301011f2e22c9416856711bc159441388261f2a03ec9b300f901c6073807083ab1aec0ea431d9eae0c7207fc3b501fd084601e82109287329453b492f851231c2188cde70621128644b84a0804f1b24013477789d2309a055c13103ee21643bb8deb0155246e4f984c113dd24064ee84b513bd21fe25d8a46822f07bc08b43838d56484a02ace5b00aa0e0a427c36506c628722ccc6bb03f653c208bc1f7022e17542cc920905863b7494482368b33045c16d86db05f606a40228c8b0db6175432392670b324cb45de47778f4e505c57b40fd839a03f411b465b897625c427a8a1e8b1712ec4fa455d8d76115c8cd858f025624ba2a9c5530cb5045e42786df0db60b6c17d81a9022e31042a6855d1606162c26b8bc5123613ac4a1458ba3f2071c961853a8abb0b6c36d82fb03523104474855d098a51fc5e2455d85b61b6c17d81a9188223a419381bf15ea157457c86bf1782378c31189471649157616d86db05f606a462084af1b8e2f1208bc2db0db60bec0d4884f0d7606fc022858b029e2c7c01780290062045c29f855d18221efc3bb946914d9157636f8c3d095e13543bb86e3104a1fb42ae8a6c8b170b6c36d82fb0352011435d949310fe304448086bb05b61b6c17d81a9008a524c0a5858a98233184608487f8db60b6c17d81a9008a3d642a8814b10fe19e252bca5709c6298a49bc4c11471229e2a893e08e6b033c39a47698ed2167a427c2db0db60bec0d4884f037e229c650831b188215340b68c7717824db466b862318f22c94047893709b200fa592d3670db62c94498839b0b3d31de16d86db05f606a462086bf037e12bc5e2887b0f5221ca5e2c1e526ce48240ef93670db62c94498839b247618f49ee490185b61b6c17d81a9008a1aec0a5949312023d5c33c490185b61b6c17d81a9008a0ccc0678c82914f0b6c36d82fb03523284620854d12022f144538b0317be47e42489244914f1b6c22b88e915ea1314239835b124a004c09284e909ce229c56b836d16492f1626084c3147a299c85a8981930213a452d4901863605b436d8d4f12022f1463b8b25190608fc2ff82331669328616d86db05f606a40228c8b99423d5c6454ca185b61b6c17d81a9008a0ccc0678c8b9882320e16d86db05f61aec640c14b292619e2635d4091c2d30a66d684e51bed2bfe8e3884695eb2bd427184e915fd157629f85510aa615745d0945c909f213c16d86d30662312a427c2db0da60c9c17d86f10d76052ca498c290b17394c0ad86bb0916162c33c80190186468c4274c61a94e2bda614c6bb05b61bc4a4986d305f6052c33c86f910d7138c4354c2590b22bdc1b68c6e85bf0b7c5d0814505c1307688e8e6921e92ff63e48c1d286608fc5fe4c1d983a08fc64084e31905308ea7c8d9c983b51bc6d04c1b947a13cc4c04aef98362bbc2738ad0983713a427a8d6a8cdb2414239847b08b2) (ReplayFast.packedGroup 6 0x3214919401d821e0c6401e81e503ea3b740cf81cd018619741f383470062053c00e84d504322e4c2248077015e0b0c10d9209064e059a1f3c03d021e0c6476e819f039a030c3d3801d295d043e18c803d003a135410c8b93089201dc0878b51277d043e1fa8319007a007426a8219172601dc08783e70266516c1038add03ba23f4a4243f5803a135410c8b9306322d4400e83419896179a00ec31928320c6403b803d003a1bbc8ff85d90d461a7c3528add28960bd4099935a803b007495e431f942a08944c5401d863247ec03b85d915ba0e8c18c80770bb200f42bb86e50d761cf414c851d07ea2e6c00e85d9063d03be86f90d721da439487b90c1068203bc209473d8bb215dc37286bb18c21d2c00ec01d236a11bc39e474b8bb215dc18fc20702662eea18ccc4b06320c7c10c879f03ee001c2f0874b1f6e22ac61c92de8f3f0c6401e831f04322e4c6258077066a0bb42f483e700ae30e43cf81ed15960dc432e87fb11eb3d5c0a9479f8bd20864286931d1f6e43d41118c1c87cf043c3cf82f3101647843518f58863f481c18ccbcf09a9059e18c8919063e059a18cc51d0631086610c83e691730dc432e47b58186033c166457780ae11c439e434f932a09c6271899280ef00f40f781fd18961ed403b86192426052434f934f0bcd01de01e87b5189607f40f783350d760bb42f2834f0a1a279c37d8e5704e209d45c485771172307401e871d007a17941a7850d171215dc03b8c030d2d22e6617899e8e3b11c49044077867a00f45dd87c70bca2e241a7850d133601dc45c869721b232343db88b7078244dc877909120be0a0438e47b5989607a447a87b4962f2d645b18b5b1db22d7a47ac2bd0c323ab40cf8d3f23820734471827b0d0e327466647b5989607f40f785e50f6a1bbc3cf850d18721fec455c29907ce197c44ad17710fb308c5e347b5a57a13523cfc6ef0a1a1d2e39b82191a911cde14c83e707ea14748b9457791722d7221ec43d0886289a25bc36d230a2e8223bc3270cc50a4e34b885c8433303425b410f962e11da04ac0c11dc500f6691803d012a07dc0fa81e503de086408788690f6908661bd83810692184498880310aaa18241498576821f00f404a810f03ea07bc10c879f0165086660183a3074a43640dc803101ba182c09b8218821f00f4379854f021d15de12b81371e8510ee86c860a86330c641fa8d048633254c18c843b1ea23e747988f851e8e3ed407382810aed10ee1da908520b2458489481970e6d0c6689a8fad20ba456c847916b050222dc2bb4095902e00f435d8155012a00f416e86bb1e86014c09b810d06321d2c1274179800a181204dcf931f5e3e7a04ac03d012a183c44a4095813623d4290809509a6113c7db85df04520cec89e4095812a0cf404d803d0be6183c2a490d1087621a4455409597c2347404d88f50a42113c7db90b9067a41940c883350e1a408c01c8ac504c207ec04a817302f2425c43e904a995729548ca80050aaa46da5f0c09b11ea134a52ac6050c0e023c35e48f5807a1ba435282f500a604dc43491df0c7217cc91a45df92c613cc4c7409b807a1bcc2ef85e90136043a2efd2071a3a1b949554385a2a245341e68f90807b00f41c28be1102d0e162ef803d070a0b0c11b487780522c0a1c2c385007a32ac2ef88f50dde21da47ad2bd09a5177e3cf803d070a177c47a8a550dfa17540fa88770c2e48241bd813700620e8c05987b494ab00f41c28a5519571854562c2db1275295601e879f070a21dc2efc5df14a90e163cf803d0c3221dc01e86190f3e0e148ff48f5807a0b0c15e868111ea21dc52ac5d923fe1a9449d48f589a61764655893a91b7086c19a941d0c2e0dec46d89eb1a75236e52a8f66918b41dc83a907b20e6104c83c489180a646d435983130a96081a0a9c8fb11da236c462889102a623d252ad0d5078243aa4f5c2231cd20c143ce872701c63fe41e08ffc92f70a141448f7a92a73d9c86e83b521d50ea686c835880c7018c1d4479f979e134a01ec03d12f613cc51b457d948e29542818a7e80df15f41c0403d9a3e1b7c0df84d30a4200f4037821b066a0bb411981e503de254c12e8c1c80df205c01ecd1f0dbe134c0df833505da2b146a0821b022e00f461c87fb13d500f636f852109a63edc8a8803d1a921e7c0374d47868e1fea6a0c3271a8e347c36f852109a62e4c6998d408bdf17bc8bb4d419a8e08045628d1f0dbe134c2908b93037e482416d81370062044483f8d409a8f2b1468f86df09a614840df8d4705321aec6a4805706f60e04019886d040d35267db8d4922a13546018801f026d35261e0916c9a8f4d9c581803107022c0c0188ac51a3e1b7c29084d3037e312c6a0c65f074645dc5968c22958b347c69481f7158934fe06480d9039934ee1828e690f2e3cfc7488f4a9a731c9c0714d35972615b47834d338ae23c1a698cff9200a17bc8054d2f991a1edc1d78c709a531b7c2f081170bd5349e5e1823f18e9348e3b291149a3f2f3c6894d1d85b62f5a68dcfb701c6408a68bc1f71a2b312c2f04d1397e628ea625c2db064a312a67ec2db18971b6c6254ac5979e17ac2b684d310ef148467e410f8d76043a116c4d30a422e4a112c22d191a0894384422d845a088c43b90f90bde439a3dcc22321f10ea61d48f648a03102456243f587ea)))) (q (q (ReplayFast.packedGroup 6 0x5ac12191f904322e4c02b80e700e20e04016803106960754193800702fe06ac5d9917282ff039c00e91f904324824038813d00ae05ac1218381006200b41a58b9303aa001c19a82ed0516419410d83050f2e1e743a387271932346c0bf9096851704f402b801d02d6090c1c08349001a01ba121c85902622b220b5c01d027a05ac1218521172634ca0b5c37b0eea3bc40988ae108e9039e09e856f01cd04f600e85dd027a14840b5920923f202ac40593b3198105ae00e85dd0a4234d409ec01d23f204f400e85dd0a422e4c783861100e2039c0558c4b000e22aa09ec01d23f200742ee852101ce02ac66040e780e23452055c38501560efc1e08fb681573eb41e3916c80e301c45e78077803a23a4269407180e2007403b86ef23fe176434f86a528960bd4098837a80ef01c400e8b2f015604c403b84748157007459780710a420dec5c988bc80e300740738071015647ec6379053248a133a055cc03003a134c26a885902620d440e3863b056e34ac2e48671073d01c60738bcf0d76055400e84d309aa2cbc055813108f2071c69586a30d521ab422c85c908923c1c29d904f00e2521414f40e7803a039c3778b2f029204f40b582c318964364344416b95ba312c1d1413d81ce00748fc86ef18de14845c98f070c2e2cb466040e7a40e482400e8c6f23f20d845c98f070d020cf435d81551152058c0b6867b16a21684176817b1ed21f1c1a085d511b6039a03bc6a908b2015c224837e807b285c5038441141d007669186bb003a055403b816b007a04f40f28311051608da188c057011e0d2432e428b80ee0abc0f281f7027a015c0b5828b003a00f4904832718960c6c09584711872001c8688cab0c221dd435e860b207614dc3fd8736827b01dc0b58237003a04f401e807703ca07d4047865d07ca0b041578c90827b01dc0f281f5003a00f49048327189604ac18d90d1169e0b6c17d91890d423dac09e83590cb90a2e0b592bc848314740ca8bb322d5066650b8a1314223b6450d4195887a298c21f8a2282d72f3c68b8076827b300c21d4077803a1aec0aa8076817f283c04cc4e3141901de00e803d00ee211404c8de706e2335204cc869277d01de01e801d179e01dc2f9809915ba0c9c62583a30d2e285c5088a1b1316284c0c989a68133211400e407785b61bcc2f585e9062241fa038c67b2859007604c8669007a007403b833505da48249b383270256043c05f835b08e2481c09e81951de24efc1bf877502ce245c10d8edd05862af46258347063605ac0e087c70646191406f9213082208dc29b85a10cf613e40388a110aca1fac8c18a151436286498d8a1280e30904038887f14f901c6381895303323d447bb8f311f0a01c47a342418482196c4a98cdb033322dc0cc830484830904183879b0f3a1e2439383b88483254c66d88b7060e06663cb879b1e0a1e24419942721f906565a8856f06e2279c01088ce827b185c27b40bf807a482409582db013202fc5a8869f172102fe01e82db0d7602fc23986a30d521ab458f40bf8132007403b9209021e535401e84af099609041618c4b017e1a2486c869701ce06fc4a740e781ce28643608a12817f007401e8099048201dc904810f058619149098edd0a6a0c6c09e812b1d5207940b38c4b0436132ca6a8327066a0bb42d0867b017e1f72038c19500e1039e50a8a111bc6286205fc59b29aa19a429480bf18063e1c3818063082227ac671809b12f6039c07481990f7a4c0c3c283ff05523df20ccc19703323cf205fc28b082202fc20f83a50fc6343a145c4af05160c5c2be8cd714fd0c5e18b8ca100461c244bd831d01ea0aa4914844a863b33ac7c04317860a27ac3ce8d3919c90a2e53e83070f421e743e88727051632840118d7f089631f45e480f510790a2e4f580e319c9090601e801d0996026403b9209021e53549b386bb15ba4c7462585e7074614341f7869704822e244c5424193ce0a2c18f4099813200f4904812b048215bc2b88371119e3c1c01089e6848300f404c9209025601dc193801d00ae1c749038d1504820794625800713ce3c1c4648620848300f403b801d0132015c38e92071a2a4824087812b064e1aec9df844f263a312c4f3831b1872197c0b5853d0ff607243e3887d21f2447c8338fbb21321d7c1428d0a813300f404c84730d461ab43548bbb05e6089e35d8b1e82cf096412e80c901ba0c7206aca810b7229ba04cc167007a00745dd846f099601dc08782f30a520cd419380990ab607dc0f6831707ce197c11383a5180603740658259059a2e244cd898b01aa008c64681bf16d5035645b8cb101aa06fc1e383cd184e452206ac7b7078244dc877911904820352113c65f0d2e21f4113883f22ca454c8128fbb082a01041ff87b92525089e7d99171203e43c411381bf0b5e172a1f3c54720fe1bdc2b94099899614a435d83e707ea300c204862124d23c1c0b689e716f62e0c5838b3516fe120c02083bf01d231b404c43f584360c9c29486971896001c32f887d22e245948a990251f760ffc20a804125250f9e193852915ba113c4f38c4b1e0e0e8c32f86210d2e0fcc43e917122ca454c81290f91f76105402082232525059e01e801d0996059a073cce31f663e0c6528f45084a039c3a04319949629642818a8482cf34540fb8c4b0bd1043e3869232815f) (q (ReplayFast.packedGroup 6 0xee2074c1e903f62b8a072c39f00ed038635d85eb0bc22afc57b4041a9fa34942728d108047007401184c901c201040f781fd01de0af4756814913c2070419185e711c619243c7404181c21aac17a80530de61bd4011801d09920104087816d160e191459a80f903ee07b418f87b501d20394926832506462fd429d40e5a6263a749c2869f0d5214a45be80e503a61c4a072c05f0de21bcc19a8b19032203940b993ad036e2f9c3ad842310e103e60b880ee81c3008c00e80f901c22d4435d82790dba0b6c6848167898a257c72d8ba481f31b7416d8ae703fa34242cc895e81c3008c070801d0dba0b6c17d801d067a072436e82db26ce132435d814b17ae115c4af9111236a24842b58775040e21a45e68d291281038619d8023003a03840ab40e99172257a070c4c50a79008e00e80230d3e1aac0708023003a03a402082bd1d5a278407c83250399010635582f5021e191437a86ab0de605b459a82f5021e2c1c9c2924d163205cc0b380410ade279c0df8b0d153e08fc5574041960e4e140b986a70de21bdc3798b7b0ae6010433f8b83081e2f9c1ff889315ae2b4431782871c81059e0b386ab05ea043c34f86f70de61aa456e8ac501820fbc8d78577081d03a601186ab05ea084407781fd0de21bcc37a810f02da30cc5838b3517060c949d6852317ce2e6c392828701d219149268b1881d303a49898e9d270a06440b9852f11323b5a108c0230d560bd402981f703de2a6432281718d4e1bcc060823123a6279c622800682cf1aac17a805303de2a64161864481df17ac1df402380460074057cc971035008e011801d015e11240ab40af803a1b7416d80af1a11031676a82b6815f03140fe81ef089e17ac0f480230c3e007416d936724121aec888812b096e21b47a781710aa602bc32f93f3081a1c3433e8b89151234bc57c40c5803a0b6c9b39209004603bc062844903a61cea077c6dd05b61aec07780ff8d76115c09591b51122225c10340c581fe007401186bb03ee059c0628199967e2c0a0b3c0ff03ee178400381e5064e007416d93672412008c888812b02e24fcc2ac836d06a6059c57c865f1a5e06620b8c611230a1af207fc023117a0b6c9b38023003a03fc30d918502e1067e010808d0cd60d2c4aa40ff85b64d9c00e86bb01fe081c2f5941f17f6143a07fc2db003a320c0148b0301ce03fa0bbc0f9081105c635d81708203459463b8fba815f00740808fff117a04cc0958ad9015e0e8494681e9186502be1b684070812187c30880ae82030e6c2a982df0d2103fe08b8afc8047007416d86dd0046038664b8d0880470074011920926ce038407f810102af1b74040410185b61b7435d809708ae444409591b506261444946808d011e1dd42f580e70b26507c24a80771162089447d40ff85b6007436e86bb012e4d9c90481f703de07940ab928d1a3204ac22f854d09ae241a070d36724120074070802302ee00740cf92090bd2044c36e82db0d76115c09582fb236a053407f8cb903fa379c47a40ff8bd20a6407f81cd02022e2458b40ffa6ce482409585e906360c8c07f8b8916aa138c5ab40ff8532081c41f85e921a209d4655865f10fa03fc16c419f82ee00749b392090046038416d91111366154c2f581130f2905de0fb802302ae17840bb40e1826e00a40704177a41207dc0118113064e06620abc1ef064e07dc16d801d0636320ca0f802117ae039c0a9811712ba25644b0894b22f24c02089c69706821fea07fc7b91f75008e00e80230d9e325c040c2db1a11008e00e86bb00460b0c15e920926ce0b6c36e8327010203be26b8bd7127616d434240e18d76135c11e40818dba0b6c35d8457222204ac8da8891040e034430a85671366152437040718db224c42cf405989d2264a011c33d033e19a400e847d066a1aec69f91c1039a238c06180e1078612bc26b845724124d9c16d86dd064e0c6c88891b508e21d24095855312221af40bb855906a622a4333807102da148c040833f15ba168410d802300b20f1c07f80ef118a065c0898157078a10647fb4157a19a432485e8413218d044e86990e10422436a07fc3c901fe0a0415481130f1103fe07f912102ae449207fc92f01fe00e480143c987920a0415487390f12446c7ed9108879344ac8918211224d0f1e03183c7076a0f0487f873922410f1e881873919d9008e0118f0d23321fc44158a2b249228a21e2c6010e5249ec154868f21190f0e19e819f039a030c8e0801d0d7648249b382db0dba0c9c39d81d30296115c7ac831306a631ea0c8c18f03222a543878b0e877f113c4f343b99cca2f545c9439f9a8e0e021c2c65f10fa20fc8bb43618bd217ca18ec31d24890b665ae8b5f16c20b645b1435194da0d9451c434ba2d217bc88e434188e23aea18fc0dd01960b3218ec5170a26234218bc7fb1de601de03b80ab079e0f0c1e48f8e86232cb493192f919150c1658084e91be90ade379854f051505c60f68547051504f63498f25075e05c4000813d02e640a214fc60d0d150a2e4108abf0069090e8209045075e411a0eac421082e3e6a0d5c3c1076a44820bfcf371e7505ae46f88e1208504f681983af2069039e379854f0d2101de0558077078a0ef47d840779f2a0f2c8a7407182aa32da00ecd23179e01dc903801d027a05ac038836f172a23e2038c01d027a) (ReplayFast.packedGroup 6 0x153c7ac40e580fa23a40df82db003a0a3c07286f51eae3d0c0f281f5025606eca3c86bd059a08e488883390dc620943be8acd154a45ec54d40e580fa079400e828f03ea0c740df88e902be039436086bf14f10c7647481bf05b61bcc904812b063a444439a86bc863b0c741668aa4863b0ce43718823230620ac37588250fda0c7420c8924863b159407590370a7e0c745d083ad159a2a6c1f787aa883329a497e8a6c88230d6c7a4428f865a1b5c378807d11d206fc16d801d0d760a3c0f281f5082222fc359853f02be03ac4948af9155a2adc1f2884914ad10460df802d0ab2444444e831d0a8203aa147c07d11d206fc147889d21520c7644f84e912650a3e0fa807d05b6035c09582f482bf2944274897681d7157c3f8882b08321b8a06bc6d70de21af47ac407d85b6007435d920901ae507c08b81a918821bcc2a7807d1906524c06887150e69035e16d81b703ca48240968127003a1aec18e8f5717960cb40df80eb01ae057a075c6f5037e1af408483390dc6209441586eb082203ac27e828f084215fc98844118fda40dc1a08114863b007421281b7037e107c0b8814302bf30a49248411063a13940af417183ca482409681270c2246ac0b883ad17951046411918310561bac66584111b51039637188250fda0392212c1bf003a107c1fe8423837e050c55c828f0842108c9328a68884720943be80eb053a0994535442197a213945f2414388421b04417814309ca28d2210c6e31bc620943f690371bf213946d7441f822a42a427e4115a8ae139408a44198d821b0c522441797ae507a209d4e527a50dae218836a88230384a438bd325fa2f6a1ffc5ab15bd0ece00e94a707650ff635d8eb080071b4c32880031806215a1fac9af09d225921f7c3fd22f90b3630882cc87cb26c4277896487bf138c52c43d9999a1a1a1e7c457061a2e8478841bb98ae0f3c0dd43c19ea642841e08850879f036412c88c2879b478ca4343cb881e23343d1436994120da450841b5895e06d410c41cb8342072c29e43c98aae05c21e3c13312190b861bc82e082e31af40b8808d14a90f164898af68787392c3b289a8877f36f42728e06877b1174a1743b98a82160c80d855e8513038427587c1271e0a2463540e181c24e349c943b7a59a4bf21d9caf7075f15541d6c19b01f10e7e06480cb0cc905c632f86bd0bfa17e4067817086a702cc119808681c336fc6da8dba816303840584087810e0edc1a9914f0762451a1c6d0bb066e4502043c087075a45341d9914486a70ef41d5915c86970a74975434391361a0a18ec1bf1781035618e80d486831bcc3d9431d8b8616f4536430992fe0bce2748a5885bf21ac43742d989d213bc6b242cf94de4f3c52e42cd8de6484a15bc0d9018e0b3a146c6d50cae2ec2144c6291c1d0a1e3b6891f128a12c4495423da1a232aa117c25702f1084656a84e91add074e3ab8597129a3b6455941b7915a25ba0d3c4bf10c506467b5810882f70f7492941738de6197c1068231045e279a0b8c55514aa46dc332410f87ba45d207cc3e30ea103ae6d484e51be503966f1903714e503860758dff09f63762058c0eb1c25021658884e91c0d01be1ef8358807f2ea40d3870509f63782011c7ad13610076691801d0d76008c01f81c723022eb41928323010a1bdc6cd80fb00dd02161918325175a460435d86fb04ea043c55e806f81be01762899244807f007436e802311d20b6c9b39209007e1bd407c8fa7257a03848688231166a021407282bd0cfe19a47538add00de2f9c59182fb01822e0c19d828900ba125474f80b1163231843aa40e5803a008c474803f01f24af490480e104621bcc07281fd063e030419283231cf20cec18483ec81cb08c40728273249a1d12072c6f3063e2b7464f80c081c319140c0833c807f008c474803f117a355201fc01d0dba008c47482db26ce1aec01f81fd0282038404787871aa9038e45984f1116903869b382db003a1b7401188e90d7600fc0fe814103d207bc9048127064e03a40849493012e15542f292bd02e100fe0119209024e007447486bb064e00fc0fb8cb9019e03446f3866301c2394495e40e19bce023c3da86dd05b62f5426b819f0ace15bc299885d0eba02ca01fc01d0dba008c47482db26ce0cd435d82ed028200fc015808d005a022404780d1040e086c20480e30dbe4af407080e511da13c447840e580c60c1c3cb8f051066065488140e38112023c36e814101a2102401684d7198202cc07280e18dba3b1c17d403fa6ce0b6c00e86dd004623a435d8141064e4824093803f11224c7419186ad05f6125c24e920717aa038422790f5188a3edc8a88171044607843088178807f4d9c16d801d0dba008c47486bb02820c9c904812708fa0cd4176821b15ee320c19f8985012e48c42aa8b6702da197c0b886df1f4e4af41188323067a0bec45d81c302f61bec21a84910c4210441f9803f10fa038c18387970f3a1f0c7828727071a05cc300901281c734f46a18d4b1db2353a01fc65f04360cd417683070f321e5c3ce8bff0f863c14393803f01c61c2465e819102e5038e0718d31075e404480682151fbd06466a2834282e71c244198f7a807f0f6401f41718cbe2f5426b80e1000e0c4444a410f8d7646045d6831d051a47e416680fb248a34ac3e98487091e0bcc44840f989ae))) (q (ReplayFast.packedGroup 6 0x2a020c0410d9a020403e888300820b6c35d801d283e05340228c80813704cc38840818082018e16d941f035233f2020c01d0d76029c04084c9015e529c57b80410dea0b741de81ef02c5010605380811f4e029c95e86bb014e07dc04086cf015e480400e81430992529c57b82db2412026c0d5801f0832501c0f783b30cbe066c03e821b05da08c417d814d092a336419981d104fa01041e0806302e2069c3d883070f2e1e6c3ce8f050f121c9c318883305523dd43378f7a8357501c110934902e5026e05380af003a050c04084c9294e2bdc0f7819b07660b6c19f80310d9e501c0fb83f300fa086c35d82ed0de24b748d08299065e396c9188097046208cc63c82fb0922505433092870782018c0b881a7060e0a043cc87970f3a2ffc78287270c6220cc04d8f4b042a3dca0d3c171066e0f02057c0a7010213240574081814e020416d9209024e0f32040d209034e020405341a7814e1b441e4417199da06ac66340a7814e07dc0f7814300fa1aec0b888e9061605441a14171814e079490481ef05ba06ec03e8143059a344a053c171014d06660a6852282e30b140a140a7803a01f40cc80a703de072a053c0a7034e07bc0cc814310ea05c20a0c6d50de22d1c2e282990bc2050428d92890d2d069e0f781a70286216c0cc807d003a072e0fb81cb0fbe0efc2728dfd19262fac701829d0015072e6438db3084233420d3c3fd028506660a18c25014f029c0e5841f03de050c0d381f703ea185c0cc40a78396107c0a181ef003a1cd405341cb80fa344c0d3841f05b60adc03e814303ee001c0f281cb15fa13141e742b783ee107c03e801d03de178457e83c3056d069e20f807d2412344c0a181ef003a04ac09981e5034d10865ec8dab1b7a36e414e85a31079107e20f807d1a25107e03e841f00fa344c1e2c2db0dae0f14904441f92522bf20b1c55502c50eb63068f0682870b6c0a19209075a23a409383cd0992355220cccd923450fbe365866087b335fc2768e0c879b1b4411d43b987160ee20a1c14302ae0f320a1c3cd192e0f3400e82db00fa1aec0fb814326d10f361d68081075a1b441e5d20907930b6c1e2c12b047502063688080875b01f420042b7846e0adc77743ab89c627da1a5c90f1149084610884f509ce2bca043c29909ae0e840434343a88a36aa18ec04d0a790c4654f84e917d506561f4860880fb07bc03e403d832a00f203ec1f700f90b861b88ba0822f1aec17094a881af396c985407d80fa035c2ea8c5f022d0a3e37188250fda15946f190371b01029e904812b02660a3c474801d0cf20db4a6a8cd9014d035e03e80d7058b185c00e8f0724320d0a088c01902210a3e30b93da833306641e581d3858a0f620ccc0a701f60f620a1c6dd0c7e01140b340d781ae23a44b640d781ae06640a181d3037e06bc08a90370fd6460c4008c1311024c6ca0284d9145d050e0df814309f906660fa81e501ae0b6c03e86bb0de21b5c1478b3f0622066490480551aaa2e3c14c802d0186468c946869683331bc435d80d703320a3a09ec13d108d0c46147807d1aaa1bc4783867b1ca50a3e06b82db0d76095e36b86f1072647cc58f41df86220a620d3c73501e506460a38604822300b41c08f4e81e71af41d6803481af21d403ec2db01e60a3c16d81bf01e6035c0c8807d03ca069c08881cb805a15640b99110822348240f2812b0dba06fc16d86bb022205cc490411188ae04420d3c07d095e03cc0c89209025604cc00e88e905b61bcc88886bd0186072c6e3419180fa2ad40fa81e500fa03cc25788bf24122e841868a20822312bc23940d781e601f425782db0d761bc436b8111125207940fa8191079e035c59f89210cd906464948dc682230b6c36b86f101e601f435d811103ca07d40c886b3156a22fa0c8c6d723e608ea088c0f311d207940fa8aff01af0b6c06b80310cb903ce16d801d0d7603cc36d941f022e1bcc2a786b30ac62c7ca49849d0b3e194439a867881e701f40df82db0dbe007435d81110322197c18e86dd01e61bd47ab8f43167e19e40fa876b23b6396c91880970bc2304c3db8c71075628440a881a681e701f40e9807d01e624dc50b40f3803a06fc03e8111032206dc12b831d2412049c0f2812d0cbe12bc36f8ed910f203cc4fe81df0ede17844d58c1324420a743138b53213220f426e8c8e84af29e450290370fda29fc4dd8a83102618ca0e9c2bf1421069e0d78acf1db204520c8c32d03ea044403e801d03a6064412b80d1034e2d1c43742578dbe01f416d81e50dae1bc425786bb15ee042404b93a90a2a2f520e9c6d70de2044435d876b2411064636f890112ae12140be8b2710921efa088c07d095e0b6c00e86bb0de604447ab8f4303ca07d419681d30322077c2aa8cef0d79074e36f8bf9090a05f459387bf0696250a088c6f300fa06fc16d801d0d76095c18e81e503ea06442aa811102e20f12088c6bb003a06fc03e8257063a0b6c37981e503ea06442aa86ad095e206c3b7816903a618441e48767022233ba18ec6df17f205f459387bf12864bf431483cc84af1bcc16d86bb04ae223418e83fd07890c7643b807d03ca07d436b84af05b61aec08486790d5a052c25485151035095e03e88d309ca139c1fe8a1c81cb1bcc35e80351baa180c304865904ad01f616d807d01ca0a3e36d81170de6) (q (ReplayFast.packedGroup 6 0x49249328a7882370c045fb40e588ce12fca0189de81c74fdc260941a816f02dc4ce40d7a982272a063c2b5041902ae320920281531a1c29e81a10392051a043c65f0419015635f9016808f10c429b403b8dbe002c0208cf114090086379872280170cb4043802100aa0084023800b0dae1bc401d9209012f049c16d86bb03d2034c49083550f0d00ee010804710b6002c36b82db0de2010435d803b01c64824096824f19720bec2f58bfa80770084023800b0dae0b6c37880410d7600ec0938131025a08ac12780d7104e46a41aa82070c36101a01dc3270042021c020803b246a0cc40c4403b8042021c0238327033a010442d82cb001605bc36b82db0de21aec176894720fe186c0f684d11a6e205c04b80310236461ca4d928701b2050c64f8245080e09642b787fb007606fc08981631785025e30d894705b61aec46780ab06aa101a023c0870042011c02ac327294d011e010800b0152011c35d82db114e03a2023c0a9010e002c36b82db0de2010435d805524ce2aec19880c70a3e13440fd8b1b085a4fa414c80470165015605480870042010402a8019005a030c42c81fd050e235c58d81f680ab02a404380210dae0b6c37880410d7607f40f480e509a2482402a80d30bd6025a082c997060627ea04bc6bb0de2025c02081de81cb23a401040e380161b5c16d86f10036117c07240a9804202a40438d54815301040988947246a045a043c32d0152008435d91c304ea1bc472b8ae70016096c1978331008211944938859293e4a140438b8901c5021e02080870d7602a437892e90bd502a6043800b04b60cbc1988021008202a491a9221042647c4103802b01bd02a635d91c30dae1bc4020815315ba48d4099862117ba118463c821304f9021e00580210d76470c36b82db0de2010410089470a8e18742bd884303da15c42b68117010e2b040618b1b02b606cc14940878de241fc19784d304a62212005c32d0de21aec054918b02824824010812700820c9c1989221001603dc9b7818680170414010920900820504054885b064e021c09885e300162dc42114141a41200840968131024e0414054885b010e0b6c35d8140820b15ec054d209004204c405480871aaa010416d86f10d764ba45a89235022e04b4103825700562e3a054c021241204c40548d548077412c7db909720ca00ec0824189a442526a054c0a9010e008436b82db0de21aec8e1862103f6395c0c48127026205060a0839283131bc40c48c790062046c0f240a9810e008436b82db0de2010435d8201128e07f419382cb01524824093819b011e030c06780d11636198417d823b0e16126c24886b30ace067c5b8800a83370b6c3788cb9072502a637880210dae251c16d86bb238615a435982d3044d021e19688750d760d0437886bb1caa1aec01080a9241204c436b86f105b6015409680410bc6054c56e819b051a021a0cdc041034902a60a986d705b61bc435d820103fa07b42a4832701521acc093811b0662526a0a9c6d705b61bc402086bb23863ac4309860f246a045c096827d05f608ec245815a8267010491a8131022f167463c81aa8227066c3e740ff9cb60792072d07f04f902a630780a8815715ac06b40a99bce0392010c32d004101de30980c4804301dc430802105b6105c02082a9004201dc0fe81fb03d21aec16d88a724122e84a0f808d0112030c067832705a22c6c13d861f06960aa449486d705b61bc402082990bd616646e380ab092a044a03bc2a905b6008436b86f1008202a4933864700ee1ab42a3827d246a014c02b8b030dae2e6478a40a980820aa401080ff246a02a458140ff85b61bc401082a9015241fc22f8b0281531b5c16d86f1008244444d9845704fa04cc02480571e2a164414c85eb0d2d01de299849927b9008615486d705b61bc490480770bda0bec193814b17ae444422b892908920adc1f68861039e077402980410d76224410393fb01860084164856b0ace2c6c5c481b1015222ca03bd20905521b5c16d86f100821aec03b805303d207f417d85e3064e0cbc0a58bd7222203fc2ac80970926044e9598113053103fe16286bc80ef482415486d705b61bc402086bb064e0b2c0a9805305f60cbc0a58bd72222115c49480ff04fa22440e781170ace15ac06180d100421ffc58d8661171201dc930838c82a7482415486d705b61bc402086bb00a60bec245814b092a125c5eb827d1122159c07f811702a64acc08941df902e077a162c0c305890bae11f81f485a7080436b82db0de2010435d85150bd2011c2f98b4701a2146c9bf8cb8858b0b4473a42b78de20eb2154c3c5036d07de26881f684fb010435d8ee684a700a40168460844f1ab416d822683ef0a6422785eb1a91069603c85e70a1a07da063c0c705d504760d2811c849f1bc44a842218a9e517a0cdc3f919fe0fe40cd42158082093a0fbc2991a6e13346a441f5936e40c20f7ccc319f60f4c674400b85962e2400541e5a36a18da0e5c6590cae037a0ddc04f05a506ae0278d5683533edc7429022834f2db42758b7883370a6c5db417186062ada08bc0410a92379c08b836082c734dc2668d4d18ea08fc87e41438a9e1b4c37887151912094c9ce802f08c101f603e8990815f2dac27a8a96814f265425c89908103138c547407d896a263a005cb9f173a2e5c5908b3b0f9e) (ReplayFast.packedGroup 6 0x1ae42f083270dba507c85886ab04bf0b9c12f41538d72178436e941f21620c9435582e702a623ba12fc5e103e21cfc0a9c15307364adca2640518082014408cc06104ad014608c80410dbe533c12b84c300a2175466e86c100821b7c295861f00721b740df81e303e2378c12c80f9006a03b64778e9880a3010436f8119299e095c26181bf00a230fc92482cd10564a3c12c40518ab61b7c2f0832d0de200e408c804104ae14ac22b86b903e208c4028921d01da0db41c8891481db187c21180f901d9014636f84ef251500e601c825f19ea014401c855b15d6010436f94cf0426014430f81bf27b630fc92488250546175482b8cdc8547010436f94cf042606fc01c825f00a2187c9ed8c3f2492209429580a50ab617843e686db087a096411086550ca62374205842484bf00e402880410dbe135412f82b5243a078c0f8808d08420a060e1813284bf303402882330dbe13545c9804104ae124c030c4eb058d014601c805119ea014402086df11ce018427882c680c3010436f94cf06c6084c0df825f0baa2aec66e8061187d097e02086df299e0d8c1098039037e156c2f087cd0db610fc0cd8c3f0d7e0e1c03282590c46184c110419b80821b7c2958331065a096c197846480a301446aa41818ab60dec1a2803d2299014608c82b50dbe135401c855b03360c6c7568051094a06044f0419b8072046419283270dbe135460681bf0ab6178436d831b00a204bc01290b1231252bc1ad837f068e167c3118bc1033620943f6856483371b8c3618a4c82331b7c02088e709da095a076c1e304622d3490e40398dbe156c15583270072187c07686db078208cc0b4852109a604445c98323064a206c55e85370232037c37d848d085a1a6ca2641698c3e08cc36d802f06360f042ba82b504361ae414986fb2626083474e938517062ce45918b4d0c7a03d4392878b126a065c5cd41438c3e13548c282d90db600bc0f888bf11de11d4a0f83250049049636d86f30a9e314c7ac86b10eb103b630f8327008206fc36f85e106360c94a0e862321b203b409c852109a62f044608e891d161bea076c61f283a41a415a83350436098424982cd02d2278474e8ccd1d1e2354951938517062e6c59c8b23032e066a01cc2ab064e06fc11980390aea03b499d41198c261dec327822081db01040f881e3056a0cd410d82610ab603b41498119095e2ad445f8306823304946f18aee81db1b7c60684d517661474879913b1f6a0a040768ee1054500e611981e305560c9c36f855b0bc20c6c7568323064a00e408c8abd056e002412f41198ab60dec36f84d323820e941a9811880733ab430c81e3056a086c130803905262af45a682b6807319a436f8c0d09aa050c8e08bb3074a238c8b090f322763ed48b5902105020ed401c92c8855701040df86df299e14ac109840d0db6175401787cd044e187c21d82ab187e0ea44128823230610f41b8c37104b110f631385f086e31afc36d91bb04410aae30f832d04b60cc41978371169a0aac82d80de88770104137440d808203ae66e85410dbe533c10981bf01d50ea661d8c4684df2adc17f8aa6835f0db498883e3075103e607c836d07c609bc20640bb835e02ec27693fc835f06bc66493a5192910d62758cce84af095c4fc402f805e0b9411d410d814a40f40868186884b0b647f6903d02521cfa205c40f048e062a18ac6110816180c3a8809d06290dae1b586028847078c0f88b4b0e7d070e05281c31815108616c88f2883f2ecc66b4419a9ee30d2125c23f2a0504360868bae8387070c0de82b5243a092c06f83e100191056019831287fb1a7c396403380664f0a05dc6df0175066e140922c82c7066c0b143f99d4a49921fbcaa30602177a054c61105861a1c0548623095e2f021e9c21d0b090f26a0e88d881032a442778080878b0f1427184e915f50f166f484ef15e10b767a1821505ba4f921e1d0370e561faa004d06915b63ab432181c9001101a6034903084ff09fc91643c18baa05220b3c6f305b61b7435d8166877f27c4181898c877b18d493243b38426533a0e5c3310dae072c3858519189d0eb66808968871b2a341818a8a86f313d494543718dae194411043698a9e2452148c301138106463f4903681b3183406c829103210d862a0944086ab1fb4766434b8eee0c044c684f512c50d16427836886871314569430d8ca2394a185d18327310c1e23a8759090211ca176c041102d0a7e0188b2a843f087c14f40f98aaa03e216cc459061901d6989807485a70dcc42f42c98db6161a159c12905650b1613e8eaa856f0af44a4429f882a1eea13bc277053e061a154cf0f27910a7e0c5810d18f10a4e35c8250851b18a48e742878fce02b4344829f199909664ff89d084af0bfc4e5425389e2239a127c6dd0296117ca76424587ee15149e98583068a13641eb42278dbe4a2c27a88e6842712ec2c582ff138d080665482ff296507de0fb8303111107de4658301115d079616c85b083bf52cc18080a683671ab4451847883574dd44e841a586f20dc456341a1803604bc2ce419f863606760b18325033731e42d293c8831346749224163838e48f208dc11b1259056e29d853d098a261a0a9c28b006a1ac41cd84ac8287149421886868283466c2c78457098a040c677813482670c6c5a64115959e06bc9d281148263))))) (q (q (q (ReplayFast.packedGroup 6 0x3f419380ff837e077c36f8bb30a3a13548b940bb802600e40a480ff056a02ea07fc0b702d60c9c76c84a6817705c4009803903c602ec30f921d0402075414040bb8072004c0a48327064a06fc2ad80bb0d72066c37b861302321b7422b822708e653b417b80fe844f12bc098828f104a1a3480c4119867204620cdc013064e00e40a480bb0d72066a0bacc0d007a45b20b8c039002605240b882b502e9087e22f876284030234044827a83ab1ae430f819b864e05240df819582e61bea0bac039002605240b880fd867a0c9407e4171837e156c05b881f02d60fe425781df1e2203920b5c9990602273a08ccc0d051d01b62a784270329018678d8f190df5004e01c86df03b614ac009811900c2004c36f81db037e3374979816b0f9a01b416384c106ca0ef2036c6c10dbe24a44af8c3f06b618a49d28f4900da1fac1d887f7086d018600986df0a56076c01c8061023307c4075c5ff11de3bdc39f406184ae018436f92f319ba095c261920f104a1fb43c688e70c3e1b042a0852b03b606fc1378de303361582053c74d02e1004e36f81db007206fc2ad80eb25e6084c00982c709a60d948a881f126fa3a4c2a88c44802706fc97982130dbe076c29581750232239c30f80a7187e1afc6f18013033709641ad80f90845046636f81db023203ac0ba92f30426066c20e86bf187d05d60df92f304261b7c07582270c3e029c61f83a90d7e208c6f1918306e1046636f8039037e095c10081190db605d43e684d525e6110c8b641758dbe1864a1c88c7187e2fa412c4119807206fc08c86df04ae33741009265104a1fb42a092f324aa239c26a852b03b60b641d19163071605d40f881e3084105d60e79351217105c61998cc501b61dca062c1710101029e35c886c814302840d04039818a007401c4077975a071c13b8f0704e639e40c34039818a1b7c00587350ab61b7c01c80a7018a05d42f381d503d20b6c35d81fb00ee00ec35f9209001606fc0fb8071024e2b8c115839b0dce156c1bd83bf1682097ca718ef883ef18640f492090d7618fc2629213079e0c74a238eef13c105d606286df0d76075430c82ed02ea23a411686fa82eb087c0628071043e031436d83ca82230eb427a83be818b00e436f81db014e156c11881d503ee3ab40e081c90646037c3248ada814f093c00e80a70dba093c16d81e92412014c36f86bb03aa186401c81bf0ab600ec35f8175043e03145ea84d705da097c0388b93077e044404b425f9bc613c451b41758dbe002c16d855b11d204ac1d685e705da05d439a809a82eb073c9c281751631029e36f81d5049e002c12f80a709a234dc904821f0db601c41768b93012e3552152c1270dcd097e06680cf1eae41a419940a7849e007412782db2412014c0f4865d11d21aec01c86df014e087c2bc84d505da2e4a053c0a7060632a2127c1d5007206fc36f855b03b60c9c253824f04be0394151d2b91781097e1928327037e1b7c22b85e715b6188c2c692b71fd62f02127c4a703be107a118c6df0bcd07de83481f6843f156c36f80390bcd075601c86df0ab617aa0c0c1bd049d01c616d841680a300ac00c8208807306fc2ad80410072014403886690c32175415c8b4902d60cd41938abd1bd60c6c75681410272070419180df0a265074004862312464dfc39f81e3046611745a6923b19ce12bc5e088c1161609e473f8e3b1cf61ce473e416b8c32010466e86c10a821b7ca6781bf02d60b1c260836524de1b8a0b5c63f008a484a038c051007201040df86df0ab617842ba8181056a0c9c55e8bad06460c940b5861f03e208cc0ea81390222037c289839d0a6e4dfc03884af0c462f044608b0b0df639fc71d8e7b1d0e087c74041d58d72466c37d91d1243505ae1928323056a2eb455e83270082156c1a1837b027232ec0ea808f2262221c0b586bf120623b497b890a83ab07c406f8513073a4dfc498873f00e22d0432793a08303156c36f85e100a200e402087cd0302010436f803900a214aca6781e303e208c40ea8c3f0d7e4bdc16384c52336108463f8ef70269075630f8e5306620cb41868b69169a416a0c0c1bf00821b7ca6788e706c610fc2ad81e303e215943f887ed1056204c33986231ca630fc92484f1164a12bc163825915a6184c475880e80cf333405281cc80a3019c2ea803900a21b7c0c084d7053e0c9419190690c321cfc22e881b093e037c1cb93f120e250720c0c05100ce00e422b86b920d2186418d8669056a1b7410d826103c607c4119818102960bdc0108b4d094a2ce45918b3524e61e2c8e482a483031ae40a9d21b0df5019e028832700721b7c2ad85e100ce2f5426b80f50c3e46140f882331726054c0a5814d0e7e11741cd93f1256e01c20a9c1e30bc20c9c36e941f21620c9434e825e81eb1b7c26b8bd50301019e01c80510ab61b7c2f08327056a078c0f880670c3e461407a921d08420a8c24a814b00e224c400885fb056503d630f918503e2078c193804102a6052c39f81350f95019e028855b0dbe178419381bf00ce371c3bd88870d7e378c484841d11f5019e01c805108ae156c36f85e1063615d419382b50dba086c0f181f104660c94151814b12621cfc1cd944d05560adc379806717062ce45919223152a3a745cd8fe703aa03d43c583da856f1ae472342ab864a4ada151c32503c6) (q (ReplayFast.packedGroup 6 0x80600181e587be2992085c2e70216507a0efd2c50fd5075616b8ae48337066c3f941bd8a62521a0daccb51db2280a0d4c3b706c1069e17787e083371f54235418d888613fc9da41758c2e05c466683c882e3185c06f85070f45054638381e48287324c1258e0280471ae40a282c48027386c2718e0a8007004c00180230ab6006401582068047008c00180410dbe14ac02cd18115fd008e16f8003800600740a180590046000c25791f9036d050e02c80230006050c07181b6828701640db80590006008c36f80f9975a47e424f82af064a037c922851309a50166001802300b212bc8fc80f912d613a451f84bb1419038e0df83270312129a02cc0030636038c0018023002606fc02c83f523f213144d68cd70a0626ba02cc1bf2492209435c805901f227bc07286a30d52046e35686b1163d038e001831b00060c9c0118003002626ec4c08059837e2eb414b832500b202449e4402380060074001832700462dc40118419004606fc5ef9249104a1fb417c856508d2035e51784e31461008e0018327004633cc04cc4e309de25ca011c02301ae000c25781bf0132293c2738a2305b2303422b8f110eb2047c094844714c20c6c2a183fb13c5026626180988047008c07189c909c6272a071c301069d008e009802300060c6c0714111989a363c62840e38222046407181bf2492209440180030d72054422b8ecb0286138c604811b02e2316a08dc013037e4db49d289d1023631620a1c4571d9606fc92488251006000c35c8c07028631440b8c2c302aa11244e891330419050e00981bf26da4e940a14151823206fc20f414393a2313408dc3af00c1038e0df9249104a1b7c071841e8233296c2718a6682235164a46408181020c0455340ff834e138c2728b6e80b309a40c6877f0d1a4c7a001c059000603fc02087530759016600180ff00820c0c02c83ac81ff000c02088e917da0c0c4c784e5132503f630b809d185503e636e858f233604d407ac2e71d3103ae36f928b09ea13cc47382c7098a163c8cd814105b204d44778ef6800703ac36f80030ea64a2a075c2ff0dbe000c3a7928a812f507c085823a8007025c1638003197d025e0758003012e1b7c262858f2336257c08f812906b627dc07a84e711cd03d600982d9088e09640a889bf13b20b5c61040eb800603ac65f82c681d71b7c1d98003137e06fc07589f5104a4d32075c1bf088a03963f682f926f61592001c003058e0bfc9bb400380260bfc4d18097037e1b7c001919b1252257c0948c3f06b6039412c925b13922a743f58151230620243b08dcd09b64832072c58f098a111c16c8a9c80071b7c1d982ff138e1b0c00989a3012e06fc36f86e3104a1fb43d2880301ca27240758c3f065a1d8400182590a8608fc2fb84dd061d000e0df80030c22072c66e8411242103ae17f81bf182e335a072c2ff1539038e3f682f90aca047c1ad8f551e21025e12b83ab04ae0bfc01dc4e3139100e6a66939680674a6c3d140138026007436f801300161cd40098041007206fc01980e50c3e025c01d8f071032279a04bc1e92412014c15281568077004c0729209007206fc17689e700761b6c04b80ea807700e400982ed037e00cc36f852109a63edc35d80e501c600ec13080eb02de02940d483030452280497589fc81d700cc0db40e580260074019801303d2482402982db00821aec01c81bf00760efc35f82ed13ce0394084853f0abe1fc4415924912360c0c278898e81cb1b7c29084f1083a2822071c27913b61cbc4f3403380261aec01c81bf05da279c8c58013003a23a401940bb808213d41d640618de60da202ac1e901f21972019c0410221004e01c81bf002605240198061016e01545d691f9230212bc1938325094e23fc9b693a5035605ac30986db084d01b60d580e326d901560db80390026052403080b7037e0a4c0d583272062129c3f6805480c3004c15a833d00721d9411b404982423b6410b40338026012415a80610066187c08d40338026012415a855b00a2004c02482b500c203940198039029202dc14b80bb0db606fc19384a70236343405281ab084e23fc0de810d081d018601980390026052402482b5016e02ec03086f70c3e184c0d589050d7206fc19384a70d7e4db480b84af03be1fb460c8f1108ae496c5d3812f06b64a52030c01300920ad49ed84a70072052405b8297037e1b7c14981ab0a86189c68693a3036a0d544094033809209d440d80390026052402482b5016e02ec2ad8327094e018422b86b9052e1b6c0df8033103e1cbc1358f1113ce12bc2878d0d041206ac0a2806c80c300e4009814900920ad405b829701761b6c0df81df2492343441581ab0dd6153c9d18623101e300c2ca40498ab603f4024934300c2046c90e93450066076401a80571e6501860249343007202ec0df855b00c2115c35c86db268a205c4f3850f082a082402b847880c301240098327007203fa024c013017600e40a481190092187c07a4049823208dc024820101d606fc36f8d3709a2018208cc2371c9a08dc0248149037e1b7c07584d5028605d207ec81b002600e40a481bf01fa02dc19384a70d7e046430987a90355046601c8013017603f419384a70232115c35f86b90db606fc2ad8033103e3c4440b84af13ce378c28781ab0412109c0a283e91b1a203a08cc0390026) (ReplayFast.packedGroup 6 0x1c3c9618b390b424e84048880d028614120cec4571d961b7435c82c48023115c76586b900820b0415791a301da143c008812e81db1a9c06091d301d9004622b8ecb0d72143c008824709be24541cd835901db4e849ee401188ae3b2c36e87cb01da0042087c4d51752086428e8f17025e00bc36d84490cbe043a0cdc0031af5009e0068327004d063629389390b6d062e24f819e830f3a2437d41258c222eb419291eb137a0f8418a924480670c9429d815b00650396149831b059a0322013c003004e003206ac6390415032624f819c804f009ca0c87c5001e28ec6f58bf2804f010401380c902c24af42d080d501ca132498a81b481cb061c06a86b501ca04920c3ca0909e24c5450340e581ca13c41b28f490fd61fdc98a8a1f06c228aa072ca3d01ca28b206aca3509e20352092ca39044e29d2064c6cd02c1009e02080270192035c64b81e481af13148fc8140819300e490384cb017e032406b8a6714be2904072c6c50c52032a06bc0c909da035498a8a1f031a28aa06ad3151449032653184ed262a289a01cca8126b229da013c6f30db61b342a78f5905ca009c0f284c508020b64092402780821b344ea86f30db6153c7ac86b10ab6286406a80e5106e009c31182210c221002013ca8514961b1c18c86fe801b003401384c9192e542c5f74027804e0034064803912fa156c96e82990bae16848d084af065a5064020818b033615040c389c5145a28dc4ee80d7145d066e1048a348317156c4e98a49147229ec53a89e906a21b2422881d481af115416b86250d920a9a064c00d004e4b748d084cf283200e42eb855b0532168419686f114ae518c08d80d70191046e52084e3147d032606489fc81af189436480ca81932ac44f2849327ea26d2013c039001a1b440c591ff0996506436686d10dd2168435a8041004d0186a0c9252804f009c03080c901ae29141148a2c81af189c3638ed90a86284c51a89cf26ca4bec27984510fd628944bc90ad08fe2792064ca4714e606a450a4061942e292451c8a7b00c229d2013ca7f14362a0c51e8a79004e4d9204ec6d10d6a046a013c7eb03be1fdc53f8027149900e6006809d0192325c264855b25ba0a642eb85a10de6506435a8cc9007235548c587c9039653cc3f6881322fa110c5f740c9801a156c04e92dd0532175c2d091a1095e506435a80410192035c104818786ca228427287eb0a8228fc4e484510d92069c0cd40d786ca29d44e98a490a821144364820e8193003404e92dd0bae010406480d712fa28d44e2897d145a28bc22a86c925ba1684196822d13b9035e006809d25ba468426785d70b4201040c380d71396293c52084550d920cb44f1822d85ae389a06bc55b0532110c37984e328b2124c4d794f30fd227dc40a917c81930034a0c8a39001a506404e897d14ad02760069419013a13243668c970396035c664943701920d9443241cb905e297a04ec00d0da2506402081cb0dd21b342d0809c8337066c450409d8d6a08241138ed9013908a650581df06ca228204ec54108c6286c4eb8a4d06ca114436488a109e2306c3f5809d08fe42b44f642278a82118c2ad8a1706a22a0c4e98a490d8a1144107c4f1144e18445f882d724d227a2104c4e514a5072e00686d12832062c8ff86e90d9a132c2d08a09146a28b451c81a91479062e00681198d9a50640c380bf14ae2ecc08c838f276a0e2c2218a40830f297c07ec4e314a502762d38a27143e06a451540618d92169c92e901b28450036001816104020104001855b0d72027436e919b12be018453e8a5901fa061c00682170dea0b8c1248e5b04ce11fc600400d808224a461f800314ee18ac4af835b299e05042d3884127963fcc473823f07a200344dc41878c7e466c22b86dd0d72042c2ea85ff008a0c4a07ec00300820274100806114b229f44948c3f12be0d6c31f858f2336131454080fd14ee082445092390fd6136418540fd8006010454086270a86115c35c810b299e04d497d88e7025e011428740618d720554100809d12be0d6c0208929187e000c540806114ee03260ef88a080c3000c04e82010b1e115c26286b900c20b64200409d813a000c06440cb8b4e0ee2064c0410d72296427484e7251611fc473409d800601045258201044e1b5c198802f013a29dc06480cb065e14b406f8a5909d2139c94588e701fa114a065ca7d14ee1bc410b86b91502296427388e72316533c10789b88193000c06487c5150103260e580cb019201040018a5909d2139c22a928b11ce04bc30884af242224fca67835b09f222843ec920a813b000c198825b065e037c0208a5909d2139c94588e711ba02740c58187021631e2113c0030082292c61f822714ee08b453e862b0452296428184e72892239c41b8617299e169c2f842298006010453b8c3f149608a4540422d80061ae41168155150108b60208c3f000608a652c8503071e0e2ca6742278082000c2ad86db005e089c2ea8a5909d2139c94588e713b6185ca3a9338844f000c020822714fa150c36d802f149630fc3638a810c4e08a44738a590a0613a422a86ff251620dc097881d095e0b5409f422980824beca6742278db600bc35c80410de6153c7ac85630d62296427484e72516239c765806101e60db41f18786842f1d8463442099502168c53b412f85b223cc1ba812f08f5))) (q (ReplayFast.packedGroup 6 0x3fc272898e821f0b6c0e292088203011436891ff0996026418d896f01bb0c945d680d5a79202940dd4099938a0bf44f940678da247fc26586e90d6a0c6c1928bad27920aa411a80a503c20dec5bd404d86360c945d693c9064652c2022c067009a01140f4920900a6206c1528d5480cf013406e9208809b026402280070ab601849038327063612bc08082bd1d5a47ec6f689e100ce0134a398d5527360352080d2bd0b4218e4080881b14c635545ef94650c3e02946704101800e018431c831b240e131c0808a63021e4af42d08639014635dc01e93011ae1043e4b88af915ea042e36390170fda4552080cb7516522e1c5c58b85166e1b1c2a1901705ae207422a8b7881ff264c4e482fd13ed032e4c689c305fa27c204cc09909c603fc06589c881ff001c1384099808a02640519458809301244b140f98b7618a40c8881507a619d2033c32506460af430c8adb01f2019c00640f995b6190c0a388e320fa0ba412683d500ae05da06ec2db0da2325c0e240d594be278c5078a4117661a5452740d393422ccc4eb40cb85fa0eaa060c51d1735028e19286b5014a187c42687711b3502460ef9036810b0b6c9048127047501160118045010a2fbc95e85d3000e156c4748c970122283c520897514be299c36480cb09ea18ac51182cd14c102160118007010a1b448ff84cf05b61b4435a855b0146482456e8817025a034c98e81dd05f6125c37a86f317fa2cd2051c55b12750216042802281230b6c91a8392808b0114003855b0122028c06089f9141e298c51889b10b820a841b2891d0aca319c3fa803d0f0645ec11c80d514ce4b7437c85e481ab188c0c9862714be23dc53040c181823324a7e85bb0542110c63383652a25030621a80c109d6329a060c4430b7626944f9829b06ca319a051c091000e03fa048c02311d233cc042c8e9013101a64d282fd134501864ca89f905fa272a024c96905fa259a022c01d0047001c2ad8204800f000c00388830da2506400380d1019e03340618089005a00a400c802b011601042ad8049004647fc366928d2346132c09d8381008a198477e833304da0a6429a8927027901162ad801900560352011c049000e033c0668efd0046175c96e83328047001c014804100320334061804903a23fb409a804528320344067802d0ab619840118049000e00a400c80cd018607447f6855b011e0224016802b251a01841c0850080474684a0a946b1a32468c011829880c3001c06880cd0232148c1904045800e033402480450d6a39540304023870244c40114049800e0344061802d00520064020855b0d9a481c1d091a3009246042658135070244c4011885c8093001c366941901a2033c024866100c2009c4824061800e006401580410ab6082a024c327000e5064366808d011e034406786650c0e18444824037838e00dc98a818a804f031c4264023848605fa008c325039a41f40f8873f11de117c0a5811c801b09ec0ec8132800f003402080030ab6009c0038011064e008c3669419257a168418d804b07fe306c5548aa300923b641fd85431b5e13cc582404b89920c6c36892bd0d9a1ad45d6849f064a0ad411a89bd2792058c0519245085210b406086fb013a101402590b10ef20bea025c6b5029e47cc72340238006004407c8d128023003c35a86cd28324af42d08d55103651942518327051201844268bfd03e9001e013800d00224e5419a821b0006156c0098211002e001c13082b5035a2af42498325005e16dc10689e1262604cc218842b1d1e3a7454a880d17062e6c59a8b39127a065c13f40178082035c8cd858f021604d2003c55b002608441938023000e0b0c30b81d3064a05c406e818c800f008c2ad801306360c9c02083dd000e1784042801706561c0441d80910dd619d414b8bcc8047156c009821100460b0c2ea89da80471b6c017855b0026084418d8327010a012c034820d00461ab44c440238db61ae402080230216040c18940918392056a034c3250db6010414b833b137a14f429d84af09f210b45de859f0b421abc00b82bb0c4e377409f8e028097010420193ad086210ac023853b0f460cec37b8bcd05921ac4173804b048e514c204404b8f9605148db4017980a38d45898c6500d2328a009c3271bd62eb4192831b056a369c9e489bd01923a3c922863d085a004c1ee80070bc2040488f8d271a99004e36d859f0d5a47ac26f840508f100460068327004e003400886cd28324af42d0801700262be457a83c50c4e0184426831b07ca0bac5564013801a009c0088017192e1b4401792bd0b42481ca0c86cd0d72128c009804b0c3e0652009c45b08da11bc009404b801a00440138017192e1b4401780410ab63b2c1054017992e147495e85a128321b3432f8d771ae205445588543093e0c94362862b0b6e48dc88083d1107210cc3f794248023009c00680030022066a009c01701461672008cafd00220ad490e81e30265004657e8013021e115c765831b00220b0c30b8449093e0c94191820d234641c4618864516722dfc3458b9b012214142d084d90285004657e8013021e115c76586dd0d72156c008865f07ba001c2f08f210589004622b86b90ab600440ce812f08e6143c73091ed041a2f34838804b2475067618d84571d961b742ad819d0d56127c17d91a3179a0c8c10686450296) (q (ReplayFast.packedGroup 6 0x3c5f7800f291a003c07380e101d219a40538a6714be18a4679816f0d7e115c23181bf01320dcc78f8ecb095e079c0d981290262363c5df824901e62094415843928c6200c3fe86eb04890386073800f04ae0c9c00780e70cd203bc053801501ee34dc07093a710461f5c5d98a3102364b6452f40f78cd203bc00a84d50432026412040ef801e03a60018a5c81cf003c00a8a6481c31b0c3608dce814f0c9c05340db80062732007c271001e138c05780d993ee0bfc4e440af802a0f7a01fc3af1829003e1938095088619a400a80a709c6003c9cf84c318aa19a4088400f8cd2029c00a800f2a12130c2218d8f01f9003e2718e0b09c619a4053803f1bfa110c2d686290ce6204c3c884ed09c6003c7368d6f1e3e0dcc0d9811f04920d5c649403f89c6110c195803f00d237f2053c5470db61adc2e894950b12158c622842f182a0d1c2f993ac81330b6465693ee812b138c0018a508123000ca384085847e443203bc1b9187215ca034c62907e1019e03084eb006302644c74015802a00c403084e301fd00c694f80628037006c018814b08be029a031c003277a297202bc00328323a9c38d402f85c600ba02ac4ef009100e60348982805f15cc02b8108802b005420d86cd0409005600a94191d4e081200ad2bd0636475c01782052456159c2b6856f002a0c9c19e888f21a20c7c191817901be03ec20783eb0129005695e802f040a15bc2b68567105a475c18d86b5064e00e434c805518860c8c8658179022e222c402925316f62cd49518b23152a3a745be8b0b01c221f441a836706ba075c083801480ab4af40178205064e00e42b691d700a31ad4022c0250df500e695e82050ada20b490386b5098e3aa40a9402f80060c6c94f9207064e00e440886d1098e00bc105935f034100e6001929f15564af42d08173253e481c36884c7005e02741059341186d009609c8b0b24a62304090862700e9008e00188108043068c0128184800f000c5b2400586de0ddc47740038006011444180510046011400586bb000e156c00286db004200e4904822b00aa03a422e839b27da0d7c03b876880ab4824115812d024e0b6c00586bb15ba4c74103941f029a007402a86f50666360c14a878f04a901560a686db0626125c24e849b05060a5429c8f0880730084002805100460114003855b007201c490482db00161574959801d03ee03ba01cc021000a014401182db000e156c49d86db05b6466c2ae845701ce13149598add235e304462e4021800a018c01140058046011400586bb000e000c2ad801d007223a400280210bce021408c80db25d2279c58a807a8043008c022800b0d76001c001855b00aa28ec01086f52432360c3c7402184f213c45144005804600e4904812d024e001c002801d0dba0b6c022800b0d76000c2ad815500422a045c685e308ba024407482cb25662e2201cc023000a00e40ab4055971a036201cc039000e008c0288005003a011400580030ab601540fb8b8d01b501560288039000a18fc262858f08ae466c0038023003a1b74022800b0ab6059456e827d235e4acc66c945318b900e600286dd00a2008c16d80070ab600e449d86bb233604ac22b858f004100e6309815703f601540b34005808a008c00586bb000e000c2ad8067007223a4087869f000a02bc5c6811904f22d12057c0db04f2357a039c4f1147500162ad8007004600e408786a1241204b40938067008a002c35d800302aa2a045c685e30122047430981e900e63a8c10a8329000901ce30980af171203dc1a68073124d02be6cc823c8073019c02280070ab6040401c850d008a000c011800b05b6001c05781c50d3e22a406dca8107ba024453e8be301f2340a057c0450006008c00582db0d76001c2ad80d900a648d456e92b3263a08ec34f8279015e29f42f38b8919a61ccc1f5822481b3178c08982cb01a900e6022800702161bcc080806700460b6c022800b0d76001c001855b026e184c0fd81c50d4200e413c92131aa20b7466c80d916360ccc06d83e902ba180c8688623027a179c5c4413d97460f0c5cb4039804601140058003007104de0338023008a002c35d80070006156c0aa8a81023a02465d18091172d047635d81550596178c1768b88823316a453b410b8ab6143204dc12b0135035632f80d481f303e467b4101a412008a04bc6db012d03561ee914080cf0074011c0450006220c0288067000e01140ed855b00463ab40a4832503920c8c06f8adb0c92179a033c067000e01140ed800300a247e4184406780ce000c022816080cf000c022806700a21314540800703b6156c5258205064e0a4c542810b14f9019e00380450006019c042cb7309ca2e02033c045000e000c5cf8b3103b6014435c84c516ee008c193831b04a22e8c59d8b9d0d8e0b5c2a19017103a11545c040518402011602280290da2014416d8067099208ea033c067005200649048137003a529a033cc9705b600a41e64051808a001c2ad8050808b011436891ff09961324003855b00ce021408781b701aa071c756820481ab03fc2728098810b1b4402291ff0996132406a8085036d035602286d123fe132c003810109ca03fc18d81b7064a2eb406a804c8203011436891ff000e019c2658099020201344b74067808a1b448ff84cb0992001c2ad85df021e046403382048233) (ReplayFast.packedGroup 6 0x8cc09c92750a42134c5c981868043187c15a85e10042011c063866b09261482010c2b509a650f414980870df5005615a8bad00064e5436686390cbe009c3ab4013800207cc031400fa6ba2972000c00100261b7c00788e709ce0362007c0010026000c38b857b001d004e193800f80021b7c00180150e2e00840218001002a1f3400a80010dbe076c0018717005e004c66e803311ce30fc31486bf037e003ca67843f00ca479426084f9010a0b1a019c001002a003c0018717005e016c01b402f8042000400a86df00061c5c0218001002a1b7c01988e7187e06fc017924910561bac3e692f300061c5c36f81db037e0a348e784b319b900ce01080010006005438b86df0086000400a87cd006600de16384e501b100ce0008003002a1c5c30d800f005e008436f81db01320dcc0d981e71526174425e8cdd00ba04a420982b3182a0f8c12c402f84264bca010c01500021b7c94584e901b10056000800f002a00848fc84af01c5008600a80010696003c0018001002a2734010805b07ed00860078003000200544e6804d07ed005600780151bd60b0c01786fd004100be007801505860c946f58001037e1b7c00189db0dfa175453880a9064605d200ac00f002a062c00a896c8043000c3254015801e00bc35b861b24d200540e3804b064a1bec01083fd0d560bea00ac00f002a00c600b81b6802b003c01780a7036e186c1b98015081e2a845438032805f000400781bf000629c401791f9095e0622017c00302bd00060078039005e00040ed897d006200dc27880ca806f00e42bd8036807300bc000800f007213240ed4039805e00dc000800f03b6034c01c86d123fe1ba49ca8ea7095e16842e780310e421934027807300ee140c07f40779322271c17e89f480e718a49cc883910761f6c37592d929c2521c5a1406989e600c2027c99913fa0bf44e7402f801e013c0e38bad064a0c6c191853b005e144c9e480fb01bd00be000800f009e0c9c0178037038e14ec5d6832500860c7c293404f864e003c0008037009e01a409c802f0e6201cc3a1861b167a186c35b929126e501ce19e800f0002013c034802f039202b401b86b7009e003c0008069027200bc39881c900f62c2c4454069a336163c4168134809f003c0178d13006e01340178210809b186c1b98033009e103a01dc2e7043d00be007803700023a9c193804d005e003c9ca933a805f003c01b8ea708361adc000861b005e0cf49ca92bd046a0112017c61b1d4e106c9ca834d00a1000601b803b0002004e2e880e6800300ec0078037253e004c0008929147615ec1294001806e01a42ed803b005e003c94f80130086050464d800080d3003c01b929f002600ec5408a77299e30fc362807711ce10fc03484f900e60216262895f08ae20a491d407782c2016e262805a8003239c4dc928b02721cc4000403b806e4a7c01d816080bb4dac61c8406807700dc009800f272a017407085db0c2a128403b8a4b299e26e453b88e7071600ec021928b050e024c7358b50807726e42ed81e70dae0cc4296803b065a05b453e82b1042e08fc885405d801e4e5401b86b70026021460f8bab18c6303c14e805d0db61744a4a85470b662a4c0ac94850c4617cc61693ed13a210fc10b86771fb20992042c013001e4e5401b86b700ba1b6c2e894950a8e16cc5498159290a188c1f385f3097a4fb416a811f042e0bc454089b914fa1e4c11f8781100e45ec0f785f480bb01740078037272a15ec200405d801e4e540098a4b299e30fc54089b914ee4cf431485ad037a004c007939514ee00dca678a81187e292c99e805d293a05bc2d6939508c614a41f983730366079c0fc84bd117e04a460a833f035e33eca1180ab0ff21424281880307ae487a02ec2f3251500de01b8003007f28cc2728a50806f000c007939514dd004e0078013006e32cc02584c9014e05046af804b014e050409c84c90e620c9c35b861b007e0f7432f8e8d0df500fe35b861b24d2341c01f4037801e004c01b804b975a0c9402e89bc806f13240018b01002e036a009c03705861bf40094037801e004c94f80a7006e0c9c0258d5f064e4a7c35b812502f6222a025c31b253e0394042403780264a7c689929f04220c6c19380a7253e186c1b9801503ce20141ee865f04ba00dc5618b0d16122abc574804b153d00de2748dcb09d20f7432f88051c060c446fe8d2d0096324a009c00f017e47e4009803709a502fe00780bf0191036e2798daa8193000c3d740bf80064e5418240018126502c00040ad815a26e2042c0c907ba494c61e404b8716021200ac61b03ce0c6c1938549002900de01b804a80274e540728012815f4db40d540ad945204e439880ad106225fa04ac2911315003e00780be802b0c8c117400f815e003c00a94031395005600780af002a095a017c6150bb6079c35b86f30a9200bc07b401581de32cc074800f815e003c27180d8801f0c9c057800f012a036c00a8043010202ba007c0af001e02dc04ac09501de005402180f304de02ba07bc5db03ce341c66f89170be503ce04a8cb301dd039e0fc80e681df003c52b40e78bfe23bc77b8c1481c31b6ca2d85cd0b6502ae3639449259a508a027c04f286100ee055832d1911003e00780af0602272c00780af060200ea057c015015e2992007c00f132a003c0738257064e)))) (q (q (ReplayFast.packedGroup 6 0x94437d82ad046a03b2009c0090006003c002800d099200442e685a103b6000419386b70c3a151c36d80130272005c2b781eb03fe205c012845d07362d041af801f2476144c47f80330029007e09c84c90006004430e86b7095e1bec3798b0b02421cc405788c0802f04e430e86b703fe0d0437d80791616048439888c100da119a009c56f12bd0036001800f001a4af400880090db6000430e85470b6615ca006c00f00120034000800300221874009852109a6000c00888171891004e00180110d6e187437d86a90d5615bc04b8478801b00142e78003272a00fa004c005001e000400986b70c3a003426481db064e035c004881702920c94010831b2442005c0e394ea802f035c02240098c3a0c9c26480090bd1003600080130c3a1adc007800d102e4af40ed83270292005c40b92bd0a42134c624401785261bec00f865f17cd003600080130c3a0014007801703b617a4193800980863ab415e81c9038216dc9bc8009001a15bc31d8cba802f0004009861d0d6e00140078ea7002e18e428591c30cbe00bc0278721163a034a017c6b70c3a009e93480dc802f00149ca800f002e01a40244017800a4e540098ea70002187435b800f064e205c0224013800a003c00080030e36004419392bd240e1ad42648a710bca290c30c8ead0a6a0d3437d848914a100160008063002e07ac007803103b6052419380130c3a1adc0028817005e151c2b98035007a2e0c5d381a5004d00d630e85470ae6256c041810d09ae060401c402f802e003c0318001102e07ac01881db0292004c0ff802f09ae2f5414f8035010600f418b883f22d9005e000800f0062076c193801300c61adc00280430bd2151c01d81eb03fe205c799803d008e2e0c26b8ba7006a0e6c0598016808f000400280630026003c01881db064e010c01d81ff1e6607ac2f4854704922f14094803507362d0436e83250b3e488421584e10c9e0fb201dc56f00c500c60098c97001e019c0098005192e00040518d548027004c007806103b61b4403180310dda13b406582d3099d00c6007801303b6000403180670ade07ac368861d178a0e0c0e24017812a2862009c0630026005c00780011aaa34dc26681ff00f22e4c767401780c600140098001064e010c10c84d51766147400b803d22d5005e0f5812e8027000419380630c3a001400792070636133c050807917660304909400787de5052002c00f000a015403040058002001c0f58001000a001c756861d0d6e004c00b81550265004e0a4831b064a3ab456d81cd20fa0f542b78176800b000400381eb006204e400380050a8e106c00986dd00021adc0078bd509ae07fc40b8025172611741cd8e470955009e00091df03fe15bc2ff8034803f0f7405b816b0c52129a002c007000207ac0098001001e001c30e800500620c9c00f81ff00f2008c2b980510bd1007e30e83272522009c00f845d0a960d1c1a4803b0bd22f5426b93f1062e0dac1c2403b8ade4af2013c1ff06f90096477803502124c4c01d40238a96009a002c013006200041938007001e009420d8001000e07fc0078bd509ae01e45c981eb0d6e151c5d3828b006a1ac4002839b00460e540cc93b6804b00942f484d701060a7c01c4025864e07fc03c80251099005e19d8016807307ac0ff803480630004003800f002600c40818dc08067005c2fd859e806300c40ff854708ae1adc48a9313006600de0108134806700ec0f580348063325c017c61d0bd207ac70081ff004f008401a4023873201ba00ac33d064a23fa009c00f0026005200bcaed19cd00560408afc80270004193800708364af400b8013067a0c8c11a80150cbe008c5f3938f00e9005e0008327000e106c009833d0646005432f92bd046a187428e801700462e6c5f380bd01e201d2011c0010a16001a00bcee30cbe14745cd8be7017a13ec058862518e5005620d861d0a9209ac0bc40138002001c30e8d3f23820c9447288e30c720032008c9cd14dd003e001800f2832004c0088deb165e1c62008c001001e506400181f30e3200440df800f002600040f9801500060c9c00b8a7114220afc1514011801e0004a0c81f300060c12007c00103e60004007801119ea005426480228023003c00a801101d6009c0088015001e132447384c906f1009e0138011002a003c264805b251613cc51d4027802a003c26480110047000c38c4011801e00c400a400f800207cc008800314da000c00780030dbe1c641938a710d7e06fc0118a6b0c4e1b7c52e8a11059e110c22640238002000c36f8719000e0b340e14011800207cc00180110e32005464b80228023000c00883d9002a000c90384c70b7d008636e80f48023000400a801100063834a458003056a13bc580921d03c60b3409940118c3e0ad400880a50041004615a833d064a481c26386cd0c3e0c9c09c81cd013e0e7c00693110021005600081f3004e000c38b8001002a009c0df8003064e29c45088a4309760a8a013c00103e6009c00a94190002000c38c82b92832000c5d68304804f009c0f98000804f0054a0c809080434c540064015800207cc0098003002a1c649ca8a332876000c00a87190da21ba42d086cd0d6a000430f918b238605ca00ac0130002000c15a8bad0c96000c0008013064e00545368abd06460ad419280df175a187c0108bcd02d2) (q (ReplayFast.packedGroup 5 0x34004813a801b0c9c001929f000203446f380cf0cce4aec6f380d1019e199c0048bd509ae527c06680c30112022c0e6913110aa1f948264009912e2412002c00100064a7c10d80590032030c8d180cf01a2033493880890116135429282191a0a473443340038002000c43940018002002400986a90dba0b6c35382f5001e1bd4378800503da0034008801d00e223e41cd835f0ed1004617084c5078d00360008009001e004c36e82db05ea014c00293530082005c0068bd51a4100360008009001e004c36e82db05ea014c00281ed003a4d4c0fe8041002e23a4170945b05962ce40628112800b00240018001008200140068c970021004e00780090002004c2a381228027000c0008041000a003c00482db0026026c006801189922042007c00f000201040fe80092412004416d86dd0dea1bcc0b6801d00a6005c00a8ea703da1bc400d8b2f16060b841e384c5039e2c640d882fb16460534777821d167100561658014802f2c5458d40158de61bc432f8b3516722f9c00a833716322a1c32240158de21bcc37a8bb9176a18a467c40118002003c004936703da008c091400f80121b7400082db0082000c00786f50de20bd4002800d099247fc95982fb164605343878491092a486466c8eef1da62a545cd8b7d17ce074459c8b350e3e065c2c0821d0c5a01aa007c00f00121b7400080410006004c00e800d23fe22a400486dd00020b6c17d848b0042010435d8add0625003e00280090dba0004020800323d20032004c0130012000416d80968013000416d80092412049c11d86d70da200440028043001d004600a80010082002416d9209024e08ec36888e9000a003c47c801102fa0c0c03e401185b623a4904812704761b5c368800f0022045200ac00100120b6c904812704761b4436b8005001e010c000800905b64824093823b0da223a429080010082002416d9209024e08ec36880050dae003c0fe88e902260b2c26988170bd2005c7c2913d187220fc1dd9128802301042f480828013000400a8041003a00441c68011002a00243a14011800200740088015002607b4004804105c2007c1df801d0175007e02082db038a1a7c00e800b03fa32bc00bc5e90596044c54085f301aa171c41f401580020044009861b05b60ff40e2400980120002009d209000100460008005001f01040018009001b041453740098da2043a002c01d00030014007800100060034264801103b61adc30e80270006003c002800d099200440008009002607fc0f586b70a8e005409c85ff004900560ff80372335004e000800d001e001426481db0006004435b861d064e00242e68013175a) (ReplayFast.packedGroup 3 0xa400c808d0056022c330800d1636013c16887210022132403081d10c9a4a3422180130c4a21ea009d15f21e2446c7d990932272407c85b805f07120a14111818f04c64a0a008c005000214ac02b800d009e030c00c80d1019a033c0018de70cc202240168029011649c41d38077013a42c49dc833323425054a35864d0276019c1c585350d26060c423400d8002000c94f852a800b000400180050836003c00e800c801f00040018de701a2033c06185d1292a2f341618476800b0074002400d9096220c1808852800b000400c8005000600ac05a8202800b000419380050012035c8c081b68013000400180290032))) (q (ReplayFast.packedGroup 2 0x2e0008005011e030c044801916363172003c001000a1aac34f8029047500160008005001a001c0058734800f001c36d93530005001e16d80010006379c06880290e6a002c36b91a107263a9c17d8491000d00360028001000614ac3689353000a000429580570006379c06880cf019a030c044807f005a) (q (ReplayFast.packedGroup 1 0x1bd43788333003a002c00180070002033406780050de21bd419986f301a2022401480190116003c004866701ae460495d820d017204ec9268e630fc9) (ReplayFast.packedGroup 0 0x406680cf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38573 : (runProg 6 (evenMask 217) (s38573,get4 s38573 0) p38573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h83 h91 h94 h95 h100 h104 h109 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s38573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R Z6987 u104 104),(R u1 Z4 1)⟩,⟨(R u82 Z910 82),(R (R Z4835 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1956,Z5310,Z1956,Z1956⟩,⟨Z2764,(R Z5832 u109 109),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4042 u12 12) u76 76),Z7371,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4901 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5543 u109 109),Z2207,Z2207⟩,⟨Z2917,Z6142,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z368 71),(R Z4512 u100 100),Z7661,(R u71 Z368 71)⟩,⟨(R u28 Z1409 28),Z5045,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2411,Z5651,Z2411,Z2411⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6644,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4750 u12 12) u76 76),Z689,Z689⟩,⟨(R Z1762 u100 100),(R Z5170 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2632,Z5743,Z2632,Z2632⟩,⟨Z3531,Z6833,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,Z7031,(R u65 Z24 65)⟩,⟨Z977,(R (R (R Z4851 u12 12) u76 76) u109 109),Z977,Z977⟩,⟨(R u7 Z1995 7),(R Z5362 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2821,Z5857,Z2821,Z2821⟩⟩,⟨⟨Z290,Z4108,Z7461,Z290⟩,⟨Z1200,Z4941,Z1200,Z1200⟩,⟨Z2233,Z5585,Z2233,Z2233⟩,⟨(R u121 Z2955 121),Z6252,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,(R Z4590 u109 109),Z7705,Z459⟩,⟨(R u95 Z1583 95),Z5071,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R Z2450 u109 109),(R Z5678 u100 100),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3351,Z6712,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4767 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1814 u100 100),Z5191,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2666,Z5770,Z2666,Z2666⟩,⟨Z3587,Z6867,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3895 u12 12) u76 76),Z7145,(R u1 Z42 1)⟩,⟨Z1038,(R (R Z4869 u12 12) u76 76),Z1038,Z1038⟩,⟨Z2044,Z5381,Z2044,Z2044⟩,⟨Z2853,Z5968,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z317 7),Z4180,(R Z7575 u83 83),(R u7 Z317 7)⟩,⟨Z1225,(R Z4998 u100 100),Z1225,Z1225⟩,⟨Z2256,Z5604,Z2256,Z2256⟩,⟨(R u57 Z3020 57),Z6344,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4644 u109 109),Z7732,(R (R Z514 u12 12) u27 27)⟩,⟨(R u1 Z1663 1),Z5117,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5696 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3390,Z6757,Z3390,Z3390⟩⟩,⟨⟨Z794,(R (R (R Z4787 u12 12) u76 76) u100 100),Z794,Z794⟩,⟨Z1831,(R Z5255 u100 100),Z1831,Z1831⟩,⟨Z2682,Z5788,Z2682,Z2682⟩,⟨Z3665,Z6886,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4010 u12 12) u76 76),(R Z7286 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z4885 u12 12) u76 76),Z1076,Z1076⟩,⟨(R Z2131 u109 109),Z5409,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2874,Z6040,Z2874,Z2874⟩⟩,⟨⟨Z334,Z4428,(R (R Z7618 u83 83) u104 104),Z334⟩,⟨(R u121 Z1271 121),Z5019,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2321 u61 61),(R Z5625 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u28 Z3091 28),(R Z6476 u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z628,Z4732,Z7827,Z628⟩,⟨Z1723,(R Z5136 u100 100),Z1723,Z1723⟩,⟨(R (R Z2584 u18 18) u58 58),Z5716,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3472,(R Z6811 u83 83),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,Z5283,Z1900,Z1900⟩,⟨(R Z2713 u100 100),Z5816,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3742,Z6926,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z7014,(R u1 Z12 1)⟩,⟨(R u82 Z914 82),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5333,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2770,(R Z5836 u109 109),Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4052,Z7384,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4909 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,(R Z5551 u109 109),Z2217,Z2217⟩,⟨(R (R Z2929 u104 104) u128 128),Z6154,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4540,(R Z7668 u104 104),(R u1 Z398 1)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5049,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2418,(R Z5656 u100 100),Z2418,Z2418⟩,⟨(R u95 Z3257 95),(R Z6656 u104 104),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4755 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1771,Z5176,Z1771,Z1771⟩,⟨Z2642,Z5758,Z2642,Z2642⟩,⟨Z3547,Z6838,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,Z7060,(R u65 Z28 65)⟩,⟨(R u28 Z987 28),(R (R Z4857 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2018 71),Z5366,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z5864,Z2830,Z2830⟩⟩,⟨⟨Z295,Z4121,Z7468,Z295⟩,⟨Z1207,Z4969,Z1207,Z1207⟩,⟨Z2238,(R Z5589 u100 100),Z2238,Z2238⟩,⟨(R u121 Z2959 121),Z6272,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z473,Z4612,Z7714,Z473⟩,⟨(R u95 (R u91 Z1590 91) 95),Z5081,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨Z2454,(R (R Z5683 u100 100) u109 109),Z2454,Z2454⟩,⟨Z3357,Z6723,Z3357,Z3357⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4773 u12 12) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1819,Z5199,Z1819,Z1819⟩,⟨Z2670,Z5776,Z2670,Z2670⟩,⟨Z3615,Z6872,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z3978 u12 12) u76 76),(R Z7158 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1051,(R (R Z4873 u12 12) u76 76),Z1051,Z1051⟩,⟨Z2053,(R Z5390 u109 109),Z2053,Z2053⟩,⟨Z2857,Z5988,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),Z4246,(R Z7582 u83 83),(R u71 Z321 71)⟩,⟨Z1229,(R Z5004 u109 109),Z1229,Z1229⟩,⟨Z2274,Z5610,Z2274,Z2274⟩,⟨(R u57 Z3032 57),(R Z6424 u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4686,(R Z7803 u104 104),(R Z519 u27 27)⟩,⟨(R u65 Z1692 65),Z5124,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),(R Z5701 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3424,Z6764,Z3424,Z3424⟩⟩,⟨⟨Z804,(R (R (R Z4791 u12 12) u76 76) u109 109),Z804,Z804⟩,⟨Z1835,Z5266,Z1835,Z1835⟩,⟨Z2686,(R Z5793 u109 109),Z2686,Z2686⟩,⟨Z3689,Z6893,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7295,(R Z162 u12 12)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z4889 u12 12) u76 76),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u46 Z2154 46),Z5519,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2878,Z6060,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),Z4462,(R Z7622 u83 83),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5027,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5630 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6508,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4738 u12 12) u76 76),Z7838,(R Z649 u109 109)⟩,⟨Z1729,Z5142,Z1729,Z1729⟩,⟨(R u82 Z2593 82),(R Z5727 u109 109),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3501,(R Z6816 u83 83),Z3501,Z3501⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4823 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R Z1919 u109 109),(R Z5288 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2717 u100 100),(R Z5820 u109 109),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3763,Z6939,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,Z7019,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1977,Z5351,Z1977,Z1977⟩,⟨(R u126 Z2806 126),Z5844,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,(R Z4076 u100 100),(R Z7390 u104 104),Z247⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4914,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2222,(R Z5562 u109 109),Z2222,Z2222⟩,⟨(R u57 Z2946 57),Z6188,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4556,Z7674,(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5054,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,(R Z5665 u100 100),Z2427,Z2427⟩,⟨Z3322,(R Z6680 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4759 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1789,Z5181,Z1789,Z1789⟩,⟨Z2651,(R Z5762 u109 109),Z2651,Z2651⟩,⟨Z3564,Z6859,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7070,(R u65 Z32 65)⟩,⟨(R u82 Z1009 82),(R (R Z4861 u12 12) u76 76),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u71 Z2023 71),Z5373,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2840,Z5869,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z304 7),(R Z4144 u100 100),Z7476,(R u7 Z304 7)⟩,⟨Z1215,Z4980,Z1215,Z1215⟩,⟨Z2243,(R Z5593 u100 100),Z2243,Z2243⟩,⟨(R u121 Z2963 121),(R Z6300 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,(R Z4628 u109 109),Z7721,Z485⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5086,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R u46 Z2469 46),(R Z5688 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3375,Z6727,Z3375,Z3375⟩⟩,⟨⟨Z774,(R (R Z4777 u12 12) u76 76),Z774,Z774⟩,⟨Z1823,Z5237,Z1823,Z1823⟩,⟨Z2674,Z5780,Z2674,Z2674⟩,⟨Z3635,(R Z6876 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3986 u12 12) u76 76),Z7196,(R u65 Z68 65)⟩,⟨Z1060,(R (R (R Z4877 u12 12) u76 76) u109 109),Z1060,Z1060⟩,⟨(R u57 Z2086 57),(R Z5394 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2862,Z6008,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z326 71),Z4274,(R Z7606 u83 83),(R u71 Z326 71)⟩,⟨Z1233,Z5008,Z1233,Z1233⟩,⟨(R Z2291 u76 76),Z5615,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6440 u83 83),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z599,Z4702,Z7813,Z599⟩,⟨(R u65 Z1700 65),(R Z5128 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z5705 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3441,Z6775,Z3441,Z3441⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4795 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z5271,Z1871,Z1871⟩,⟨Z2696,Z5799,Z2696,Z2696⟩,⟨Z3696,Z6897,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4026 u12 12) u76 76),Z7303,(R Z166 u12 12)⟩,⟨(R u82 Z1109 82),(R (R Z4893 u12 12) u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2177,(R (R Z5524 u100 100) u109 109),Z2177,Z2177⟩,⟨Z2897,(R Z6084 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z342 7),(R Z4476 u100 100),(R (R Z7626 u83 83) u104 104),(R u7 Z342 7)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z5033 u109 109),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5637,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6524,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z653,(R (R Z4742 u12 12) u76 76),(R Z7848 u104 104),Z653⟩,⟨Z1746,Z5151,Z1746,Z1746⟩,⟨(R u82 Z2605 82),(R Z5731 u109 109),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3517,Z6822,Z3517,Z3517⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4827 u12 12) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1923 u109 109),Z5296,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5824 u109 109),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,(R Z6963 u83 83),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7024,(R u65 Z20 65)⟩,⟨(R Z943 u27 27),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1987 7),(R Z5356 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z5851,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,Z4093,Z7397,Z270⟩,⟨Z1193,(R Z4925 u100 100),Z1193,Z1193⟩,⟨Z2226,Z5578,Z2226,Z2226⟩,⟨(R u121 Z2950 121),Z6232,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4578,(R Z7680 u104 104),(R u65 Z430 65)⟩,⟨(R Z1498 u94 94),(R Z5065 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2435,(R Z5671 u100 100),Z2435,Z2435⟩,⟨Z3328,Z6694,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4763 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1803,Z5186,Z1803,Z1803⟩,⟨(R Z2662 u83 83),(R Z5766 u109 109),(R Z2662 u83 83),(R Z2662 u83 83)⟩,⟨Z3582,Z6863,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z7078,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4865 u12 12) u76 76),Z1023,Z1023⟩,⟨Z2036,Z5377,Z2036,Z2036⟩,⟨Z2848,Z5956,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z311 7),Z4168,Z7484,(R u7 Z311 7)⟩,⟨Z1221,(R Z4991 u100 100),Z1221,Z1221⟩,⟨Z2248,(R Z5597 u100 100),Z2248,Z2248⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6326,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4638 u109 109),(R Z7726 u104 104),(R Z489 u76 76)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5110,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5692 u100 100),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3384,Z6741,Z3384,Z3384⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4782 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,Z5246,Z1827,Z1827⟩,⟨Z2678,Z5784,Z2678,Z2678⟩,⟨Z3649,Z6880,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4000 u12 12) u76 76),Z7274,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,(R (R (R Z4881 u12 12) u76 76) u109 109),Z1072,Z1072⟩,⟨(R u121 Z2117 121),Z5398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2866,Z6024,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R Z7612 u83 83),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),(R Z5013 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2297 46),Z5621,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3058 121),Z6464,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4716,Z7822,Z621⟩,⟨Z1706,(R Z5132 u100 100),Z1706,Z1706⟩,⟨Z2556,Z5711,Z2556,Z2556⟩,⟨Z3449,(R Z6788 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4813 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1894,Z5275,Z1894,Z1894⟩,⟨Z2703,Z5810,Z2703,Z2703⟩,⟨Z3718,Z6911,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4032 u12 12) u76 76),(R (R Z7327 u83 83) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R u82 Z1121 82),(R (R Z4897 u12 12) u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2187 u110 110),Z5537,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6112,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4494 u100 100),(R Z7632 u83 83),(R u71 Z362 71)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5038,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2401,Z5647,Z2401,Z2401⟩,⟨(R u126 Z3204 126),Z6620,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R (R Z4746 u12 12) u76 76),Z663,Z663⟩,⟨Z1758,(R Z5165 u109 109),Z1758,Z1758⟩,⟨Z2620,Z5735,Z2620,Z2620⟩,⟨Z3524,Z6827,Z3524,Z3524⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z4831 u12 12) u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1928,Z5306,Z1928,Z1928⟩,⟨Z2746,(R Z5828 u109 109),Z2746,Z2746⟩,⟨Z3786,Z6974,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z6991,(R u1 Z5 1)⟩,⟨(R u82 Z911 82),(R (R Z4836 u12 12) u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1957,Z5311,Z1957,Z1957⟩,⟨Z2766,(R Z5833 u109 109),Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4044 u12 12) u76 76),Z7377,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4902 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5544,Z2210,Z2210⟩,⟨(R (R Z2925 u104 104) u128 128),Z6146,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z387,Z4516,(R Z7662 u104 104),Z387⟩,⟨(R u28 Z1412 28),Z5046,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2413,Z5652,Z2413,Z2413⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6648,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4751 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,(R Z5171 u109 109),Z1763,Z1763⟩,⟨Z2634,(R Z5753 u109 109),Z2634,Z2634⟩,⟨Z3534,(R Z6834 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7032,(R u65 Z25 65)⟩,⟨(R u28 Z978 28),(R (R Z4852 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1996 7),Z5363,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z5858,Z2825,Z2825⟩⟩,⟨⟨Z291,Z4112,Z7462,Z291⟩,⟨Z1203,Z4942,Z1203,Z1203⟩,⟨Z2234,Z5586,Z2234,Z2234⟩,⟨(R u121 Z2956 121),Z6264,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4592 u109 109),(R Z7707 u104 104),(R Z461 u12 12)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5072,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R Z2451 u109 109),(R Z5679 u100 100),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3352,Z6713,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4768 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u100 100),Z5192,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2667,Z5771,Z2667,Z2667⟩,⟨Z3589,(R Z6869 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3927 u100 100),Z7146,(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4870 u12 12) u76 76),Z1044,Z1044⟩,⟨Z2047,(R Z5382 u109 109),Z2047,Z2047⟩,⟨Z2854,Z5972,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z318 71),Z4204,(R Z7576 u83 83),(R u71 Z318 71)⟩,⟨Z1226,(R Z5000 u100 100),Z1226,Z1226⟩,⟨Z2259,Z5606,Z2259,Z2259⟩,⟨(R u57 Z3021 57),Z6348,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4664,(R Z7798 u104 104),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z5118,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z5698 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3412,Z6758,Z3412,Z3412⟩⟩,⟨⟨Z798,(R (R Z4788 u12 12) u76 76),Z798,Z798⟩,⟨Z1832,(R Z5256 u100 100),Z1832,Z1832⟩,⟨Z2683,(R Z5789 u109 109),Z2683,Z2683⟩,⟨Z3666,(R Z6888 u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4012 u12 12) u76 76),Z7287,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z4886 u12 12) u76 76),Z1079,Z1079⟩,⟨Z2136,Z5415,Z2136,Z2136⟩,⟨Z2875,Z6044,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z335 7),(R Z4438 u109 109),(R Z7619 u83 83),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5020,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5626 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6484,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4733 u12 12) u76 76),Z7828,Z631⟩,⟨Z1724,(R Z5137 u100 100),Z1724,Z1724⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5722,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3473,(R Z6812 u83 83),Z3473,Z3473⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z4819 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1903,(R Z5285 u109 109),Z1903,Z1903⟩,⟨Z2714,(R Z5817 u109 109),Z2714,Z2714⟩,⟨Z3754,Z6928,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7015,(R u1 Z13 1)⟩,⟨(R u82 Z915 82),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5341,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2771,(R Z5837 u109 109),Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,Z7385,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z4910,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,(R Z5559 u109 109),Z2219,Z2219⟩,⟨(R (R Z2930 u104 104) u128 128),Z6156,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4544,Z7671,(R u65 Z415 65)⟩,⟨Z1447,Z5051,Z1447,Z1447⟩,⟨Z2420,(R Z5661 u100 100),Z2420,Z2420⟩,⟨(R Z3258 u128 128),Z6664,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4756 u12 12) u76 76) u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1773,Z5177,Z1773,Z1773⟩,⟨Z2644,Z5759,Z2644,Z2644⟩,⟨Z3550,Z6856,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7061,(R u65 Z29 65)⟩,⟨(R u28 Z988 28),(R (R Z4858 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2019 71),Z5369,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2836,Z5866,Z2836,Z2836⟩⟩,⟨⟨Z296,Z4124,(R Z7469 u104 104),Z296⟩,⟨Z1209,(R Z4971 u109 109),Z1209,Z1209⟩,⟨Z2239,(R (R Z5590 u100 100) u109 109),Z2239,Z2239⟩,⟨(R u121 Z2960 121),(R Z6276 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z476,Z4616,(R Z7718 u104 104),Z476⟩,⟨(R u95 (R u91 Z1591 91) 95),Z5083,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2459,(R (R Z5684 u100 100) u109 109),Z2459,Z2459⟩,⟨Z3359,Z6724,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4774 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z5206,Z1820,Z1820⟩,⟨Z2671,Z5777,Z2671,Z2671⟩,⟨Z3616,Z6873,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3980 u12 12) u76 76),Z7168,(R u65 Z65 65)⟩,⟨Z1053,(R (R Z4874 u12 12) u76 76),Z1053,Z1053⟩,⟨Z2054,(R Z5391 u109 109),Z2054,Z2054⟩,⟨Z2858,Z6000,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z322 71),Z4264,(R Z7586 u83 83),(R u71 Z322 71)⟩,⟨Z1230,Z5005,Z1230,Z1230⟩,⟨Z2280,Z5611,Z2280,Z2280⟩,⟨(R u121 Z3045 121),(R Z6426 u83 83),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4688,Z7806,(R u91 Z535 91)⟩,⟨(R u65 Z1694 65),Z5125,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z5702 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,Z6767,Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4792 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1836,Z5268,Z1836,Z1836⟩,⟨Z2692,(R Z5794 u109 109),Z2692,Z2692⟩,⟨Z3690,Z6894,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4020 u12 12) u76 76) u109 109),Z7299,(R Z163 u12 12)⟩,⟨(R u82 Z1103 82),(R (R Z4890 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2160 u58 58),Z5520,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2884,Z6076,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),(R Z4469 u100 100),(R (R Z7623 u83 83) u104 104),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R Z5029 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5631 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6512,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7843 u104 104),(R Z650 u109 109)⟩,⟨Z1735,Z5146,Z1735,Z1735⟩,⟨(R u82 Z2596 82),(R Z5728 u109 109),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3503,(R Z6817 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4824 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1920,(R Z5290 u109 109),Z1920,Z1920⟩,⟨(R Z2718 u100 100),(R Z5821 u109 109),(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3775,Z6940,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,Z7021,(R u1 Z17 1)⟩,⟨Z940,(R (R (R Z4844 u12 12) u76 76) u100 100),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5352 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z5846,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,Z4077,(R Z7391 u104 104),Z267⟩,⟨(R u71 Z1171 71),Z4916,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2223,(R Z5564 u109 109),Z2223,Z2223⟩,⟨(R u57 Z2947 57),Z6192,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4560 u109 109),Z7675,(R u65 Z424 65)⟩,⟨(R u95 Z1484 95),Z5056,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2432,(R Z5667 u100 100),Z2432,Z2432⟩,⟨Z3324,(R Z6684 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1790,Z5183,Z1790,Z1790⟩,⟨Z2656,(R Z5763 u109 109),Z2656,Z2656⟩,⟨Z3568,Z6860,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7074,(R u65 Z33 65)⟩,⟨(R u82 Z1012 82),(R (R Z4862 u12 12) u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2024 u104 104),(R Z5374 u109 109),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2842,Z5870,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z305 7),Z4148,Z7477,(R u7 Z305 7)⟩,⟨Z1217,Z4981,Z1217,Z1217⟩,⟨Z2244,(R Z5594 u100 100),Z2244,Z2244⟩,⟨(R u121 Z2964 121),Z6304,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z486,(R Z4632 u109 109),Z7722,Z486⟩,⟨(R u95 Z1603 95),Z5087,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2472,(R Z5689 u100 100),Z2472,Z2472⟩,⟨Z3376,Z6732,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4778 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1824,Z5238,Z1824,Z1824⟩,⟨Z2675,Z5781,Z2675,Z2675⟩,⟨Z3642,(R Z6877 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3988 u12 12) u76 76),(R Z7221 u83 83),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1062,(R (R (R Z4878 u12 12) u76 76) u109 109),Z1062,Z1062⟩,⟨(R u57 Z2089 57),(R Z5395 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2863,(R Z6012 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z327 71),(R Z4282 u109 109),(R (R Z7607 u83 83) u104 104),(R u71 Z327 71)⟩,⟨Z1234,Z5009,Z1234,Z1234⟩,⟨(R (R Z2292 u76 76) u100 100),Z5616,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z3055 121),(R Z6444 u83 83),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z609,Z4709,Z7817,Z609⟩,⟨(R u65 Z1701 65),(R Z5129 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z5706 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3443,Z6785,Z3443,Z3443⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4796 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,Z5272,Z1879,Z1879⟩,⟨Z2697,Z5800,Z2697,Z2697⟩,⟨Z3712,Z6898,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4028 u12 12) u76 76),(R Z7320 u83 83),(R Z188 u76 76)⟩,⟨(R u82 Z1114 82),(R (R Z4894 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2183 u110 110),(R Z5528 u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6092,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4482 u100 100) u109 109),(R Z7627 u83 83),(R u7 Z343 7)⟩,⟨(R u82 Z1322 82),(R Z5034 u109 109),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5643,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6528,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z654,(R (R (R Z4743 u12 12) u76 76) u109 109),Z7849,Z654⟩,⟨Z1755,Z5155,Z1755,Z1755⟩,⟨Z2607,Z5732,Z2607,Z2607⟩,⟨Z3519,Z6823,Z3519,Z3519⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z4828 u12 12) u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5825 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,(R Z6965 u83 83),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,Z7025,(R u65 Z21 65)⟩,⟨Z970,(R (R (R Z4848 u12 12) u76 76) u100 100),Z970,Z970⟩,⟨(R u7 Z1990 7),(R Z5358 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z5852,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,Z4098,(R Z7417 u83 83),Z287⟩,⟨Z1195,Z4926,Z1195,Z1195⟩,⟨Z2228,Z5580,Z2228,Z2228⟩,⟨(R u121 Z2951 121),Z6236,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4580,(R Z7681 u104 104),(R u65 Z431 65)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5068,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2444,(R (R Z5672 u100 100) u109 109),Z2444,Z2444⟩,⟨Z3333,Z6696,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4764 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z5187,Z1805,Z1805⟩,⟨(R Z2663 u83 83),(R Z5767 u109 109),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3583,(R Z6864 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7101 u83 83),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4866 u12 12) u76 76),Z1025,Z1025⟩,⟨Z2038,Z5378,Z2038,Z2038⟩,⟨Z2849,Z5958,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z314 7),Z4171,Z7488,(R u7 Z314 7)⟩,⟨Z1222,(R Z4992 u100 100),Z1222,Z1222⟩,⟨Z2250,Z5598,Z2250,Z2250⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6328,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4640 u109 109),Z7727,(R Z490 u76 76)⟩,⟨(R u95 Z1640 95),Z5113,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5693 u100 100),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3385,(R Z6743 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4783 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1828,(R Z5248 u100 100),Z1828,Z1828⟩,⟨Z2679,Z5785,Z2679,Z2679⟩,⟨Z3651,Z6883,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7278 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,(R (R (R Z4882 u12 12) u76 76) u109 109),Z1073,Z1073⟩,⟨(R u121 Z2119 121),Z5400,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2868,Z6028,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z331 71),(R Z4376 u100 100),(R (R Z7613 u83 83) u104 104),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5014,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u46 Z2299 46),Z5622,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6468,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z623,Z4722,(R Z7823 u104 104),Z623⟩,⟨Z1712,(R Z5133 u100 100),Z1712,Z1712⟩,⟨Z2560,Z5712,Z2560,Z2560⟩,⟨Z3469,(R Z6806 u83 83),Z3469,Z3469⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1895,Z5276,Z1895,Z1895⟩,⟨Z2705,Z5811,Z2705,Z2705⟩,⟨Z3719,Z6920,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4036 u12 12) u76 76),(R Z7331 u83 83),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1126 u94 94),(R (R Z4898 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u110 110),Z5538,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2905,(R Z6118 u83 83),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u100 100),Z7637,(R u71 Z363 71)⟩,⟨(R (R u91 (R Z1391 u83 83) 91) u92 92),Z5039,(R (R u91 (R Z1391 u83 83) 91) u92 92),(R (R u91 (R Z1391 u83 83) 91) u92 92)⟩,⟨Z2402,Z5648,Z2402,Z2402⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6628,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z679,(R (R Z4747 u12 12) u76 76),Z679,Z679⟩,⟨(R Z1759 u100 100),(R Z5167 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2623,Z5736,Z2623,Z2623⟩,⟨Z3527,Z6828,Z3527,Z3527⟩⟩,⟨⟨(R u82 Z907 82),(R (R Z4832 u12 12) u76 76),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1931,Z5307,Z1931,Z1931⟩,⟨Z2757,(R Z5829 u109 109),Z2757,Z2757⟩,⟨Z3787,Z6976,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7010,(R u1 Z6 1)⟩,⟨(R u82 Z912 82),(R (R Z4837 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1969,Z5312,Z1969,Z1969⟩,⟨Z2767,(R Z5834 u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4046 u12 12) u76 76),Z7379,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4903 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5545,Z2212,Z2212⟩,⟨(R Z2926 u128 128),Z6148,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4524 u109 109),Z7665,(R u1 Z389 1)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5047,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2415,(R Z5653 u100 100),Z2415,Z2415⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6652,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4752 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1764 u100 100),Z5174,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2635,Z5754,Z2635,Z2635⟩,⟨Z3545,Z6835,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z7036,(R u65 Z26 65)⟩,⟨(R u28 Z979 28),(R (R Z4854 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1997 7),Z5364,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z5860,Z2826,Z2826⟩⟩,⟨⟨Z293,Z4116,(R Z7463 u104 104),Z293⟩,⟨Z1205,(R Z4944 u109 109),Z1205,Z1205⟩,⟨Z2235,(R Z5587 u100 100),Z2235,Z2235⟩,⟨(R u121 Z2957 121),Z6268,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4596,Z7712,(R Z462 u12 12)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R Z5076 u100 100),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨Z2452,(R (R Z5680 u100 100) u109 109),Z2452,Z2452⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4771 u12 12) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1816 u100 100),(R Z5196 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2668,Z5772,Z2668,Z2668⟩,⟨Z3591,Z6870,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3974 u12 12) u76 76),(R Z7147 u104 104),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z4871 u12 12) u76 76),Z1046,Z1046⟩,⟨Z2051,Z5387,Z2051,Z2051⟩,⟨Z2855,(R Z5980 u83 83),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z319 71),(R Z4208 u100 100),(R Z7577 u83 83),(R u71 Z319 71)⟩,⟨Z1227,Z5002,Z1227,Z1227⟩,⟨Z2269,Z5608,Z2269,Z2269⟩,⟨(R u57 Z3029 57),(R Z6404 u83 83),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4668,Z7799,(R (R Z517 u12 12) u27 27)⟩,⟨(R u1 Z1672 1),Z5120,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5699 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3413,(R Z6759 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z799,(R (R Z4789 u12 12) u76 76),Z799,Z799⟩,⟨Z1833,(R Z5257 u100 100),Z1833,Z1833⟩,⟨Z2684,(R Z5791 u109 109),Z2684,Z2684⟩,⟨Z3668,Z6889,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u12 12) u76 76),Z7288,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z4887 u12 12) u76 76),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u46 Z2147 46),Z5417,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2876,(R Z6052 u83 83),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u109 109),(R Z7620 u83 83),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5022,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5628 u109 109),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3105,Z6488,Z3105,Z3105⟩⟩,⟨⟨Z646,(R (R Z4734 u12 12) u76 76),Z7832,Z646⟩,⟨Z1726,Z5138,Z1726,Z1726⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),(R Z5725 u109 109),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3498,(R (R Z6813 u83 83) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z4821 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1909,(R Z5286 u109 109),Z1909,Z1909⟩,⟨(R Z2715 u100 100),(R Z5818 u109 109),(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3756,Z6934,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7016,(R u1 Z14 1)⟩,⟨(R u82 Z916 82),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1975 u110 110),Z5342,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2800 126),Z5841,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,Z7386,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4911,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2220,(R Z5560 u109 109),Z2220,Z2220⟩,⟨(R u57 Z2939 57),Z6168,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,Z7672,(R u65 Z418 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5052,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2423,(R Z5663 u100 100),Z2423,Z2423⟩,⟨Z3318,Z6666,Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z4757 u12 12) u76 76),Z705,Z705⟩,⟨Z1787,Z5178,Z1787,Z1787⟩,⟨Z2645,Z5760,Z2645,Z2645⟩,⟨Z3551,Z6857,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7062,(R u65 Z30 65)⟩,⟨(R u28 Z990 28),(R (R Z4859 u12 12) u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2021 71),Z5371,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2837,Z5867,Z2837,Z2837⟩⟩,⟨⟨Z297,Z4128,(R Z7474 u104 104),Z297⟩,⟨Z1210,Z4972,Z1210,Z1210⟩,⟨Z2241,(R Z5591 u100 100),Z2241,Z2241⟩,⟨(R u121 Z2961 121),Z6284,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z483,(R Z4624 u109 109),Z7719,Z483⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5084,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2461,(R (R Z5685 u100 100) u109 109),Z2461,Z2461⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4775 u12 12) u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1821,Z5230,Z1821,Z1821⟩,⟨Z2672,Z5778,Z2672,Z2672⟩,⟨Z3619,(R Z6874 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3982 u12 12) u76 76),Z7169,(R u65 Z66 65)⟩,⟨Z1056,(R (R Z4875 u12 12) u76 76),Z1056,Z1056⟩,⟨Z2055,(R Z5392 u109 109),Z2055,Z2055⟩,⟨Z2859,Z6004,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z324 71),(R Z4268 u100 100),(R Z7587 u83 83),(R u71 Z324 71)⟩,⟨Z1231,Z5006,Z1231,Z1231⟩,⟨(R Z2289 u100 100),Z5613,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3046 121),(R Z6428 u83 83),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u91 Z538 91),Z4693,(R Z7808 u104 104),(R u91 Z538 91)⟩,⟨(R u65 Z1695 65),Z5126,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z5703 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,Z6772,Z3427,Z3427⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4793 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1837,(R Z5269 u109 109),Z1837,Z1837⟩,⟨Z2693,(R Z5795 u109 109),Z2693,Z2693⟩,⟨Z3691,Z6895,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4022 u12 12) u76 76),Z7300,Z164⟩,⟨Z1105,(R (R Z4891 u12 12) u76 76),Z1105,Z1105⟩,⟨Z2164,(R Z5521 u100 100),Z2164,Z2164⟩,⟨Z2885,Z6078,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),(R Z4472 u100 100),(R (R Z7624 u83 83) u104 104),(R u7 Z340 7)⟩,⟨Z1288,(R Z5030 u109 109),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5635,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R Z3121 u92 92),(R Z6516 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4740 u12 12) u76 76),(R Z7844 u104 104),(R Z651 u109 109)⟩,⟨Z1743,(R Z5149 u109 109),Z1743,Z1743⟩,⟨(R u82 Z2599 82),(R Z5729 u109 109),(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3505,Z6818,Z3505,Z3505⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z4825 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1921 u109 109),(R Z5291 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2719,(R Z5822 u109 109),Z2719,Z2719⟩,⟨Z3776,Z6942,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R Z7022 u104 104),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R (R (R Z4845 u12 12) u76 76) u100 100),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1984 7),(R Z5353 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z5847,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,Z4080,Z7392,Z268⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4918,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2224,(R Z5565 u109 109),Z2224,Z2224⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6210,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4562,Z7676,(R u65 Z427 65)⟩,⟨(R u95 Z1485 95),Z5059,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2433,(R Z5668 u100 100),Z2433,Z2433⟩,⟨Z3325,(R Z6688 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4761 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5184,Z1791,Z1791⟩,⟨Z2660,(R Z5764 u109 109),Z2660,Z2660⟩,⟨Z3570,Z6861,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7075,(R u65 Z34 65)⟩,⟨Z1015,(R (R Z4863 u12 12) u76 76),Z1015,Z1015⟩,⟨Z2031,Z5375,Z2031,Z2031⟩,⟨Z2843,Z5871,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z306 7),Z4152,Z7478,(R u7 Z306 7)⟩,⟨Z1219,(R Z4983 u109 109),Z1219,Z1219⟩,⟨Z2245,(R Z5595 u100 100),Z2245,Z2245⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6308,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4633 u109 109),(R Z7723 u104 104),(R Z487 u76 76)⟩,⟨Z1606,(R Z5107 u109 109),Z1606,Z1606⟩,⟨Z2487,(R Z5690 u100 100),Z2487,Z2487⟩,⟨Z3380,Z6733,Z3380,Z3380⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4779 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1825,Z5242,Z1825,Z1825⟩,⟨Z2676,Z5782,Z2676,Z2676⟩,⟨Z3645,Z6878,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3996 u12 12) u76 76),Z7232,(R u65 Z70 65)⟩,⟨Z1067,(R (R (R Z4879 u12 12) u76 76) u109 109),Z1067,Z1067⟩,⟨(R u57 Z2095 57),(R Z5396 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2864,Z6016,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),(R Z4284 u109 109),(R Z7608 u83 83),(R u71 Z328 71)⟩,⟨Z1235,Z5010,Z1235,Z1235⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5617 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u121 Z3056 121),(R Z6448 u83 83),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z615,Z4712,(R Z7818 u104 104),Z615⟩,⟨(R u65 Z1703 65),(R (R Z5130 u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z5709 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3445,Z6786,Z3445,Z3445⟩⟩,⟨⟨Z811,(R (R Z4797 u12 12) u76 76),Z811,Z811⟩,⟨Z1885,Z5273,Z1885,Z1885⟩,⟨Z2699,Z5808,Z2699,Z2699⟩,⟨Z3713,Z6899,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4030 u12 12) u76 76),(R Z7324 u83 83),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1115 82),(R (R Z4895 u12 12) u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2185 u110 110),(R Z5530 u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6100,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4484 u100 100) u109 109),(R Z7628 u83 83),(R u7 Z344 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5035 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5644,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6532,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4744 u12 12) u76 76),Z7850,(R u46 Z656 46)⟩,⟨Z1756,Z5158,Z1756,Z1756⟩,⟨Z2613,Z5733,Z2613,Z2613⟩,⟨Z3521,(R Z6824 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u82 Z904 82),(R (R Z4829 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1925,Z5304,Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5826 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,(R (R Z6966 u83 83) u104 104),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R Z7029 u104 104),(R u65 Z22 65)⟩,⟨(R u28 Z975 28),(R (R Z4849 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1992 7),(R Z5360 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z5854,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,Z4100,Z7428,Z288⟩,⟨Z1197,(R Z4929 u109 109),Z1197,Z1197⟩,⟨Z2230,Z5581,Z2230,Z2230⟩,⟨(R u121 Z2953 121),(R Z6244 u83 83),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4582,Z7683,Z436⟩,⟨(R u95 Z1581 95),Z5069,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R Z2448 u109 109),(R Z5673 u100 100),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3335,Z6700,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4765 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨(R Z2664 u83 83),Z5768,(R Z2664 u83 83),(R Z2664 u83 83)⟩,⟨Z3585,Z6865,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7112,(R u1 Z39 1)⟩,⟨Z1027,(R (R Z4867 u12 12) u76 76),Z1027,Z1027⟩,⟨Z2041,Z5379,Z2041,Z2041⟩,⟨Z2850,Z5960,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z315 7),Z4172,(R Z7567 u83 83),(R u7 Z315 7)⟩,⟨Z1223,(R (R Z4994 u100 100) u109 109),Z1223,Z1223⟩,⟨Z2253,(R Z5600 u109 109),Z2253,Z2253⟩,⟨Z3018,(R Z6332 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z492 u76 76),(R Z4641 u109 109),Z7728,(R Z492 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5115 u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z5694 u100 100),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3386,Z6748,Z3386,Z3386⟩⟩,⟨⟨Z787,(R (R Z4785 u12 12) u76 76),Z787,Z787⟩,⟨Z1829,(R Z5251 u100 100),Z1829,Z1829⟩,⟨Z2680,Z5786,Z2680,Z2680⟩,⟨Z3661,Z6884,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7283 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R (R Z4883 u12 12) u76 76),Z1074,Z1074⟩,⟨(R u121 Z2123 121),Z5401,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2869,Z6030,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z332 71),Z4408,(R Z7614 u83 83),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),Z5015,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2304 46),Z5623,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6470,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z624,Z4724,(R Z7825 u104 104),Z624⟩,⟨Z1714,(R Z5134 u100 100),Z1714,Z1714⟩,⟨(R (R Z2581 u54 54) u58 58),Z5714,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3470,(R Z6807 u83 83),Z3470,Z3470⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4816 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1897,(R Z5277 u109 109),Z1897,Z1897⟩,⟨Z2707,Z5812,Z2707,Z2707⟩,⟨Z3722,Z6924,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4038 u12 12) u76 76),Z7337,(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,(R (R Z4899 u12 12) u76 76),Z1129,Z1129⟩,⟨Z2189,Z5540,Z2189,Z2189⟩,⟨Z2908,Z6122,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u100 100),Z7639,(R u71 Z365 71)⟩,⟨(R u28 Z1405 28),Z5040,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2404,Z5649,Z2404,Z2404⟩,⟨Z3211,Z6632,Z3211,Z3211⟩⟩,⟨⟨Z680,(R (R Z4748 u12 12) u76 76),Z680,Z680⟩,⟨(R Z1760 u100 100),(R Z5168 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2625,Z5737,Z2625,Z2625⟩,⟨Z3528,Z6831,Z3528,Z3528⟩⟩,⟨⟨(R u82 Z908 82),(R (R Z4833 u12 12) u76 76),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u46 Z1935 46),Z5308,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2758,(R Z5830 u109 109),Z2758,Z2758⟩,⟨Z3789,(R Z6977 u104 104),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7011 u104 104),(R u1 Z7 1)⟩,⟨(R u82 Z913 82),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5332 u109 109),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2769,(R Z5835 u109 109),Z2769,Z2769⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4048 u12 12) u76 76),(R Z7383 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z4904,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z5549,Z2216,Z2216⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6150 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4528,Z7667,(R u1 Z392 1)⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5048,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨Z2417,(R (R Z5655 u100 100) u109 109),Z2417,Z2417⟩,⟨(R u95 Z3255 95),(R Z6654 u104 104),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4754 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,Z5175,Z1765,Z1765⟩,⟨Z2640,Z5757,Z2640,Z2640⟩,⟨Z3546,Z6837,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,Z7056,(R u65 Z27 65)⟩,⟨Z980,(R (R Z4856 u12 12) u76 76),Z980,Z980⟩,⟨(R u71 Z2016 71),(R Z5365 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2827,Z5863,Z2827,Z2827⟩⟩,⟨⟨Z294,Z4120,Z7466,Z294⟩,⟨Z1206,Z4945,Z1206,Z1206⟩,⟨Z2236,(R Z5588 u100 100),Z2236,Z2236⟩,⟨(R u121 Z2958 121),Z6270,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z472,Z4610,(R Z7713 u104 104),Z472⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5078,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R Z2453 u109 109),(R (R Z5682 u100 100) u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3355,Z6716,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,Z5198,Z1817,Z1817⟩,⟨Z2669,Z5773,Z2669,Z2669⟩,⟨Z3613,Z6871,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3976 u12 12) u76 76),(R Z7153 u104 104),(R u65 Z63 65)⟩,⟨Z1049,(R (R Z4872 u12 12) u76 76),Z1049,Z1049⟩,⟨Z2052,Z5389,Z2052,Z2052⟩,⟨Z2856,Z5984,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z320 71),Z4244,(R Z7580 u83 83),(R u71 Z320 71)⟩,⟨Z1228,Z5003,Z1228,Z1228⟩,⟨Z2271,(R Z5609 u109 109),Z2271,Z2271⟩,⟨(R u57 Z3030 57),(R Z6408 u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4684,Z7801,(R (R Z518 u12 12) u27 27)⟩,⟨(R u65 Z1689 65),Z5121,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),(R Z5700 u100 100),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3422,Z6760,Z3422,Z3422⟩⟩,⟨⟨Z800,(R (R Z4790 u12 12) u76 76),Z800,Z800⟩,⟨Z1834,(R Z5260 u109 109),Z1834,Z1834⟩,⟨Z2685,(R Z5792 u109 109),Z2685,Z2685⟩,⟨Z3670,Z6890,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u12 12) u76 76),Z7292,Z141⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4888 u12 12) u76 76),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2151,Z5516,Z2151,Z2151⟩,⟨Z2877,Z6056,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z337 7),Z4456,(R Z7621 u83 83),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5026,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5629 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z3118 u128 128),Z6492,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4735 u12 12) u76 76),(R Z7834 u104 104),(R Z647 u109 109)⟩,⟨Z1727,Z5141,Z1727,Z1727⟩,⟨(R u82 Z2590 82),(R Z5726 u109 109),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3500,(R Z6814 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u82 Z894 82),(R (R Z4822 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1918 u109 109),(R Z5287 u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R Z2716 u100 100),(R Z5819 u109 109),(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3757,Z6938,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R Z7017 u104 104),(R u1 Z15 1)⟩,⟨Z924,(R (R (R Z4842 u12 12) u76 76) u100 100),Z924,Z924⟩,⟨(R (R Z1976 u104 104) u110 110),Z5350,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z2803 126),Z5843,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4072,(R Z7388 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4913 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2221,(R Z5561 u109 109),Z2221,Z2221⟩,⟨(R u57 Z2941 57),Z6172,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4548,(R Z7673 u104 104),(R u65 Z421 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5053,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2426,(R (R Z5664 u100 100) u109 109),Z2426,Z2426⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4758 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z5180,Z1788,Z1788⟩,⟨Z2647,(R Z5761 u109 109),Z2647,Z2647⟩,⟨Z3563,(R Z6858 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7064,(R u65 Z31 65)⟩,⟨(R u82 Z1008 82),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2022 71),Z5372,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2839,Z5868,Z2839,Z2839⟩⟩,⟨⟨Z298,Z4140,Z7475,Z298⟩,⟨Z1213,Z4977,Z1213,Z1213⟩,⟨Z2242,(R Z5592 u100 100),Z2242,Z2242⟩,⟨(R u121 Z2962 121),Z6292,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,(R Z4626 u109 109),Z7720,Z484⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5085,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2463,(R (R Z5686 u100 100) u109 109),Z2463,Z2463⟩,⟨Z3373,(R Z6726 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R (R Z4776 u12 12) u76 76) u109 109),Z758,Z758⟩,⟨Z1822,(R Z5235 u100 100),Z1822,Z1822⟩,⟨Z2673,Z5779,Z2673,Z2673⟩,⟨Z3620,(R Z6875 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z3984 u12 12) u76 76),Z7182,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1058,(R (R (R Z4876 u12 12) u76 76) u109 109),Z1058,Z1058⟩,⟨Z2083,(R Z5393 u109 109),Z2083,Z2083⟩,⟨Z2860,Z6006,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z325 71),Z4272,(R Z7605 u83 83),(R u71 Z325 71)⟩,⟨Z1232,Z5007,Z1232,Z1232⟩,⟨(R (R Z2290 u76 76) u100 100),Z5614,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z3047 121),(R (R Z6432 u83 83) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4694,(R Z7810 u104 104),(R Z541 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5127 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R Z5704 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3428,Z6773,Z3428,Z3428⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4794 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1838,Z5270,Z1838,Z1838⟩,⟨Z2694,Z5797,Z2694,Z2694⟩,⟨Z3694,(R Z6896 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4024 u12 12) u76 76),Z7301,(R Z165 u12 12)⟩,⟨(R u82 Z1108 82),(R (R Z4892 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2166,(R Z5522 u100 100),Z2166,Z2166⟩,⟨Z2888,Z6080,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4474 u100 100),(R (R Z7625 u83 83) u104 104),(R u7 Z341 7)⟩,⟨(R u28 Z1291 28),(R Z5032 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5636,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6520,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z652,(R (R Z4741 u12 12) u76 76),(R Z7845 u104 104),Z652⟩,⟨Z1744,Z5150,Z1744,Z1744⟩,⟨(R u82 Z2602 82),(R Z5730 u109 109),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3506,Z6821,Z3506,Z3506⟩⟩,⟨⟨(R u82 Z901 82),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1922 u109 109),Z5295,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2735,(R Z5823 u109 109),Z2735,Z2735⟩,⟨Z3778,Z6944,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7023,(R u65 Z19 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1986 7),(R (R Z5355 u100 100) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z5849,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4092 u109 109),Z7393,Z269⟩,⟨Z1182,Z4919,Z1182,Z1182⟩,⟨Z2225,Z5577,Z2225,Z2225⟩,⟨(R u121 Z2949 121),(R Z6216 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4564,Z7677,(R u65 Z428 65)⟩,⟨(R u95 Z1487 95),(R Z5061 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2434,(R Z5669 u100 100),Z2434,Z2434⟩,⟨Z3326,Z6692,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4762 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1802,Z5185,Z1802,Z1802⟩,⟨(R Z2661 u83 83),(R Z5765 u109 109),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3581,Z6862,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7076,Z35⟩,⟨(R (R Z1021 u83 83) u92 92),(R (R Z4864 u12 12) u76 76),(R (R Z1021 u83 83) u92 92),(R (R Z1021 u83 83) u92 92)⟩,⟨Z2032,Z5376,Z2032,Z2032⟩,⟨Z2847,Z5872,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z308 7),(R Z4160 u109 109),(R Z7482 u104 104),(R u7 Z308 7)⟩,⟨Z1220,Z4984,Z1220,Z1220⟩,⟨Z2247,(R Z5596 u100 100),Z2247,Z2247⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6324,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4636 u109 109),(R Z7725 u104 104),(R Z488 u76 76)⟩,⟨(R u28 Z1623 28),Z5108,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5691 u100 100),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3382,Z6740,Z3382,Z3382⟩⟩,⟨⟨Z782,(R (R Z4780 u12 12) u76 76),Z782,Z782⟩,⟨Z1826,Z5245,Z1826,Z1826⟩,⟨Z2677,Z5783,Z2677,Z2677⟩,⟨Z3647,Z6879,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3998 u12 12) u76 76),Z7242,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1070,(R (R (R Z4880 u12 12) u76 76) u109 109),Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z5397,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2865,Z6020,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z329 71),Z4304,(R Z7609 u83 83),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z5011,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5618,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6452,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z620,Z4714,Z7821,Z620⟩,⟨(R u65 Z1704 65),(R Z5131 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z5710,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3446,Z6787,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4798 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5274,Z1893,Z1893⟩,⟨Z2701,Z5809,Z2701,Z2701⟩,⟨Z3716,Z6900,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4031 u12 12) u76 76),(R Z7326 u83 83),(R Z190 u100 100)⟩,⟨Z1118,(R (R Z4896 u12 12) u76 76),Z1118,Z1118⟩,⟨Z2186,(R Z5531 u100 100),Z2186,Z2186⟩,⟨(R (R Z2902 u54 54) u64 64),Z6108,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4488 u100 100),(R Z7631 u83 83),(R u71 Z361 71)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5036,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u46 Z2370 46),Z5645,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u126 Z3197 126),(R Z6612 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,(R (R Z4745 u12 12) u76 76),Z7851,Z657⟩,⟨Z1757,Z5163,Z1757,Z1757⟩,⟨Z2619,Z5734,Z2619,Z2619⟩,⟨Z3522,Z6825,Z3522,Z3522⟩⟩,⟨⟨(R u82 Z905 82),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u46 Z1926 46),Z5305,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5827 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,(R Z6970 u83 83),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7030 u104 104),(R u65 Z23 65)⟩,⟨Z976,(R (R Z4850 u12 12) u76 76),Z976,Z976⟩,⟨(R u7 Z1993 7),(R Z5361 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z5855,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,Z4104,Z7438,Z289⟩,⟨Z1198,Z4935,Z1198,Z1198⟩,⟨Z2232,Z5583,Z2232,Z2232⟩,⟨(R u121 Z2954 121),Z6248,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,Z4584,Z7687,Z440⟩,⟨(R u95 Z1582 95),Z5070,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2449 u109 109),(R Z5676 u100 100),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3341,Z6708,Z3341,Z3341⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4766 u12 12) u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1813 u100 100),Z5190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2665 u83 83),Z5769,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3586,Z6866,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7122,(R u1 Z40 1)⟩,⟨Z1032,(R (R (R Z4868 u12 12) u76 76) u109 109),Z1032,Z1032⟩,⟨Z2042,Z5380,Z2042,Z2042⟩,⟨Z2852,Z5964,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z316 7),Z4176,(R Z7572 u83 83),(R u7 Z316 7)⟩,⟨Z1224,(R Z4997 u100 100),Z1224,Z1224⟩,⟨Z2254,Z5601,Z2254,Z2254⟩,⟨(R u57 Z3019 57),Z6340,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4642 u109 109),Z7729,Z493⟩,⟨Z1659,Z5116,Z1659,Z1659⟩,⟨Z2507,(R Z5695 u100 100),Z2507,Z2507⟩,⟨Z3388,Z6752,Z3388,Z3388⟩⟩,⟨⟨Z788,(R (R Z4786 u12 12) u76 76),Z788,Z788⟩,⟨Z1830,(R Z5253 u100 100),Z1830,Z1830⟩,⟨Z2681,Z5787,Z2681,Z2681⟩,⟨Z3663,Z6885,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4008 u12 12) u76 76),(R Z7285 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,(R (R Z4884 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u121 Z2125 121),Z5402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2873,Z6032,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z333 71),Z4412,(R Z7615 u83 83),(R u71 Z333 71)⟩,⟨(R u121 Z1270 121),Z5018,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z5624,Z2310,Z2310⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨Z625,Z4730,(R Z7826 u104 104),Z625⟩,⟨Z1715,(R Z5135 u100 100),Z1715,Z1715⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5715,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3471,(R Z6810 u83 83),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4817 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5278,Z1898,Z1898⟩,⟨Z2710,Z5815,Z2710,Z2710⟩,⟨Z3733,Z6925,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4040 u12 12) u76 76),Z7347,Z194⟩,⟨(R u7 Z1132 7),(R (R Z4900 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5541,Z2198,Z2198⟩,⟨Z2911,Z6126,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z366 71),(R Z4510 u100 100),Z7660,(R u71 Z366 71)⟩,⟨(R u28 Z1407 28),Z5041,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2407,Z5650,Z2407,Z2407⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6636 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4749 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1761 u100 100),(R Z5169 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,Z5741,Z2626,Z2626⟩,⟨Z3530,Z6832,Z3530,Z3530⟩⟩,⟨⟨(R u82 Z909 82),(R (R Z4834 u12 12) u76 76),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1937,Z5309,Z1937,Z1937⟩,⟨Z2761,(R Z5831 u109 109),Z2761,Z2761⟩,⟨Z3800,Z6986,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38573 ok38573)
